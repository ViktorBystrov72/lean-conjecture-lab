// Upper enclosures at a top-height crossing or a simultaneous-wing pose.
#include <array>
#include <charconv>
#include <iostream>
#include <string_view>
#include <vector>

#include "polar_interval.hpp"

using namespace polar_interval;
using I = Integer;
using Point = std::array<I,2>;

namespace {

constexpr Bounds one{scale,scale}, half{scale/2,scale/2};
constexpr Bounds extent{1999500,2000000}, length{3999000,4000000};
constexpr I target = 2370000;
constexpr I central_half_height = 809000;
constexpr I height_projection_limit = 360000;
I down_wide(Wide a, Wide b) { return a/b-(a%b<0); }
I up_wide(Wide a, Wide b) { return a/b+(a%b>0); }
I middle(Bounds a) { return down(Wide(a.lo)+a.hi,2); }
I abs_upper(Bounds a) { return std::max(std::abs(a.lo),std::abs(a.hi)); }
Bounds absolute(Bounds a) { return {min_abs(a),abs_upper(a)}; }

struct Plane {I x,y,limit;};
struct Affine {I x,y,offset;};
struct Row {Bounds x,y,speed,fraction;};
struct Lower {I x,y,speed,offset;};

Wide cross(Point a, Point b, Point c) {
    return Wide(b[0]-a[0])*(c[1]-a[1])-Wide(b[1]-a[1])*(c[0]-a[0]);
}
std::vector<Point> hull(std::vector<Point> points) {
    std::sort(points.begin(),points.end());
    points.erase(std::unique(points.begin(),points.end()),points.end());
    if(points.size()<3) return points;
    std::vector<Point> boundary;
    boundary.reserve(points.size()*2);
    for(const auto& p:points) {
        while(boundary.size()>=2 && cross(boundary[boundary.size()-2],boundary.back(),p)<=0)
            boundary.pop_back();
        boundary.push_back(p);
    }
    const auto lower=boundary.size();
    for(std::size_t i=points.size()-1;i>0;--i) {
        const Point p=points[i-1];
        while(boundary.size()>lower && cross(boundary[boundary.size()-2],boundary.back(),p)<=0)
            boundary.pop_back();
        boundary.push_back(p);
    }
    boundary.pop_back();
    return boundary;
}

// This polygon is in twice the material transverse coordinates, on [-1,1]^2.
std::vector<Point> polygon(std::vector<Plane> planes) {
    planes.insert(planes.begin(), {{1,0,1},{-1,0,1},{0,1,1},{0,-1,1}});
    std::vector<Point> corners;
    for(std::size_t i=0;i<planes.size();++i) for(std::size_t j=i+1;j<planes.size();++j) {
        const Plane a=planes[i],b=planes[j];
        Wide d=Wide(a.x)*b.y-Wide(a.y)*b.x;
        if(!d) continue;
        Wide x=Wide(a.limit)*b.y-Wide(a.y)*b.limit;
        Wide y=Wide(a.x)*b.limit-Wide(a.limit)*b.x;
        if(d<0) {d=-d;x=-x;y=-y;}
        if(!std::all_of(planes.begin(),planes.end(),[&](Plane p) {
            return Wide(p.x)*x+Wide(p.y)*y<=Wide(p.limit)*d;
        })) continue;
        const I l=down_wide(x*scale,d),r=up_wide(x*scale,d);
        const I s=down_wide(y*scale,d),t=up_wide(y*scale,d);
        corners.insert(corners.end(),{{l,s},{l,t},{r,s},{r,t}});
    }
    return hull(std::move(corners));
}

struct Mask {
    std::vector<Plane> sides;
    std::vector<Affine> lows,highs;
};


// Lower bound on 2*sign*X, with X the actual world coordinate.
Lower lower_row(Row row,int sign,Bounds time) {
    const I w=sign>0?row.fraction.lo:row.fraction.hi;
    const Bounds shift=Bounds{w,w}*extent;
    const auto temporal=[&](I t) {
        const I offset=sign>0?t-shift.hi:shift.lo-t;
        return down(Wide(offset)*(offset>=0?row.speed.lo:row.speed.hi),scale);
    };
    // The minimum over the admissible coefficients is concave in time.
    const I start=temporal(time.lo),end=temporal(time.hi);
    const I speed=time.lo==time.hi?0:down(Wide(end-start)*scale,time.hi-time.lo);
    const I base=std::min(start-up(Wide(speed)*time.lo,scale),end-up(Wide(speed)*time.hi,scale));
    const auto transverse=[&](Bounds a,int bound) {
        const auto value=[&](I x){
            return down(sign*(Wide(bound)*x*scale+Wide(w)*std::abs(x)),scale);
        };
        I lo=std::min(value(a.lo),value(a.hi));
        if(a.lo<=0&&0<=a.hi) lo=std::min<I>(0,lo);
        return lo;
    };
    // The transverse lower bounds are also secants of concave envelopes.
    const I x0=transverse(row.x,-1),x1=transverse(row.x,1);
    const I y0=transverse(row.y,-1),y1=transverse(row.y,1);
    return {x1-x0,y1-y0,2*speed,sign*(scale+w)+2*base+x0+x1+y0+y1};
}

void impose(Mask& mask,Lower row,I wall,Bounds time,bool outward=true) {
    wall=2*wall-row.offset;
    if(std::abs(row.speed)<=500) {
        const Wide first=-Wide(time.lo)*row.speed,last=-Wide(time.hi)*row.speed;
        const I change=outward?up(std::max(first,last),scale):down(std::min(first,last),scale);
        mask.sides.push_back({row.x,row.y,wall+change});
        return;
    }
    const I orient=row.speed>0?1:-1, size=std::abs(row.speed);
    const I a=down(-Wide(row.x)*orient*scale,size),b=down(-Wide(row.y)*orient*scale,size);
    const Wide c=Wide(wall)*orient*scale;
    const bool upper=row.speed>0;
    const Affine f{a,b,upper==outward?up(c,size)+2:down(c,size)-2};
    auto& list=upper?mask.highs:mask.lows;
    if(std::none_of(list.begin(),list.end(),[&](Affine q) {
        return q.x==f.x&&q.y==f.y&&q.offset==f.offset;
    })) list.push_back(f);
}

Plane order(Affine a,Affine b) {
    return {a.x-b.x,a.y-b.y,b.offset-a.offset};
}
I integral(const std::vector<Point>& corners,Affine height,bool outward) {
    if(corners.size()<3) return 0;
    auto eval=[=](Point v) {
        const Wide numerator=Wide(height.x)*v[0]+Wide(height.y)*v[1]+Wide(height.offset)*scale;
        return std::max<I>(0,outward?up(numerator,scale):down(numerator,scale));
    };
    I result=0,zero=eval(corners[0]),left=eval(corners[1]);
    for(std::size_t j=2;j<corners.size();++j) {
        const I right=eval(corners[j]);
        const Wide numerator=cross(corners[0],corners[j-1],corners[j])*(zero+left+right);
        const Wide denominator=Wide(24)*scale*scale;
        result+=outward?up_wide(numerator,denominator):down_wide(numerator,denominator);
        left=right;
    }
    return result;
}
I integrate(const Mask& mask,bool outward=true) {
    I total=0;
    for(const Affine l:mask.lows) {
        auto bases=mask.sides;
        for(const Affine f:mask.lows) bases.push_back(order(f,l));
        for(const Affine h:mask.highs) {
            auto pieces=bases;
            for(const Affine f:mask.highs) pieces.push_back(order(h,f));
            const Plane positive=order(l,h);
            pieces.push_back(positive);
            // Trim each half-plane before rounding the vertices to the grid.
            if(!outward) for(Plane& p:pieces) p.limit-=up(std::abs(p.x)+std::abs(p.y),scale);
            const auto corners=polygon(std::move(pieces));
            total+=integral(corners,{-positive.x,-positive.y,positive.limit},outward);
        }
    }
    return total;
}

std::vector<Point> anchor(const std::array<Row,2>& rows,int sign) {
    std::vector<Plane> planes;
    const Bounds time=sign>0?extent:-extent;
    for(const Row& row:rows) {
        for(int side:{-1,1}) {
            const Lower r=lower_row(row,side,time);
            const I base=r.offset+down(std::min(Wide(r.speed)*time.lo,Wide(r.speed)*time.hi),scale);
            planes.push_back({r.x,r.y,(side>0?2*scale:0)-base});
        }
    }
    return polygon(std::move(planes));
}

Wide cube(I a) {return Wide(a)*a*a;}
Wide cap3(I radius,I height) {
    return height>0?Wide(height)*height*(3*radius-height):0;
}
Wide slab_loss(I radius,I deficit) {
    if(deficit>scale) {
        return cap3(radius,radius)+cap3(radius,radius-scale)
               +up_wide(Wide(3)*radius*radius*(deficit-scale),2);
    }
    const I shift=up(deficit,2), baseline=radius-scale/2;
    return cap3(radius,baseline+shift)+cap3(radius,baseline-shift);
}
I hole(const std::array<Row,2>& rows,const std::vector<Point>& lower,
       const std::vector<Point>& upper,I diameter,I axial,I radial,I half_height) {
    const I r=integer_sqrt(radial*radial+up(Wide(axial*axial-radial*radial)*scale*scale,
                                            diameter*diameter))+1;
    Wide outside=0;
    const std::array<Lower,4> mid{{lower_row(rows[0],-1,{0,0}),lower_row(rows[0],1,{0,0}),
                                   lower_row(rows[1],-1,{0,0}),lower_row(rows[1],1,{0,0})}};
    // Each cap sum is convex in the two anchors, so vertices suffice.
    for(Point p:lower) for(Point q:upper) {
        const I x=p[0]+q[0],y=p[1]+q[1];
        Wide cap=slab_loss(r,up(std::abs(x),2))+slab_loss(r,up(std::abs(y),2));
        auto value=[=](Lower row) {
            return down(Wide(row.x)*x+Wide(row.y)*y+Wide(2)*scale*row.offset,4*scale);
        };
        for(int i=0;i<4;i+=2)
            cap+=slab_loss(r,std::max(-scale-2*value(mid[i]),scale-2*value(mid[i+1])));
        outside=std::max(outside,cap);
    }
    const Wide ball=cube(r);
    // The height caps must leave room for the separate end-band losses.
    if(axial>half_height)
        outside+=up_wide(2*cap3(axial,axial-half_height)*ball,cube(axial));
    const Wide available=std::max<Wide>(0,4*ball-outside);
    const I core_loss=available*axial*radial*radial/(ball*scale*scale);
    return core_loss*157/150;
}

constexpr std::array<I,64> radial_base{
    506097,505862,505471,504924,504219,503357,502338,501160,
    499825,498330,496675,494861,492885,490748,488447,485983,
    483355,480560,477598,474468,471167,467696,464051,460232,
    456237,452064,447710,443174,438453,433545,428448,423160,
    417676,411994,406112,400026,393732,387228,380508,373570,
    366408,359018,351397,343537,335435,327084,318478,309612,
    300477,291068,281377,271394,261112,250522,239613,228374,
    216795,204863,192565,179886,166813,153327,139411,125045};
constexpr int cap_grid = 512;
constexpr I profile_denominator = 320;

I disk_cap(I radius,I distance) {
    if (distance>=radius) return 0;
    // Extend the cap area by its tangent at zero for outward anchor coordinates.
    if (distance<0) return up(Wide(11)*radius*radius-Wide(14)*radius*distance,7*scale);
    static const auto cap = []() {
        std::array<I,cap_grid+1> suffix{};
        constexpr I denominator=2*cap_grid;
        for (int i=cap_grid-1;i>=0;--i) {
            const I mid=2*i+1;
            const I height=integer_sqrt(Wide(scale)*scale*(denominator*denominator-mid*mid)
                                        /(denominator*denominator))+1;
            suffix[i]=suffix[i+1]+2*height;
        }
        for (I& value:suffix) value=up(value,cap_grid);
        return suffix;
    }();
    const auto cell=distance*cap_grid/radius;
    return up(Wide(radius)*radius*cap[cell],scale*scale);
}

struct ProfileEnd {
    I fraction, height_loss;
    std::array<Lower,4> walls;
};

I cap_at(const ProfileEnd& end,Point p,Point q,I radius) {
    const I t=end.fraction;
    const std::array<Wide,2> v{Wide(scale-t)*p[0]+Wide(t)*q[0],
                               Wide(scale-t)*p[1]+Wide(t)*q[1]};
    I loss = end.height_loss;
    for (const Wide coordinate:v) {
        loss+=disk_cap(radius,down(Wide(scale)*scale+coordinate,2*scale));
        loss+=disk_cap(radius,down(Wide(scale)*scale-coordinate,2*scale));
    }
    for (int i=0;i<4;++i) {
        const Lower& row=end.walls[i];
        const Wide value=Wide(row.x)*v[0]+Wide(row.y)*v[1]+Wide(row.offset)*scale*scale;
        const I distance=down(value,2*scale*scale)+(i%2==1?scale:0);
        loss+=disk_cap(radius,distance);
    }
    return loss;
}

ProfileEnd profile_end(const std::array<Row,2>& rows,I fraction,I radius) {
    const I relative = fraction-scale/2;
    const Bounds height = Bounds{relative,relative}*length;
    ProfileEnd end{fraction,
        disk_cap(radius,down(Wide(central_half_height+height.lo)*scale,height_projection_limit))+
        disk_cap(radius,down(Wide(central_half_height-height.hi)*scale,height_projection_limit)),{}};
    for (int i=0;i<4;++i) {
        auto bound=lower_row(rows[i/2],i%2==0?1:-1,height);
        bound.offset+=down(std::min(Wide(bound.speed)*height.lo,Wide(bound.speed)*height.hi),scale);
        end.walls[i]=bound;
    }
    return end;
}

I profile_hole(const std::array<Row,2>& rows,const std::vector<Point>& lower,
               const std::vector<Point>& upper,I diameter,I required) {
    struct Band {I radius; ProfileEnd first,last;};
    std::array<Band,2*radial_base.size()> bands;
    const I padding=down(Wide(diameter)*scale,length.lo)-scale;
    constexpr I step=scale/profile_denominator;
    constexpr I volume_divisor=2*profile_denominator*scale;
    Wide full=0;
    for (std::size_t i=0;i<radial_base.size();++i) {
        const I radius=down(Wide(diameter)*radial_base[i],length.lo)+padding;
        for (int direction:{-1,1}) {
            const I a=scale/2+direction*I(i)*step;
            const I b=scale/2+direction*I(i+1)*step;
            bands[2*i+(direction>0)]={radius,profile_end(rows,a,radius),profile_end(rows,b,radius)};
            full+=down(Wide(157)*2*radius*radius,50*scale);
        }
    }
    const Wide limit=full-up(Wide(required)*volume_divisor,diameter);
    if (limit<0) return 0;
    Wide worst=0;
    for(Point p:lower) for(Point q:upper) {
        Wide missing=0;
        for(const auto& band:bands) {
            missing+=cap_at(band.first,p,q,band.radius)+cap_at(band.last,p,q,band.radius);
            if (missing>limit) return 0;
        }
        worst=std::max(worst,missing);
    }
    return down(Wide(diameter)*(full-worst),volume_divisor);
}

struct Box {
    std::array<Bounds,5> b;
    // A zero upper side marks the one-wing crossing mask.
    int sign,open,side,upper_side,depth;
};

bool restrict_sixty_yaw(Box& box) {
    // The smaller horizontal component cannot supply the required open-axis reach.
    if (box.open!=0) return false;
    Bounds& inclination=box.b[0];
    const I k=inclination.lo;
    Bounds& tangent=box.b[1];
    const auto possible = [k](I t) {
        const I numerator=scale*scale-t*t, denominator=scale*scale+t*t;
        return Wide(k)*k*denominator*denominator
            <= Wide(3)*(scale*scale-k*k)*numerator*numerator;
    };
    if (!possible(tangent.lo)) return false;
    const I numerator=scale*scale-tangent.lo*tangent.lo;
    const I denominator=scale*scale+tangent.lo*tangent.lo;
    const Wide three_cosine=Wide(3)*numerator*numerator;
    const I inclination_squared=three_cosine*scale*scale /
        (three_cosine+Wide(denominator)*denominator);
    inclination.hi=std::min(inclination.hi,integer_sqrt(inclination_squared)+1);
    if (possible(tangent.hi)) return true;
    I lo=tangent.lo,hi=tangent.hi;
    while (hi-lo>1) {
        const I middle=(lo+hi)/2;
        if (possible(middle)) lo=middle;
        else hi=middle;
    }
    tangent.hi=hi;
    return true;
}

std::array<Bounds,2> angle(Bounds tangent) {
    const auto sine=[](I t, bool upper) {
        const Wide a=Wide(2)*t*scale*scale; const I b=scale*scale+t*t;
        return upper?up(a,b):down(a,b);
    };
    const auto cosine=[](I t, bool upper) {
        const Wide a=Wide(scale*scale-t*t)*scale; const I b=scale*scale+t*t;
        return upper?up(a,b):down(a,b);
    };
    return {{{cosine(tangent.hi,false),cosine(tangent.lo,true)},
             {sine(tangent.lo,false),sine(tangent.hi,true)}}};
}
struct Cap {I value,bx,bz;};

void retain_inner_wall(Mask& mask,Row row,int sign,I bound,Bounds time) {
    const Lower l=lower_row(row,-sign,time);
    impose(mask,{-l.x,-l.y,-l.speed,-l.offset},bound,time,false);
}

I anchor_clearance(Row row,int side,Bounds time,const std::vector<Point>& points) {
    const Lower l=lower_row(row,-side,time);
    const I base=l.offset+down(std::min(Wide(l.speed)*time.lo,Wide(l.speed)*time.hi),scale);
    I clearance=scale;
    for(Point v:points) {
        I lower=down(Wide(l.x)*v[0]+Wide(l.y)*v[1]+Wide(base)*scale,2*scale);
        if(side>0) lower+=scale;
        clearance=std::min(clearance,lower);
    }
    return std::max<I>(0,clearance);
}

I wing_loss(const std::array<Row,2>& rows,int open,int side,Bounds k,
            std::array<Bounds,2> shift,const std::vector<Point>& opposite,
            Bounds time,Bounds anchor_time,I clearance,I depth_min,I depth_max) {
    if(anchor_clearance(rows[open],side,anchor_time,opposite)<clearance) return 0;
    Mask mask{{{scale,0,scale-shift[0].hi},{-scale,0,scale+shift[0].lo},
               {0,scale,scale-shift[1].hi},{0,-scale,scale+shift[1].lo}},
               {{0,0,time.lo}},{{0,0,time.hi}}};
    const I low=side<0 ? -depth_max : scale+depth_min;
    const I high=side<0 ? -depth_min : scale+depth_max;
    retain_inner_wall(mask,rows[open],-1,-low,time);
    retain_inner_wall(mask,rows[open],1,high,time);
    retain_inner_wall(mask,rows[1-open],-1,0,time);
    retain_inner_wall(mask,rows[1-open],1,scale,time);
    return down(Wide(integrate(mask,false))*scale,k.hi);
}

I inner_band(const std::array<Row,2>& rows,Bounds time,int open,I low,I high) {
    Mask mask{{},{{0,0,time.lo}},{{0,0,time.hi}}};
    retain_inner_wall(mask,rows[open],-1,-low,time);
    retain_inner_wall(mask,rows[open],1,high,time);
    retain_inner_wall(mask,rows[1-open],-1,0,time);
    retain_inner_wall(mask,rows[1-open],1,scale,time);
    return integrate(mask,false);
}

I shallow_band(const std::array<Row,2>& rows,Bounds time,int open,int side,I clearance) {
    const I reach=2*clearance/5;
    if(reach==0) return 0;
    return inner_band(rows,time,open,side<0?-reach:scale,side<0?0:scale+reach);
}

I band_loss(I core,I shallow) {
    return std::max(core/2,down(Wide(core+shallow)*125,343));
}

I end_band_loss(const std::array<Row,2>& rows,const Box& box,
                const std::vector<Point>& lower,const std::vector<Point>& upper,
                bool disjoint_lower,bool disjoint_upper = false) {
    const I clearance=anchor_clearance(rows[box.open],box.side,extent,upper);
    const I bottom=-scale-extent.lo;
    const I lower_top=(disjoint_lower ? -200000 : 62500)-extent.hi;
    const I shallow_top=(disjoint_lower ? -200000 : 0)-extent.hi;
    const I upper_bottom=disjoint_upper ? 200000+extent.hi : 3937500-extent.lo;
    const I top=extent.lo+(box.upper_side!=0?scale:0);
    const I core_low=inner_band(rows,{bottom,lower_top},box.open,0,scale);
    const I core_high=inner_band(rows,{upper_bottom,top},box.open,0,scale);
    const I wing_low=shallow_band(rows,{bottom,shallow_top},box.open,box.side,clearance);
    I wing_high=0;
    if(box.upper_side!=0) {
        const int open=1-box.open;
        const I margin=anchor_clearance(rows[open],box.upper_side,-extent,lower);
        const I shallow_bottom=disjoint_upper ? 200000+extent.hi : extent.hi;
        wing_high=shallow_band(rows,{shallow_bottom,top},open,box.upper_side,margin);
    }
    const I lost=band_loss(core_low,wing_low)+band_loss(core_high,wing_high);
    return down(Wide(lost)*scale,box.b[0].hi);
}

Cap volume_cap(const Box& box,bool sixty,bool end_bands,bool larger_ellipsoid,
               bool radial_profile,bool second_wing_cut,I trial) {
    const auto [k,nt,ht,x_fraction,z_fraction]=box.b;
    const Bounds eta=sqrt(one-square(k));
    const auto [nx,nz]=angle(nt);
    const Bounds n_open=box.open==0?nx:nz;
    if(sixty && Wide(k.lo)*k.lo*scale*scale>Wide(3)*(scale*scale-k.lo*k.lo)*n_open.hi*n_open.hi)
        return {};
    const auto [u,v]=angle(ht);
    const Bounds span=(u+v)+k*(nx+nz)-length*eta;
    if(span.hi<0) return {};
    const Bounds ju=box.sign>0?-v:v,jv=box.sign>0?u:-u;
    std::array<Row,2> rows{{
        {(nx*u/k-nz*ju)*half,(nx*v/k-nz*jv)*half,eta*nx/k,{}},
        {(nz*u/k+nx*ju)*half,(nz*v/k+nx*jv)*half,eta*nz/k,{}}}};
    const Bounds fractions[2]{x_fraction,z_fraction};
    Cap result{};
    I* radii[2]{&result.bx,&result.bz};
    for(int i=0;i<2;++i) {
        auto& row=rows[i];
        auto radius=half-extent*row.speed+absolute(row.x)+absolute(row.y);
        if(radius.hi<0) return result;
        *radii[i]=radius.hi;
        radius.lo=std::max<I>(radius.lo,0);
        row.fraction=fractions[i];
    }
    const auto lower=anchor(rows,-1),upper=anchor(rows,1);
    if(lower.empty()||upper.empty()) return result;

    const I horizontal=std::max<I>(0,((length*eta-u-v)/k).lo);
    const I diameter=integer_sqrt(length.lo*length.lo+horizontal*horizontal);
    I missing=0;
    if(diameter>=4*scale) {
        const I axial=17*diameter/40-scale;
        missing=hole(rows,lower,upper,diameter,axial,3*diameter/8-scale,axial);
    }
    if(larger_ellipsoid) {
        const I padding=down(Wide(diameter)*scale,length.lo)-scale;
        const I axial=3*diameter/16+padding,radial=diameter/8+padding;
        missing=std::max(missing,hole(rows,lower,upper,diameter,axial,radial,central_half_height));
    }

    const auto mask_from=[&](Bounds time,int open,int side) {
        Mask mask{{},{{0,0,time.lo}},{{0,0,time.hi}}};
        for(int i=0;i<2;++i) {
            if(i!=open) {
                impose(mask,lower_row(rows[i],1,time),scale,time);
                impose(mask,lower_row(rows[i],-1,time),0,time);
            } else if(side<0) impose(mask,lower_row(rows[i],1,time),0,time);
            else impose(mask,lower_row(rows[i],-1,time),-scale,time);
        }
        return integrate(mask);
    };
    // The mask pieces meet only on their boundaries before enlargement.
    const I top=box.upper_side==0?2*scale:3*scale;
    const I raw_core=up(Wide(mask_from({-3*scale,top},-1,0))*scale,k.lo);
    I raw_wing=up(Wide(mask_from({-3*scale,-extent.lo},box.open,box.side))*scale,k.lo);
    if(box.upper_side!=0)
        raw_wing+=up(Wide(mask_from({extent.lo,top},1-box.open,box.upper_side))*scale,k.lo);
    result.value=std::max<I>(0,raw_core-missing)+raw_wing;
    I lower_deep=0, upper_deep=0;
    if((sixty||end_bands) && result.value>=trial && result.value<=trial+(end_bands?300000:85500)) {
        const std::array<Bounds,2> normal{nx,nz}, transverse{-nz,nx};
        constexpr Bounds deep_below{-2999500,-2810000}, twice{2*scale,2*scale};
        const auto translated_loss = [&,inclination=k,first_direction=u,second_direction=v]
            (int open,int side,I height_shift,Bounds time,Bounds anchor_time,
             const std::vector<Point>& opposite,I depth_min,I depth_max,I clearance) {
            const I displacement=side<0 ? depth_max : -depth_max;
            const Bounds translation{displacement,displacement}, vertical{height_shift,height_shift};
            const Bounds along=translation*inclination*normal[open]-vertical*eta;
            const Bounds across=translation*transverse[open];
            const std::array<Bounds,2> shift{twice*(along*first_direction+across*ju),
                                             twice*(along*second_direction+across*jv)};
            return wing_loss(rows,open,side,inclination,shift,opposite,time,anchor_time,
                             clearance,depth_min,depth_max);
        };
        lower_deep=translated_loss(box.open,box.side,2*scale,deep_below,extent,upper,
                                   900000,1350000,750000);
        if (second_wing_cut) {
            lower_deep=std::max(lower_deep,translated_loss(box.open,box.side,2*scale,
                         deep_below,extent,upper,800000,1250000,650000));
            if (box.upper_side!=0) {
                const int open=1-box.open, side=box.upper_side;
                upper_deep=std::max(
                    translated_loss(open,side,-2*scale,-deep_below,-extent,lower,900000,1350000,750000),
                    translated_loss(open,side,-2*scale,-deep_below,-extent,lower,800000,1250000,650000));
            }
        }
    }
    I deep_loss=lower_deep+upper_deep;
    if(end_bands && result.value-deep_loss>=trial && result.value<=trial+300000) {
        I loss=end_band_loss(rows,box,lower,upper,false);
        if(result.value-loss>=trial) {
            if(lower_deep)
                loss=std::max(loss,lower_deep+end_band_loss(rows,box,lower,upper,true));
            if(upper_deep)
                loss=std::max(loss,upper_deep+end_band_loss(rows,box,lower,upper,false,true));
            if(lower_deep&&upper_deep)
                loss=std::max(loss,deep_loss+end_band_loss(rows,box,lower,upper,true,true));
        }
        deep_loss=std::max(deep_loss,loss);
    }
    result.value=std::max<I>(0,result.value-deep_loss);
    if(radial_profile && result.value>=trial && result.value<=trial+160000) {
        const I need=missing+result.value-trial+1;
        const I profile=profile_hole(rows,lower,upper,diameter,need);
        if(profile>=need) result.value=std::max<I>(0,result.value-(profile-missing));
    }
    return result;
}

} // namespace

int main(int argc,char**argv) {
    if (argc==2 && std::string_view(argv[1])=="--profile-example") {
        constexpr Bounds zero{0,0};
        const std::array<Row,2> rows{{{half,zero,zero,zero},{zero,half,zero,zero}}};
        const std::vector<Point> anchor{{0,0}};
        const I cut=profile_hole(rows,anchor,anchor,length.lo,800000);
        std::cout<<cut<<'/'<<scale<<'\n';
        return cut==807762 ? 0 : 2;
    }
    if (argc==2 && std::string_view(argv[1])=="--second-wing-example") {
        const Box box{{{{866022,866026},{198,202},{246361,246364},
                         {-999993,-999989},{35960,35964}}},1,0,-1,0,0};
        const I before=volume_cap(box,true,true,true,true,false,2300000).value;
        const I after=volume_cap(box,true,true,true,true,true,2300000).value;
        std::cout<<before<<'/'<<scale<<" -> "<<after<<'/'<<scale<<'\n';
        return before==2312874 && after==2253492 ? 0 : 2;
    }
    bool alternate=false,sixty=false,end_bands=false,bridge=false;
    bool larger_ellipsoid=false,radial_profile=false,second_wing_cut=false,tight_yaw_band=false;
    I trial=target,minimum_k=777600,maximum_k=862500;
    for(int i=1;i<argc;++i) {
        const std::string_view argument(argv[i]);
        if(argument=="--alternate") alternate=true;
        else if(argument=="--sixty-degrees") sixty=true;
        else if(argument=="--end-bands") end_bands=true;
        else if(argument=="--larger-ellipsoid") larger_ellipsoid=true;
        else if(argument=="--radial-profile") radial_profile=true;
        else if(argument=="--second-wing-cut") second_wing_cut=true;
        else if(argument=="--tight-yaw-band") tight_yaw_band=true;
        else if(argument=="--bridge") bridge=true;
        else if((argument=="--target"||argument=="--min-inclination"||
                 argument=="--max-inclination") && i+1<argc) {
            const std::string_view value(argv[++i]);
            I& destination=argument=="--target" ? trial :
                           argument=="--min-inclination" ? minimum_k : maximum_k;
            const auto parsed=std::from_chars(value.data(),value.data()+value.size(),destination);
            if(parsed.ec!=std::errc{}||parsed.ptr!=value.data()+value.size())
                return 2;
        }
        else {
            std::cerr<<"usage: first-crossing [--alternate] [--sixty-degrees] [--tight-yaw-band]"
                     <<" [--end-bands] [--larger-ellipsoid] [--radial-profile] [--second-wing-cut]"
                     <<" [--bridge] [--target millionths]"
                     <<" [--min-inclination millionths] [--max-inclination millionths]\n";
            return 2;
        }
    }
    if(trial<=0||trial>6*scale||minimum_k<777600||minimum_k>maximum_k||maximum_k>950000||
       (sixty&&(bridge||minimum_k!=777600||maximum_k!=862500))||
       (tight_yaw_band&&!sixty)) return 2;
    const Bounds k=sixty ? Bounds{862500,866026} : Bounds{minimum_k,maximum_k};
    const Bounds theta{0,414214},shift{-scale,scale};
    std::vector<Box> pending;
    for(int sign:{-1,1}) for(int open:{0,1}) for(int side:{-1,1}) {
        if(sixty && side>0) continue;
        if(bridge) {
            if(open!=0) continue;
            for(int upper_side:{-1,1})
                pending.push_back({{k,theta,theta,shift,shift},sign,open,side,upper_side,0});
        } else pending.push_back({{k,theta,theta,shift,shift},sign,open,side,0,0});
    }
    I leaves=0,visited=0,largest=0,empty=0;
    int depth=0;
    while(!pending.empty()) {
        Box box=pending.back(); pending.pop_back(); ++visited;
        if (tight_yaw_band && !restrict_sixty_yaw(box)) continue;
        const Cap cap=volume_cap(box,sixty,end_bands,larger_ellipsoid,radial_profile,second_wing_cut,trial);
        if (cap.value<trial) {
            ++leaves;
            if (!cap.value) ++empty;
            largest=std::max(largest,cap.value);
            continue;
        }
        const std::array<I,5> factors{
            alternate?13*scale:16*scale,alternate?2500000:3000000,2000000,
            std::max<I>(cap.bx,20000),std::max<I>(cap.bz,20000)};
        int index=-1; Wide score=0;
        for(int i=0;i<5;++i) {
            const I w=box.b[i].hi-box.b[i].lo;
            if(w<=4) continue;
            if(Wide(w)*factors[i]>score) {score=Wide(w)*factors[i];index=i;}
        }
        if(index<0) {
            std::cout<<"Unresolved "<<cap.value<<" after "<<visited<<" boxes, flags "
                <<box.sign<<" "<<box.open<<" "<<box.side<<" "<<box.upper_side<<": ";
            for(Bounds q:box.b) std::cout<<q.lo<<","<<q.hi<<" ";
            std::cout<<'\n';
            return 2;
        }
        Box low=box,high=box;
        low.depth=high.depth=box.depth+1; depth=std::max(depth,low.depth);
        low.b[index].hi=high.b[index].lo=middle(box.b[index]);
        pending.push_back(high); pending.push_back(low);
        if(visited%5000000==0) std::cerr<<"Visited "<<visited<<", largest "<<largest<<", depth "<<depth<<'\n';
    }
    std::cout<<visited<<" visited, "<<leaves<<" leaves, "<<empty<<" zero caps, depth "
             <<depth<<", <= "<<largest<<"/"<<scale<<"\n";
    return 0;
}
