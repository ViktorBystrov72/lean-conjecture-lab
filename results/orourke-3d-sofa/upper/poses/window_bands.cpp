// Integer section-tail verifier with one relative angle across all heights.
//
// Input scale is 100000. The header gives angle bins, forward and reverse
// pose counts, tail step count and trial volume times scale squared, followed
// by the same-elbow cosine lower bound and cross-elbow cosine interval. Each
// pose row gives window lengths, cotangent and tangent intervals and pitch.
// The remaining rows are tail height, integration width and area bound.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;
using J = __int128_t;
constexpr I S = 100000;

I ceil_div(J a, I b) { return a / b + (a % b > 0); }
I floor_div(J a, I b) { return a / b - (a % b < 0); }

I integer_sqrt(I x) {
    if(x <= 0) return 0;
    I r = static_cast<I>(std::sqrt(static_cast<long double>(x)));
    while(J(r+1)*(r+1) <= x) ++r;
    while(J(r)*r > x) --r;
    return r;
}

I concentration(I w, I norm) {
    if(w <= 0) return 0;
    if(w >= norm) return S;
    I h = ceil_div(w*S, norm);
    if(h >= S) return S;
    if(2*h*h <= S*S) return ceil_div(282844*h-h*h, 2*S);
    return ceil_div(S*S+h*h, 2*S);
}

struct Extrema { I lo,hi; };
struct Pose { I a,b; Extrema A,B; I pitch; };
struct Angle {
    std::array<I,4> norm, det;
    I span_norm = 0, endpoint_det = 0;
};
struct Comparison {
    I length;
    std::array<I,4> cutoff;
    I first_cut;
    std::vector<Angle> angles;
};

I square_min(Extrema a, Extrema b, I c) {
    if(c >= 0) return a.lo*a.lo+b.lo*b.lo+2*c*a.lo*b.lo/S;
    I y = std::clamp(-c*a.lo,b.lo*S,b.hi*S);
    I x = std::clamp(-c*b.lo,a.lo*S,a.hi*S);
    I f = a.lo*a.lo + floor_div(J(y)*y+J(2)*c*a.lo*y,S*S);
    I g = b.lo*b.lo + floor_div(J(x)*x+J(2)*c*b.lo*x,S*S);
    return std::max<I>(0,std::min(f,g));
}

Comparison compare(Pose p, Pose q, int bins, Extrema cosine_range, bool loss_bands) {
    Comparison result{p.a+p.b+q.a+q.b,
        {p.b+q.a,std::max(p.b,q.b),std::max(p.a,q.a),q.b+p.a},0,{}};
    result.first_cut = *std::min_element(result.cutoff.begin(),result.cutoff.end());
    std::array<Extrema,4> x{p.A,p.A,p.B,p.B}, y{q.B,q.A,q.B,q.A};
    for(int j=0; j<bins; ++j) {
        I c0 = std::max(cosine_range.lo, 2*S*j/bins-S);
        I c1 = std::min(cosine_range.hi, ceil_div(2*S*(j+1),bins)-S);
        if (c0 > c1) continue;
        I c_max = std::max(std::abs(c0),std::abs(c1));
        I c_min = c0<=0 && c1>=0 ? 0 : std::min(std::abs(c0),std::abs(c1));
        I s_min = integer_sqrt(S*S-c_max*c_max);
        I s_max = integer_sqrt(S*S-c_min*c_min)+1;
        std::array<I,4> cosines{c0,-c1,-c1,c0};
        Angle angle{};
        for(int k=0; k<4; ++k) {
            I sq = square_min(x[k],y[k],cosines[k]);
            I correction = ceil_div(2*(x[k].hi*q.pitch+y[k].hi*p.pitch)*s_max,S);
            angle.norm[k] = std::max(integer_sqrt(sq)-p.pitch-q.pitch,
                                      integer_sqrt(sq-correction));
        }
        I e_p = p.pitch + ceil_div(q.pitch*c_max,S);
        I e_q = q.pitch + ceil_div(p.pitch*c_max,S);
        I c_p = p.A.lo+p.B.lo, c_q = q.A.lo+q.B.lo;
        angle.det = {c_q*std::max<I>(0,p.A.lo*s_min/S-e_q),
                     c_p*std::max<I>(0,q.B.lo*s_min/S-e_p),
                     c_p*std::max<I>(0,q.A.lo*s_min/S-e_p),
                     c_q*std::max<I>(0,p.B.lo*s_min/S-e_q)};
        if (loss_bands) {
            const Extrema p_sum{c_p,p.A.hi+p.B.hi}, q_sum{c_q,q.A.hi+q.B.hi};
            angle.span_norm = integer_sqrt(square_min(p_sum,q_sum,-c1));
            const I product_difference = std::max({I(0),
                p.A.lo*q.B.lo-q.A.hi*p.B.hi, q.A.lo*p.B.lo-p.A.hi*q.B.hi});
            angle.endpoint_det = std::max<I>(0,floor_div(J(product_difference)*s_min,S)
                                              -p_sum.hi*e_p-q_sum.hi*e_q);
        }
        result.angles.push_back(angle);
    }
    return result;
}


using Step = std::array<I,3>;
constexpr std::array<int,4> masks{3,5,10,12};

I cap_at(const Angle& angle, int active, I width) {
    I det = 0, norm = 0;
    for(int j=0; j<4; ++j) {
        if(active & (1<<j)) norm = std::max(norm,angle.norm[j]);
        if((active&masks[j])==masks[j]) det=std::max(det,angle.det[j]);
    }
    I cap = concentration(width,norm);
    if(det) cap = std::min(cap,ceil_div(S*width*width,det));
    // Both common endpoint bands are active. Their joint loss polygon has
    // a third strip and area at most three quarters of the enclosing square.
    if ((active&6)==6) {
        if (angle.span_norm) cap = std::min(cap,concentration(width,angle.span_norm));
        if (angle.endpoint_det)
            cap = std::min(cap,ceil_div(J(3)*S*width*width,4*angle.endpoint_det));
    }
    return cap;
}

int active_bands(const Comparison& cmp, I u) {
    int active = 0;
    for(int j=0; j<4; ++j)
        if(cmp.cutoff[j]<=u) active |= (1<<j);
    return active;
}

bool condition_on_volume(const Comparison& cmp, std::vector<Step>& steps, I target) {
    auto first = std::lower_bound(steps.begin(),steps.end(),cmp.first_cut,
            [](const Step& step,I u){return step[0]<u;});
    I prefix = 0;
    for(auto pos=steps.begin();pos!=first;++pos) prefix+=(*pos)[1]*(*pos)[2];
    if(prefix>=target || first==steps.end()) return true;
    std::vector<int> masks;
    std::vector<I> widths;
    for(auto pos=first;pos!=steps.end();++pos) {
        masks.push_back(active_bands(cmp,(*pos)[0]));
        widths.push_back(cmp.length-2*(*pos)[0]);
    }
    std::vector<const Angle*> survivors;
    for(const Angle& angle : cmp.angles) {
        I volume = prefix;
        auto step=first;
        for(std::size_t j=0;j<widths.size();++j,++step) {
            I cap=std::min((*step)[2],cap_at(angle,masks[j],widths[j]));
            volume+=(*step)[1]*cap;
            if(volume>=target)break;
        }
        if(volume>=target)survivors.push_back(&angle);
    }
    if(survivors.empty()) {
        for(Step& step:steps) step[2]=0;
        return false;
    }
    if(survivors.size()!=cmp.angles.size()) {
        auto step=first;
        for(std::size_t j=0;j<widths.size();++j,++step) {
            I bound=0;
            for(const Angle* angle:survivors) {
                bound=std::max(bound,cap_at(*angle,masks[j],widths[j]));
                if(bound>=(*step)[2]) break;
            }
            (*step)[2]=std::min((*step)[2],bound);
        }
    }
    return true;
}

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const bool loss_bands = argc==2 && std::string(argv[1])=="--loss-bands";
    if (argc!=1 && !loss_bands) return 1;
    int bins, n, reverse_count, step_count;
    I target, same_lo;
    Extrema cross_range;
    if (!(std::cin >> bins >> n >> reverse_count >> step_count >> target
                   >> same_lo >> cross_range.lo >> cross_range.hi)) return 1;
    if (bins < 1 || bins > 512 || n < 2 || n > 2000 ||
        reverse_count < 0 || reverse_count > n || step_count < 1 || step_count > 400000 ||
        same_lo < -S || same_lo > S || cross_range.lo < -S || cross_range.hi > S ||
        cross_range.lo > cross_range.hi)
        return 1;
    std::vector<Pose> poses(n), reverse(reverse_count);
    for(auto& group : { &poses, &reverse}) {
        for(Pose& p : *group) {
            if (!(std::cin >> p.a >> p.b >> p.A.lo >> p.A.hi >> p.B.lo >> p.B.hi >> p.pitch))
                return 1;
            for (I value : {p.a, p.b, p.A.lo, p.A.hi, p.B.lo, p.B.hi, p.pitch})
                if (value < 0 || value > 2000000) return 1;
            if (p.A.lo > p.A.hi || p.B.lo > p.B.hi) return 1;
        }
    }
    std::vector<Comparison> pairs;
    for(int i=0; i<n; ++i) {
        for(int j=0; j<n; ++j)
            if(i!=j) pairs.push_back(compare(poses[i],poses[j],bins,{same_lo,S},loss_bands));
        for(const Pose& p : reverse) pairs.push_back(compare(poses[i],p,bins,cross_range,loss_bands));
    }
    std::stable_sort(pairs.begin(),pairs.end(),[](const Comparison& a,const Comparison& b) {
        return a.first_cut < b.first_cut;
    });
    std::vector<Step> steps(step_count);
    for(Step& step:steps) {
        I& u=step[0]; I& weight=step[1]; I& cap=step[2];
        if (!(std::cin >> u >> weight >> cap) ||
            u < 0 || u > 4*S || weight <= 0 || weight > S || cap < 0 || cap > S)
            return 1;
        for(const Comparison& cmp : pairs) {
            if(cap==0 || u<cmp.first_cut) break;
            I w = cmp.length-2*u;
            if(w<=0) { cap=0; break; }
            int active=active_bands(cmp,u);
            I worst = 0;
            for(const Angle& angle : cmp.angles) {
                worst = std::max(worst,cap_at(angle,active,w));
                if(worst>=cap) break;
            }
            cap = std::min(cap,worst);
        }
    }
    if(target>0) {
        const std::size_t stride=std::max<std::size_t>(1,pairs.size()/256);
        for(std::size_t i=0;i<pairs.size();i+=stride)
            if(!condition_on_volume(pairs[i],steps,target)) break;
    }
    for(const Step& step:steps)
        std::cout << step[0] << ' ' << step[1] << ' ' << step[2] << '\n';
    return !std::cin;
}
