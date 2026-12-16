// Certify the nonlinear horizontal section bound by bipartite graph cuts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {

using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int root_scale = 1 << 19;
constexpr Int output_scale = 1'000'000'000;
constexpr Int angle_scale = 10000;
constexpr Int sqrt_two_upper = 1414214;
constexpr Int sqrt_two_scale = 1000000;
constexpr Int score_scale = 1000000;

Int ceil_div(Wide value, Wide denominator) {
    return value/denominator + (value%denominator > 0);
}

struct Range { Int lo, hi; };
using Box = std::vector<Range>;

struct Chord {
    int left, right;
    Int a, b, e, denominator;
};
using Targets = std::vector<std::vector<Chord>>;

Targets chord_constraints(int stations, bool switch_walls) {
    Targets groups(stations);
    for (int i=0; i<stations; ++i) for (int k=i+2; k<stations; ++k) {
        const Int span = k-i;
        if (4*span < 3*stations) continue;
        for (int j=i+1; j<k; ++j) {
            const Int a = k-j, b = j-i;
            const Int shorter = std::min(a,b), longer = std::max(a,b);
            const Int short_sq = shorter*shorter, long_sq = longer*longer;
            const Int unit = angle_scale*sqrt_two_scale;
            Int linear = 0;
            if (switch_walls) {
                // Round sqrt(1+(shorter/longer)^4) upwards.
                Int lo = angle_scale, hi = 3*angle_scale/2;
                while (lo+1 < hi) {
                    const Int middle = (lo+hi)/2;
                    if (middle*middle*long_sq*long_sq >=
                        angle_scale*angle_scale*(long_sq*long_sq+short_sq*short_sq))
                        hi = middle;
                    else
                        lo = middle;
                }
                linear = hi*sqrt_two_scale;
            }
            const auto allowed = [&](Int e) {
                const Wide displacement = Wide(sqrt_two_upper)*e;
                const Wide unit_sq = Wide(unit)*unit;
                if (switch_walls) {
                    const Wide scaled_norm = unit_sq*(short_sq+long_sq)
                        + long_sq*displacement*(displacement+2*linear);
                    return scaled_norm*span*span*stations*stations
                        <= unit_sq*long_sq*short_sq*(16*span*span-stations*stations);
                }
                const Wide reach = unit+displacement;
                return reach*reach*span*span*(a*a+b*b)*stations*stations
                    <= unit_sq*(16*span*span-stations*stations)*a*a*b*b;
            };
            if (!allowed(0)) continue;
            Int lo=0, hi=(switch_walls ? angle_scale/4 : angle_scale)+1;
            while (lo+1 < hi) {
                const Int middle=(lo+hi)/2;
                if (allowed(middle)) lo=middle;
                else hi=middle;
            }
            if (lo > angle_scale/4)
                throw std::logic_error("the height deduction requires thickness at most one quarter");
            if (i>=stations/4 || k<3*stations/4 || j<stations/4 || j>=3*stations/4)
                throw std::logic_error("the source and target indices must be disjoint");
            groups[j].push_back({i,k-stations/2,(angle_scale-lo)*a,
                                 (angle_scale-lo)*b,lo*span,angle_scale*span});
        }
    }
    return groups;
}

struct Penalty { int left, right; Int weight; };
struct VertexBound {
    Int constant;
    std::vector<Int> field;
    std::vector<Penalty> penalties;
};

VertexBound vertex_bound(const Box& box, const Targets& targets, Int tolerance) {
    const int sources = box.size();
    VertexBound bound{Int(targets.size()-sources)*output_scale, std::vector<Int>(sources), {}};
    for (int i=0; i<sources; ++i) {
        const Int first = i<sources/2 ? box[i].lo : box[i].hi;
        const Int last = i<sources/2 ? box[i].hi : box[i].lo;
        bound.constant += ceil_div(Wide(first)*first*output_scale, root_scale*root_scale);
        bound.field[i] = ceil_div(Wide(last*last-first*first)*output_scale, root_scale*root_scale);
    }
    for (const auto& group : targets) {
        if (group.empty()) continue;
        std::vector<Int> score;
        for (const auto& r : group) {
            const Int a = box[r.left].lo+box[r.left].hi;
            const Int b = box[r.right].lo+box[r.right].hi;
            const Wide x = r.a*a+r.b*b+2*r.e*root_scale;
            const Wide d = 2*r.denominator*root_scale;
            score.push_back(x*x*score_scale/(d*d));
        }
        const Int boundary = *std::max_element(score.begin(),score.end())-tolerance;
        const Int count = std::count_if(score.begin(),score.end(),[&](Int x) { return x>=boundary; });
        for (std::size_t j=0; j<group.size(); ++j) {
            if (score[j]<boundary) continue;
            const auto& row=group[j];
            const auto left=box[row.left], right=box[row.right];
            const Wide t=row.a*left.lo+row.b*right.hi+row.e*root_scale;
            const Wide x=row.a*(left.hi-left.lo), y=row.b*(right.hi-right.lo);
            const Wide d=row.denominator*root_scale;
            const Wide divisor=d*d*count;
            bound.constant += ceil_div(-t*t*output_scale, divisor);
            bound.field[row.left] += ceil_div((-2*t*x-x*x+x*y)*output_scale, divisor);
            bound.field[row.right] += ceil_div((2*t*y-y*y+x*y)*output_scale, divisor);
            const Int weight=x*y*output_scale/divisor;
            if (weight) bound.penalties.push_back({row.left,row.right,weight});
        }
    }
    return bound;
}

struct Edge { int to, reverse; Int remaining; };

class Flow {
public:
    explicit Flow(int nodes) : graph(nodes), level(nodes), cursor(nodes) {}

    void add(int a, int b, Int capacity, Int reverse_capacity = 0) {
        const int at_a=graph[a].size(), at_b=graph[b].size();
        graph[a].push_back({b,at_b,capacity});
        graph[b].push_back({a,at_a,reverse_capacity});
    }

    Int value(int source, int sink) {
        Int result=0;
        while (levels(source,sink)) {
            std::fill(cursor.begin(),cursor.end(),0);
            while (const Int increase=augment(source,sink,std::numeric_limits<Int>::max()))
                result+=increase;
        }
        return result;
    }

private:
    std::vector<std::vector<Edge>> graph;
    std::vector<int> level, cursor;

    bool levels(int source, int sink) {
        std::fill(level.begin(),level.end(),-1);
        std::vector<int> queue{source};
        level[source]=0;
        for (std::size_t i=0; i<queue.size(); ++i) {
            const int from=queue[i];
            for (const auto& edge : graph[from]) if (edge.remaining && level[edge.to]<0) {
                level[edge.to]=level[from]+1;
                queue.push_back(edge.to);
            }
        }
        return level[sink]>=0;
    }

    Int augment(int from, int sink, Int amount) {
        if (from==sink) return amount;
        for (int& i=cursor[from]; i<int(graph[from].size()); ++i) {
            auto& edge=graph[from][i];
            if (!edge.remaining || level[edge.to]!=level[from]+1) continue;
            const Int sent=augment(edge.to,sink,std::min(amount,edge.remaining));
            if (sent) {
                edge.remaining-=sent;
                graph[edge.to][edge.reverse].remaining+=sent;
                return sent;
            }
        }
        return 0;
    }
};

Int graph_upper(const VertexBound& bound, bool enumerate) {
    const int count=bound.field.size();
    if (enumerate) {
        Int peak=std::numeric_limits<Int>::min();
        for (Int bits=0; bits<(Int(1)<<count); ++bits) {
            Int value=bound.constant;
            for (int i=0; i<count; ++i) if ((bits>>i)&1) value+=bound.field[i];
            for (const auto& edge : bound.penalties)
                if (((bits>>edge.left)^(bits>>edge.right))&1) value-=edge.weight;
            peak=std::max(peak,value);
        }
        return peak;
    }
    const int source=count, sink=count+1;
    Flow flow(count+2);
    Int value=bound.constant;
    for (int i=0; i<count; ++i) {
        const Int field=bound.field[i];
        if (field>0) {
            flow.add(source,i,field);
            value+=field;
        } else if (field<0) flow.add(i,sink,-field);
    }
    for (const auto& edge : bound.penalties)
        flow.add(edge.left,edge.right,edge.weight,edge.weight);
    return value-flow.value(source,sink);
}

bool prove(int stations, Int target, bool alternate, bool enumerate, bool switch_walls) {
    const auto rows=chord_constraints(stations,switch_walls);
    std::vector<Box> pending{Box(stations/2,{0,root_scale})};
    Int seen=0, leaves=0, peak=0;
    while (!pending.empty()) {
        Box box=std::move(pending.back());
        pending.pop_back();
        ++seen;
        Int cap=std::numeric_limits<Int>::max();
        const std::array<Int,4> tolerances = alternate ? std::array<Int,4>{0,16000,48000,100000}
                                                       : std::array<Int,4>{0,20000,60000,120000};
        for (Int tolerance : tolerances) {
            cap=std::min(cap,graph_upper(vertex_bound(box,rows,tolerance),enumerate));
            if (4*cap<stations*target) break;
        }
        if (4*cap<stations*target) {
            ++leaves;
            peak=std::max(peak,cap);
        } else {
            const auto variation=[](Range v) { return v.hi*v.hi-v.lo*v.lo; };
            int axis=0;
            for (int i=1; i<int(box.size()); ++i)
                if (variation(box[i])>variation(box[axis]) ||
                    (alternate && variation(box[i])==variation(box[axis]))) axis=i;
            const Range v=box[axis];
            if (v.hi-v.lo<=1 || seen>=5'000'000) {
                std::cerr<<"Unresolved square-root box at "<<seen<<" nodes. Bound "
                         <<ceil_div(4*cap,stations)<<'/'<<output_scale<<".\n";
                return false;
            }
            const Int middle=(v.lo+v.hi)/2;
            box[axis].hi=middle;
            pending.push_back(box);
            box[axis]={middle,v.hi};
            pending.push_back(std::move(box));
        }
        if (seen%131072==0) std::clog<<seen<<" nodes, "<<pending.size()<<" pending.\n";
    }
    std::cout<<stations<<" stations, "<<seen<<" nodes and "<<leaves
             <<" terminal boxes, coefficient <= "<<ceil_div(4*peak,stations)<<'/'<<output_scale<<".\n";
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    bool alternate=false, enumerate=false, switch_walls=false;
    int stations=16;
    for (int i=1; i<argc; ++i) {
        const std::string_view arg=argv[i];
        if (arg=="--alternate") alternate=true;
        else if (arg=="--enumerate") enumerate=true;
        else if (arg=="--stations-32") stations=32;
        else if (arg=="--wall-switch") switch_walls=true;
        else return 1;
    }
    if (enumerate && stations>16) return 1;
    const Int target=switch_walls ?
        (stations==16 ? 2'663'000'000 : 2'630'000'000) :
        (stations==16 ? 2'670'000'000 : 2'640'000'000);
    return prove(stations,target,alternate,enumerate,switch_walls) ? 0 : 2;
}
