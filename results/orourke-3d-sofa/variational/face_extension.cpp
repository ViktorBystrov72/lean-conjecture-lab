// Check added prisms against the full Bernstein clause stream of the saved path.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Wide = __int128_t;
using Point = std::array<Int,3>;
constexpr Int scale = 1LL<<30;
constexpr Int axial_step = scale/32768;
constexpr Int transverse_step = scale/4096;

struct Box { Point lo, hi; };
struct Row { Point normal; Int constant; };

struct Patch {
    Box old, base;
    Row cut;
    Int plus, minus;
    bool found_cut = false;
};

bool same_row(const Row& a, const Row& b) {
    return a.normal==b.normal && a.constant==b.constant;
}

bool valid_row(const Row& row) {
    for (Int coefficient : row.normal) {
        if (coefficient < -1000000000 || coefficient > 1000000000) return false;
    }
    return -1000000000<=row.constant && row.constant<=1000000000;
}

Wide minimum(const Row& row, const Box& box) {
    Wide value = Wide(row.constant)*scale;
    for (std::size_t i=0;i<row.normal.size();++i)
        value += Wide(row.normal[i])*(row.normal[i]>=0 ? box.lo[i] : box.hi[i]);
    return value;
}

Patch read_patch(std::istream& input, std::set<Int>& slabs) {
    Int old, j, k, anchor, far, v0, v1, w0, w1, depth, plus, minus;
    Row cut;
    if (!(input>>old>>j>>k>>anchor>>far>>v0>>v1>>w0>>w1>>depth
          >>cut.normal[0]>>cut.normal[1]>>cut.normal[2]>>cut.constant>>plus>>minus))
        throw std::runtime_error("missing patch coordinates");
    if (old<0 || old>=4*32768 || j<0 || j>=4096 || k<0 || k>=4096
        || anchor<0 || anchor>4*scale || far<0 || far>4*scale
        || depth<=0 || depth>axial_step || plus<0 || minus<0
        || plus>scale*scale || minus>scale*scale || !valid_row(cut))
        throw std::runtime_error("invalid patch coordinates");

    const Box cell{{old*axial_step,j*transverse_step,k*transverse_step},
                   {(old+1)*axial_step,(j+1)*transverse_step,(k+1)*transverse_step}};
    const Int direction = far>anchor ? 1 : -1;
    if (far!=anchor+direction*axial_step || anchor!=(direction>0 ? cell.hi[0] : cell.lo[0])
        || !slabs.insert(std::min(anchor,far)).second
        || v0<cell.lo[1] || v0>=v1 || v1>cell.hi[1]
        || w0<cell.lo[2] || w0>=w1 || w1>cell.hi[2])
        throw std::runtime_error("invalid shared face or overlapping axial slabs");

    const Box base{{anchor+std::min<Int>(0,direction*depth),v0,w0},
                   {anchor+std::max<Int>(0,direction*depth),v1,w1}};
    const std::array tangent{cut.normal[2],-cut.normal[1]};
    for (std::size_t i=0;i<tangent.size();++i) {
        const Wide pos=Wide(plus)*tangent[i], neg=-Wide(minus)*tangent[i];
        if (Wide(scale)*base.lo[i+1]+std::min({Wide(0),pos,neg})<0
            || Wide(scale)*base.hi[i+1]+std::max({Wide(0),pos,neg})>Wide(scale)*scale)
            throw std::runtime_error("translated rectangle leaves the material block");
    }
    const Wide maximum_at_far = Wide(cut.constant)*scale+Wide(cut.normal[0])*far
        + Wide(cut.normal[1])*(cut.normal[1]>=0?v1:v0)
        + Wide(cut.normal[2])*(cut.normal[2]>=0?w1:w0);
    if (maximum_at_far>=0) throw std::runtime_error("patch is not separated from the old hull");
    return {cell,base,cut,plus,minus};
}

bool check_clause(Patch& patch, const std::array<Row,2>& rows, int count) {
    bool anchor = false, positive = false, negative = false;
    for (int branch=0;branch<count;++branch) {
        const Row& row=rows[branch];
        if (count==1 && same_row(row,patch.cut)) patch.found_cut=true;
        anchor |= minimum(row,patch.old)>=0;
        const Wide base=minimum(row,patch.base)*scale;
        const Wide drift=Wide(row.normal[1])*patch.cut.normal[2]
                        -Wide(row.normal[2])*patch.cut.normal[1];
        positive |= base+std::min(Wide(0),drift*patch.plus)>=0;
        negative |= base+std::min(Wide(0),-drift*patch.minus)>=0;
    }
    return anchor && positive && negative;
}

Wide volume_numerator(const Patch& patch) {
    const Int width = patch.base.hi[1]-patch.base.lo[1];
    const Int height = patch.base.hi[2]-patch.base.lo[2];
    const Int depth = patch.base.hi[0]-patch.base.lo[0];
    const Wide extra_area = Wide(patch.plus+patch.minus)
        *(Wide(std::abs(patch.cut.normal[2]))*height+Wide(std::abs(patch.cut.normal[1]))*width);
    return depth*(Wide(scale)*width*height+extra_area);
}

std::string decimal(Wide value) {
    std::string result;
    do {
        result.push_back(static_cast<char>('0'+value%10));
        value /= 10;
    } while (value);
    std::reverse(result.begin(),result.end());
    return result;
}

int main(int argc, char** argv) {
    if (argc!=2) throw std::invalid_argument("provide the patch file");
    std::ifstream input(argv[1]);
    int count;
    if (!(input>>count) || count<1 || count>1000) throw std::runtime_error("invalid patch count");
    std::set<Int> slabs;
    std::vector<Patch> patches;
    for (int i=0;i<count;++i) patches.push_back(read_patch(input,slabs));
    std::string extra;
    if (input>>extra) throw std::runtime_error("extra patch rows");

    int clauses;
    if (!(std::cin>>clauses) || clauses!=2712822) throw std::runtime_error("invalid clause count");
    for (int i=0;i<clauses;++i) {
        int branches;
        if (!(std::cin>>branches) || branches<1 || branches>2)
            throw std::runtime_error("invalid clause");
        std::array<Row,2> rows;
        for (int j=0;j<branches;++j) {
            Row& row=rows[j];
            if (!(std::cin>>row.normal[0]>>row.normal[1]>>row.normal[2]>>row.constant)
                || !valid_row(row)) throw std::runtime_error("invalid wall row");
        }
        for (auto& patch:patches)
            if (!check_clause(patch,rows,branches)) throw std::runtime_error("a patch fails a clause");
    }
    if (std::cin>>extra) throw std::runtime_error("extra clause rows");

    Wide added=0;
    for (const auto& patch:patches) {
        if (!patch.found_cut) throw std::runtime_error("a separating row is absent");
        added+=volume_numerator(patch);
    }
    Wide denominator = Wide(1)<<120;
    while (denominator>1 && added%2==0) {
        added/=2;
        denominator/=2;
    }
    std::cout<<count<<" verified prisms with added volume "
             <<decimal(added)<<'/'<<decimal(denominator)<<".\n";
}
