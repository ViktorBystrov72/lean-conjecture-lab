"""Find closed comparison trees covering the canonical cases.

The published cuts from Mira Cult are search input. The Lean checker validates
the selected leaf of every path, including all changes of the coordinate frame.
"""
import argparse
from fractions import Fraction
from pathlib import Path
from collections import Counter
from functools import lru_cache
import sys

from generate_orbits import action, inventory, mask, mirrors

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "research/pack-18-squares/follow-up/endpoint-cover"))
import verify

M = 4822876
OUT = ROOT / "ConjectureLab/Pack18/PartitionData.lean"
EXCEPTIONAL = (53, 55, 82, 92, 115, 137)


def decode(flat, scale):
    for i,kind,n in zip(flat[::3], flat[1::3], flat[2::3], strict=True):
        yield i,kind//2,Fraction(n,scale if kind>=4 else 1),kind%2==0


def paths(i, t, tables):
    if i in EXCEPTIONAL:
        m = mask(t)
        roots = verify.normalized_roots(i,tables,m,set(range(21))-set(t))
        return [(f"{j}.{k}",tuple(decode(a+b,128)))
                for j,(a,lst) in enumerate(roots) for k,(b,_,_) in enumerate(lst)]
    s, rows = tables["n18-482-base.json"][f"{mask(t):x}"]
    return [(str(k),tuple(decode(b,s))) for k,(b,_,_) in enumerate(rows)]


def pull(cut,g):
    i,d,v,upper = cut
    original = next(j for j in range(21) if action(j,g)==i)
    if d==2:
        if g.bit_count()%2:
            upper = not upper
            v = (1-v)/(1+v)
    else:
        if (g >> (d+1)) & 1:
            upper = not upper
            v = M-v
        d = d ^ (g & 1)
    return original,d,v,upper


def tree(t, regions, start=0, use_images=True):
    """At each fork both half spaces include equality. No strict gap is possible."""
    groups=[g for g in range(8) if {action(i,g) for i in t}==set(t)] if use_images else [0]
    def options():
        for k,(_,cs) in enumerate(regions,start):
            for g in groups:
                lifted=tuple(pull(c,g) for c in cs)
                # Discard paths known empty before any geometric restrictions.
                if any(a[:2]==b[:2] and a[3] and not b[3] and a[2]<b[2]
                       for a in lifted for b in lifted):
                    continue
                yield (k,g,lifted)

    @lru_cache(None)
    def walk(choices):
        if not choices:
            raise ValueError("No cover")
        if not choices[0][2]:
            return choices[0][:2]
        for k,g,cuts in choices:
            if not cuts:
                return k,g

        freq = Counter(c[:3] for _,_,cuts in choices for c in cuts)
        def narrow(key, upper):
            candidates=[]
            i,d,q = key
            for k,g,cuts in choices:
                left=[]
                for ii,dd,v,u in cuts:
                    if (i,d)==(ii,dd):
                        if u == upper:
                            if (upper and q<=v) or (not upper and q>=v):
                                continue
                        elif (upper and q<=v) or (not upper and q>=v):
                            break
                    left.append((ii,dd,v,u))
                else:
                    candidates.append((k,g,tuple(left)))
            return tuple(candidates)

        def cost(key):
            a,b = narrow(key,True),narrow(key,False)
            return len(a)+len(b),max(len(a),len(b)),-freq[key]
        # Prefer comparisons shared by many domains. In a slab family the
        # earliest possible threshold limits the depth of most covered paths.
        shortlist = [key for key,_ in freq.most_common(12)]
        best=min(shortlist,key=cost)
        return best,walk(narrow(best,True)),walk(narrow(best,False))
    return walk(tuple(options()))


def lean_test(key):
    i,d,v=key
    if d==2:
        return f".angle {i} {v.numerator} {v.denominator}"
    return f".{'xy'[d]} {i} {v.numerator}"


def lean_tree(node):
    if len(node)==2:
        k,g=node
        s=f".leaf {k}"
        for m in reversed(mirrors(g)):
            s=f".mirror {m} ({s})"
        return s
    key,left,right=node
    return f".fork ({lean_test(key)}) ({lean_tree(left)}) ({lean_tree(right)})"


def minimum_tree(t, tables):
    """Choose a least coordinate among the four symmetric expressions in class 53."""
    rows = tables["full-endpoint-mask-cases.json"]
    right = None
    last = sum(len(leaves) for _,_,leaves in rows)
    for lo,hi,leaves in reversed(rows):
        last -= len(leaves)
        tail = [(str(k),tuple(decode(b,128))) for k,(b,_,_) in enumerate(leaves)]
        proof = lean_tree(tree(t,tail,start=last,use_images=False))
        if hi is None:
            right = proof
            continue
        for g in reversed((0,1,6,7)):
            i,d,v,upper = pull((5,1,Fraction(hi),True),g)
            sub = proof
            for m in reversed(mirrors(g)):
                sub = f".mirror {m} ({sub})"
            if upper:
                right = f".fork ({lean_test((i,d,v))}) ({sub}) ({right})"
            else:
                right = f".fork ({lean_test((i,d,v))}) ({right}) ({sub})"
    assert right is not None and last == 0
    return right


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source",type=Path)
    ap.add_argument("--stats",action="store_true")
    args=ap.parse_args()
    tables=verify.inputs(args.source)
    reps,_=inventory()
    out = ["module", "", "public import ConjectureLab.Pack18.CutTree", "",
           "/-! Generated by research/pack-18-squares/formal/generate_partition.py.",
           "Source cuts from Mira Cult's unit-square-packing-18 study at",
           verify.PIN + ". Paths and coverage are rechecked by the kernel. -/",
           "@[expose] public section", "namespace ConjectureLab.Pack18", "",
           "set_option maxRecDepth 16384", "set_option maxHeartbeats 24000000", ""]
    total=0
    for i,t in enumerate(reps):
        regions=paths(i,t,tables)
        total+=len(regions)
        if i == 53:
            code=minimum_tree(t,tables)
        else:
            code=lean_tree(tree(t,regions,use_images=i in (82,92)))
        if i in EXCEPTIONAL:
            print(i,len(regions),code.count('.leaf'),len(code),flush=True)
        out.extend([f"def regions{i} : List Region := ["])
        for k,(leaf,cuts) in enumerate(regions):
            cs=", ".join(f"⟨{lean_test(key)}, {str(upper).lower()}⟩" for *key,upper in cuts)
            comma="," if k+1<len(regions) else ""
            out.append(f"  [{cs}]{comma} -- {leaf}")
        out.extend(["]", "", f"def proof{i} : CutTree := {code}", ""])
    print(f"{len(reps)} classes, {total} original terminal records.")
    if args.stats:
        return
    for kind,typ in [("regions","List Region"),("proof","CutTree")]:
        out += [f"def {kind}Table : List ({typ}) := ["]
        out += ["  "+", ".join(f"{kind}{j}" for j in range(i,min(i+8,187)))+
                ("," if i+8<187 else "") for i in range(0,187,8)]
        out += ["]",""]
    out += ["def regions (i : ClassId) := regionsTable.getD i []",
            "def partitionTree (i : ClassId) := proofTable.getD i (.leaf 0)", "",
            "theorem checked_partitions : ∀ i : ClassId,",
            "    (partitionTree i).check (regions i) (holes i) (holes i) [] = true := by",
            "  decide +kernel", "", "end ConjectureLab.Pack18", ""]
    OUT.write_text("\n".join(out))


if __name__=="__main__":
    main()
