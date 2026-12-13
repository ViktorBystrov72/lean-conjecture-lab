"""Write imports and explicit proof terms that Lean checks against its partition."""
from collections import defaultdict
import json
from pathlib import Path

from leaf import HERE, OUTPUT, name
from obstruction import witnesses


def assemble(plan, output=OUTPUT):
    masks = json.loads((HERE / "masks.json").read_text())
    families = sorted(masks, key=lambda x: -len(list(witnesses(int(x,16)))))
    ids = set()
    for mask in families:
        ids.update(i for i, _ in witnesses(int(mask, 16)))
    terms = defaultdict(dict)
    imports = defaultdict(list)
    for indices, recipe, _, _ in plan:
        i, first = recipe[:2]
        assert indices[0] == first
        module = name(i, first)
        imports[i].append(module)
        for k in indices:
            assert k not in terms[i]
            terms[i][k] = module + (".done" if k == first else f".done{k}")
    assert not ids.intersection(terms)
    assert ids.union(terms) == set(range(187))
    for i, proofs in sorted(terms.items()):
        length = len(proofs)
        assert sorted(proofs) == list(range(length))
        lines = ["module", "", "public import ConjectureLab.Pack18.Complete"]
        lines.extend("public import ConjectureLab.Pack18.Verified." + m for m in imports[i])
        lines.extend(["", f"/-! All {length} terminal regions of class {i}. -/",
                      "@[expose] public section", "namespace ConjectureLab.Pack18.Verified", "",
                      "set_option maxRecDepth 10000", "set_option maxHeartbeats 10000000", "",
                      f"theorem excluded{i} : Excluded {i} :=",
                      f"  checked_class (i:={i}) (n:={length})",
                      "    " + "⟨" * length + "trivial,"])
        lines.extend(f"      {proofs[k]}⟩" + ("," if k+1 < length else "") for k in range(length))
        lines.extend(["    (by decide +kernel)", "", "end ConjectureLab.Pack18.Verified", ""])
        (output / f"Class{i}.lean").write_text("\n".join(lines))
    lines = ["module", "", "public import ConjectureLab.Pack18.Complete"]
    lines.extend(f"public import ConjectureLab.Pack18.Verified.Mask{m}" for m in families)
    lines.extend(f"public import ConjectureLab.Pack18.Verified.Class{i}" for i in sorted(terms))
    blocks = [f"  ⟨images{m}.map Prod.fst, covered{m}⟩" for m in families]
    blocks.extend(f"  Block.one {i} excluded{i}" for i in sorted(terms))
    lines.extend(["", "/-! # Exhaustion of the canonical classes",
                  f"{len(ids)} classes are excluded by common subsets of the rack.",
                  f"The other {len(terms)} use all {sum(map(len,terms.values()))} entries in their region lists.",
                  "The final coverage computation is checked by kernel reduction.", "-/",
                  "@[expose] public section", "namespace ConjectureLab.Pack18",
                  "open Verified", "", "private def families : List Block := [",
                  ",\n".join(blocks) + "]", "", "set_option maxRecDepth 10000 in",
                  "set_option maxHeartbeats 10000000 in",
                  "theorem all_exclusions : ∀ i, Excluded i :=",
                  "  Block.complete (all:=families) (by decide +kernel)", "",
                  "theorem all_terminals (i : ClassId) (cs : Region) : Terminal i cs :=",
                  "  fun L p large small h _ => all_exclusions i L p large small h", "",
                  "end ConjectureLab.Pack18", ""])
    (output.parent / "AllClasses.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    assemble(json.loads((HERE / "plan.json").read_text()))
