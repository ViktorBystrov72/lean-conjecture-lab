"""Generate kernel-checked exclusions for subsets of the rack."""
from pathlib import Path
from functools import cache
from generate_orbits import action, inventory
from emit import binary

ROOT = Path(__file__).resolve().parents[3]
DIR = ROOT / "ConjectureLab/Pack18/Verified"
FOLDER = Path(__file__).resolve().parent / "certificates"


@cache
def representatives():
    return inventory()[0]


def witnesses(mask):
    for index,triple in enumerate(representatives()):
        for g in range(8):
            if all(not (mask >> action(i,g)) & 1 for i in triple):
                yield index,g
                break


def emit(mask, path, *, size=64, sparse=False, directory=DIR, certs=FOLDER):
    name = f"{mask:x}"
    output = certs / (name + ".p18")
    binary(path, output, mask)
    codes = list(witnesses(mask))
    text = ",\n".join("  "+", ".join(f"({i},{g})" for i,g in codes[k:k+8])
                       for k in range(0,len(codes),8))
    grid = f"Access{size}\npublic import ConjectureLab.Pack18.SparseRead" if sparse else f"Shared{size}"
    command = "#exclude18" if sparse else "#check18"
    (directory / f"Mask{name}.lean").write_text(f"""module

public import ConjectureLab.Pack18.{grid}
public import ConjectureLab.Pack18.Subsets

/-! A common obstruction for {len(codes)} rack classes, up to square symmetries. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified
open Clip

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

{command} proof{name} "{(FOLDER / output.name).relative_to(ROOT)}"

def images{name} : List (ClassId × Nat) := [
{text}]

theorem covered{name} : ∀ i ∈ images{name}.map Prod.fst, Excluded i :=
  exclude_many (mask:=0x{name}) (cases:=images{name}) proof{name} (by decide +kernel)

end ConjectureLab.Pack18.Verified
""")
    print(name,len(codes),output.stat().st_size)
