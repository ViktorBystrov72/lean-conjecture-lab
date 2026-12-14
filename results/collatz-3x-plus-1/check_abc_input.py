"""Type-check the effective abc parameter against the pinned theorem type.

The argument is the directory lean/OAI/NumberTheory/ABC from openai/math
at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The Lean comparison receives a theorem as a hypothesis and uses the source
definitions of the radical and the height threshold. It imports no proof
from that repository.
"""

import hashlib
import subprocess
import sys
from pathlib import Path


DIGESTS = {
    "Basic.lean": "a5954693027ba9fe7d0419c87618cafaaeaf83721fce8975d7bb2d95e34ed80e",
    "Effective/Statement.lean": "c34ba19ba6b70ac92102301db49328c99201b84ed65722fdbed7732a3f7ec9eb",
    "Effective/Main.lean": "f96b17afb1865ee2e3dc53ae407da2210eaba88586c6366625cbc790be47958c",
}


def pinned(root: Path, name: str) -> str:
    data = (root / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGESTS[name]:
        raise ValueError(f"Expected the pinned source for {name}")
    return data.decode("utf-8")


def comparison(root: Path) -> str:
    basic = pinned(root, "Basic.lean")
    statement = pinned(root, "Effective/Statement.lean")
    main = pinned(root, "Effective/Main.lean")
    radical = basic[basic.index("def radical "):].split("\n\n", 1)[0]
    constants = statement[statement.index("noncomputable def wittLength "):].split(
        "\n\n/-- Threshold and valid multiplier", 1
    )[0]
    signature = main.split("public theorem log_radical_bound :", 1)[1].split(" :=", 1)[0]
    return f"""import ConjectureLab.CollatzABCInput
namespace RadicalInput

{radical}

{constants}

theorem transfer (external :{signature}) :
    ConjectureLab.Collatz.ABC.LogInput := external

#print axioms transfer

end RadicalInput
"""


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 check_abc_input.py PATH/lean/OAI/NumberTheory/ABC")
    try:
        code = comparison(Path(sys.argv[1]))
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    subprocess.run(
        ["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "--stdin"],
        input=code,
        text=True,
        cwd=Path(__file__).resolve().parents[2],
        check=True,
    )
