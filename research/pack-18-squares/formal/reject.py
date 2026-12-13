"""Check that both decoders fail on a false claim with a well-formed header."""

import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify import ROOT, run


def main():
    run(["lake", "build", "ConjectureLab.Pack18.Access64", "ConjectureLab.Pack18.SparseRead"])
    with TemporaryDirectory() as folder:
        trace = Path(folder) / "false.p18"
        # Only tile 0, no restrictions, grid size 8, tile 0 claimed impossible,
        # no edits. Its initial eight boxes are all still present.
        trace.write_bytes(bytes([1, 1, 0, 1, 8, 1, 1, 0]))
        path = json.dumps(str(trace), ensure_ascii=False)
        test = Path(folder) / "Reject.lean"
        test.write_text(f"""module
import ConjectureLab.Pack18.Access64
import ConjectureLab.Pack18.SparseRead
set_option Elab.async false
set_option maxRecDepth 10000
#check18 falseDense {path}
#exclude18 falseSparse {path}
""")
        result = subprocess.run(["lake", "env", "lean", str(test)], cwd=ROOT, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        errors = re.findall(r"Reject\.lean:(\d+):\d+: error: \(kernel\) application type mismatch",
                            result.stdout)
        if result.returncode != 1 or errors != ["6", "7"] or result.stdout.count("error:") != 2:
            raise SystemExit(f"Unexpected result for invalid input\n{result.stdout}")
    print("Lean's kernel rejected the false conclusion for both dense and sparse rows.")


if __name__ == "__main__":
    main()
