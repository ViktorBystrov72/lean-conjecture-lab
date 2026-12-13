"""Type-check our implication against the pinned curve period statements.

Pass the local path to OpenAI's ApproximationAndSubspace.lean. Only the
definitions and type of the irrationality theorem enter the comparison.
The external proof remains an explicit argument to the Lean theorem.
"""

import hashlib
import subprocess
import sys
from pathlib import Path


SHA256 = "a99f8f718fae925555f4c2f2bd1e98b755d791c5ee09ec4e12c5d27d84601227"

HEADER = """import ConjectureLab.CollatzCurveRatio
namespace CurveInput
open KaehlerDifferential Filter ConjectureLab.Collatz.CurveBounds
noncomputable section

"""

BRIDGE = """
theorem field_contains : ContainsIntegrals curvePeriodField := by
  intro A _ _ s hr c hd e₀ e₁ f g
  apply IntermediateField.subset_adjoin
  refine ⟨A, inferInstance, inferInstance, s, c, hr, ?_, ?_, e₀, e₁, [[(f,g)]], ?_⟩
  · exact fun f => (hd f).continuous.continuousOn
  · refine ⟨1, fun i => i, by simp, by simp, ?_⟩
    intro i _
    exact ⟨by simp, fun x => (hd x).contDiffOn⟩
  · simp [iteratedIntegral]

theorem transfer (external : ∀ __SIGNATURE__) :
    Sharp := sharp_of_curve_estimate field_contains external

#print axioms field_contains
#print axioms transfer

end
end CurveInput
"""


def comparison(data: bytes) -> str:
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError("Expected the exact OpenAI math source pinned in curve-periods.md")
    source = data.decode("utf-8")
    definitions = source[source.index("local notation"):source.index("private theorem integral_eq")]
    signature = source.split("theorem irrationality_exponent ", 1)[1].split(" := by", 1)[0]
    # Convert the declaration to the type of a parameter. Only proof binder
    # names change, to satisfy the unused-variable linter on the new type.
    signature = signature.replace("(hξ :", "(_hξ :").replace("(hi : Irrational ξ) :", "(_hi : Irrational ξ),")
    return HEADER + definitions + BRIDGE.replace("__SIGNATURE__", signature)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 check_curve_input.py PATH/ApproximationAndSubspace.lean")
    try:
        code = comparison(Path(sys.argv[1]).read_bytes())
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    subprocess.run(
        ["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "--stdin"],
        input=code,
        text=True,
        cwd=Path(__file__).resolve().parents[2],
        check=True,
    )
