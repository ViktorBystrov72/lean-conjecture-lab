"""Type-check our implication against the pinned curve period statements.

Pass the local path to OpenAI's ApproximationAndSubspace.lean. Only the
definitions and the types of the irrationality and integer subspace
theorems enter the comparison. Both proofs remain explicit parameters.
"""

import hashlib
import subprocess
import sys
from pathlib import Path


SHA256 = "a99f8f718fae925555f4c2f2bd1e98b755d791c5ee09ec4e12c5d27d84601227"

HEADER = """import ConjectureLab.CollatzCurveRatio
import ConjectureLab.CollatzSparseSubspace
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

open ConjectureLab.Collatz.Sparse
attribute [local instance] ConjectureLab.Collatz.Sparse.primeFact

theorem rational (external : ∀ __SUBSPACE__) : RationalCase := by
  classical
  intro k pk c ε he
  let I := Fin (k+1)
  let A : Matrix I I ℂ := 1
  have ha : LinearIndependent ℂ A.row := by
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    simp [A]
  have ha' (i j : I) : A i j ∈ curvePeriodField := by
    rw [show A = 1 by rfl, Matrix.one_apply]
    split <;> simp
  have hd : 2 ≤ Fintype.card I := by simp [I]; omega
  obtain ⟨U,proper,cover⟩ := external places I hd A (fun p => localMatrix c p.val) ha
    (fun _ => independent _) ha' (fun _ i j => algebraic _ i j) ε he
  refine ⟨U,proper,fun w nz h => cover w nz ?_⟩
  simp only [A,Matrix.one_mulVec]
  exact h

#print axioms rational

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
    subspace = source.split("theorem integer_subspace ", 1)[1].split(" := by", 1)[0]
    for name in ("hd", "ha", "hb", "hA", "hB", "hε"):
        subspace = subspace.replace(f"({name} :", f"(_{name} :")
    subspace = subspace.replace("(_hε : 0 < ε) :", "(_hε : 0 < ε),")
    return HEADER + definitions + BRIDGE.replace("__SIGNATURE__", signature).replace("__SUBSPACE__", subspace)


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
