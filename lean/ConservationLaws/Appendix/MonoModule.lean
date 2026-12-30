/-
Equation `app-m-eq:module` of Appendix `app-sec:laws` ("Multiplication by functions"):
`[φ Z, φ' Z'] = φ φ' [Z, Z'] + φ (Z φ') Z' - φ' (Z' φ) Z`, with the bracket
`[V, W](θ) = DW(θ) V(θ) - DV(θ) W(θ)` of Mathlib.
-/
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Module

namespace ConservationLaws.Appendix.MonoModule

open VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Equation `app-m-eq:module`.** For vector fields `Z, Z'` and functions `φ, φ'`, all
differentiable at `x`, `[φ Z, φ' Z'](x) = φ φ' [Z, Z'](x) + φ (Z φ') Z'(x) - φ' (Z' φ) Z(x)`. -/
theorem lieBracket_smul_smul {φ φ' : E → ℝ} {Z Z' : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hφ' : DifferentiableAt ℝ φ' x)
    (hZ : DifferentiableAt ℝ Z x) (hZ' : DifferentiableAt ℝ Z' x) :
    lieBracket ℝ (fun y => φ y • Z y) (fun y => φ' y • Z' y) x =
      (φ x * φ' x) • lieBracket ℝ Z Z' x + (φ x * fderiv ℝ φ' x (Z x)) • Z' x
        - (φ' x * fderiv ℝ φ x (Z' x)) • Z x := by
  rw [lieBracket_smul_right hφ' hZ', lieBracket_smul_left hφ hZ, map_smul, smul_eq_mul]
  module

end ConservationLaws.Appendix.MonoModule
