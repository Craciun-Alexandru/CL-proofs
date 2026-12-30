/-
Small facts about `EuclideanSpace ℝ ι` used for the parameter spaces: coordinates are
differentiable, and the pairing with a gradient is a derivative along a line.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient

section coord

variable {ι : Type*}

/-- A coordinate of `EuclideanSpace ℝ ι` has the projection as its derivative. -/
theorem hasFDerivAt_coord (i : ι) (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ ι => θ i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt

theorem differentiableAt_coord (i : ι) (θ : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ ι => θ i) θ :=
  (hasFDerivAt_coord i θ).differentiableAt

end coord

section line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The line `τ ↦ θ + τ • ζ` has derivative `ζ`. -/
theorem hasDerivAt_line (θ ζ : E) (τ : ℝ) : HasDerivAt (fun τ : ℝ => θ + τ • ζ) ζ τ := by
  simpa using ((hasDerivAt_id τ).smul_const ζ).const_add θ

/-- If `f` is differentiable at `θ`, the pairing of `ζ` with the gradient of `f` at `θ` is the
derivative of `f` along the line `τ ↦ θ + τ • ζ`. -/
theorem inner_gradient_eq_of_hasDerivAt_line {f : E → ℝ} {θ ζ : E} {d : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hd : HasDerivAt (fun τ : ℝ => f (θ + τ • ζ)) d 0) :
    ⟪ζ, ∇ f θ⟫ = d := by
  have h1 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • ζ) := by simpa using hf.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line θ ζ 0)
  have h3 : fderiv ℝ f θ ζ = d := h2.unique hd
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, h3]

/-- The pairing of `ζ` with the gradient of `f` is the derivative of `f` in the direction
`ζ`. -/
theorem inner_gradient_eq_fderiv (f : E → ℝ) (θ ζ : E) : ⟪ζ, ∇ f θ⟫ = fderiv ℝ f θ ζ := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

/-- If `f` is differentiable at `θ`, its derivative along the line `τ ↦ θ + τ • ζ` at `τ = 0`
is `⟨ζ, ∇f(θ)⟩`. -/
theorem hasDerivAt_line_of_differentiableAt {f : E → ℝ} {θ ζ : E}
    (hf : DifferentiableAt ℝ f θ) :
    HasDerivAt (fun τ : ℝ => f (θ + τ • ζ)) ⟪ζ, ∇ f θ⟫ 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • ζ) := by simpa using hf.hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line θ ζ 0)
  rw [inner_gradient_eq_fderiv]
  exact h2

end line

end ConservationLaws
