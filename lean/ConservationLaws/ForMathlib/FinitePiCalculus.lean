/-
Two small facts of calculus on finite products of copies of `ℝ`: a fixed linear map
`(S → ℝ) →ₗ[ℝ] (S' → ℝ)` (`S`, `S'` finite) commutes with derivatives, coordinate by coordinate;
and the gradient of a separable quadratic function `∑ᵢ (wᵢ/2 θᵢ² + βᵢ θᵢ)` on `EuclideanSpace ℝ ι`
is `(wᵢ θᵢ + βᵢ)ᵢ`.

The statements are independent of the project.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped Gradient

namespace LinearMap

variable {S S' : Type*} [Fintype S]

/-- A fixed linear map between finite products of `ℝ`, applied to a family of vectors which is
differentiable coordinate by coordinate: the derivative of each coordinate of the image. -/
theorem hasDerivAt_comp_apply [Fintype S'] (A : (S → ℝ) →ₗ[ℝ] (S' → ℝ)) {g : ℝ → S → ℝ} {g' : S → ℝ}
    {t₀ : ℝ} (hg : ∀ s, HasDerivAt (fun t => g t s) (g' s) t₀) (j : S') :
    HasDerivAt (fun t => A (g t) j) (A g' j) t₀ := by
  have h1 : HasDerivAt g g' t₀ := hasDerivAt_pi.2 hg
  have h2 := (LinearMap.toContinuousLinearMap A).hasFDerivAt.comp_hasDerivAt t₀ h1
  exact hasDerivAt_pi.1 h2 j

theorem differentiableAt_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (S → ℝ) →ₗ[ℝ] (S' → ℝ)) {g : E → S → ℝ} {θ : E}
    (hg : ∀ s, DifferentiableAt ℝ (fun θ => g θ s) θ) (j : S') :
    DifferentiableAt ℝ (fun θ => A (g θ) j) θ := by
  have h1 : DifferentiableAt ℝ g θ := differentiableAt_pi.2 hg
  have h2 := (LinearMap.toContinuousLinearMap A).differentiableAt.comp θ h1
  exact differentiableAt_pi.1 h2 j

end LinearMap

namespace EuclideanSpace

/-- The gradient of the separable quadratic function `θ ↦ ∑ᵢ (wᵢ/2 θᵢ² + βᵢ θᵢ)` is
`(wᵢ θᵢ + βᵢ)ᵢ`. -/
theorem hasGradientAt_separableQuadratic {ι : Type*} [Fintype ι] (w β : ι → ℝ)
    (θ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun θ : EuclideanSpace ℝ ι => ∑ i, (w i / 2 * θ i ^ 2 + β i * θ i))
      (WithLp.toLp 2 fun i => w i * θ i + β i) θ := by
  have hc : ∀ i, HasFDerivAt (fun θ : EuclideanSpace ℝ ι => θ i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt
  have h : HasFDerivAt (fun θ : EuclideanSpace ℝ ι => ∑ i, (w i / 2 * θ i ^ 2 + β i * θ i)) _ θ :=
    HasFDerivAt.fun_sum fun i _ =>
      (((hc i).pow 2).const_mul (w i / 2)).add ((hc i).const_mul (β i))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  ext ξ
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

end EuclideanSpace
