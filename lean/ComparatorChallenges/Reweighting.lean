/-
Challenge: Theorem thm:weights (reweighting), given limit maps (a hypothesis, IsLimitMap).
Solution: ConservationLaws.Selection.weights_iff (ConservationLaws/Selection/Weights.lean).
-/
import ComparatorChallenges.Defs.Selection

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff

open Set Filter

namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- **Theorem `thm:weights` (Reweighting).** Let `Lam` be `m` linearly independent weight
vectors, with limit maps `Π_k` on the open set `U`, on which the gradients of the `F_j` do not
vanish, and let `g` be of class `C¹`. Then the maps `θ₀ ↦ g(Π_k(θ₀))` agree on `U` if and only
if `g` is on `U ∩ ℳ` the restriction of a conservation law for `F` on `U`. -/
theorem weights_iff {F : Fin m → E → ℝ} {y : Fin m → ℝ} {U : Set E} (hU : IsOpen U)
    (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hgrad : ∀ θ ∈ U, ∀ j, ∇ (F j) θ ≠ 0)
    (Lam : Fin m → Fin m → ℝ) (hLam : LinearIndependent ℝ Lam)
    (Pi : Fin m → E → E) (hPi : ∀ k, IsLimitMap F y (Lam k) U 1 (Pi k))
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    (∀ k l, ∀ θ ∈ U, g (Pi k θ) = g (Pi l θ))
      ↔ ∃ H : E → ℝ, IsLawFor F U H ∧ ∀ θ ∈ U ∩ interp F y, H θ = g θ := sorry

end Selection

end ConservationLaws
