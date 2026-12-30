/-
Challenge: Proposition prop:bracket, given limit maps of class C² (a hypothesis).
Solution: ConservationLaws.Selection.bracket (ConservationLaws/Selection/Bracket.lean).
-/
import ComparatorChallenges.Defs.Selection
import Mathlib.Analysis.Asymptotics.Defs

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff

open Set Filter Asymptotics

namespace Selection

section setting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
  {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E} {θs : E} {Pi : E → E}

variable [FiniteDimensional ℝ E]

/-- **Proposition `prop:bracket`.** Let `F_1, …, F_m` be of class `C³` on the open set `U`,
`θ_* ∈ U ∩ ℳ`, and let the gradients `X_i = ∇F_i` be orthonormal at `θ_*`. Let `Π_λ` and `Π_1`
be limit maps of class `C²` on `U` for the weights `λ` (positive) and `1`, and
`v = ∑_i a_i X_i(θ_*)`. Then, as `t → 0`,
`Π_λ(θ_* + t v) - Π_1(θ_* + t v) = t²/2 ∑_{i<j} a_i a_j (λ_i - λ_j)/(λ_i + λ_j) P[X_i, X_j](θ_*)
+ o(t²)`. -/
theorem bracket (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y)
    (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0)
    (hlam : ∀ k, 0 < lam k) (hPi : IsLimitMap F y lam U 2 Pi) {Pi₁ : E → E}
    (hPi₁ : IsLimitMap F y (fun _ => 1) U 2 Pi₁) (a : Fin m → ℝ) :
    (fun t : ℝ => Pi (θs + t • ∑ i, a i • X F i θs) - Pi₁ (θs + t • ∑ i, a i • X F i θs)
        - (t ^ 2 / 2) • ∑ i, ∑ j, if i < j then
            (a i * a j * ((lam i - lam j) / (lam i + lam j)))
              • projT F θs (VectorField.lieBracket ℝ (X F i) (X F j) θs) else 0)
      =o[𝓝 0] fun t : ℝ => t ^ 2 := sorry

end setting

end Selection

end ConservationLaws
