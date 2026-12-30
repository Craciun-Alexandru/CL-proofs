/-
Challenge: Theorem thm:gap (attainable limits; the chart), given a limit map (a hypothesis).
Solutions: ConservationLaws.Selection.attainable, ConservationLaws.Selection.exists_chart
(ConservationLaws/Selection/Gap.lean).
-/
import ComparatorChallenges.Defs.Selection
import Mathlib.Topology.OpenPartialHomeomorph.Defs

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff

open Set Filter Module Submodule

namespace Selection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m n : ℕ}

section chart

variable [FiniteDimensional ℝ E] {F : Fin m → E → ℝ} {U : Set E} {H : Fin n → E → ℝ} {θs : E}

/-- **The set `{q ∈ ℳ : H(q) = c}` is locally a manifold of dimension `D - m - n`** (Theorem
`thm:gap`; `D - m - n = K - m` for `n = D - K`). There is a chart `φ` of `E` at `θ_*` with values
in `(ℝ^m × ℝ^n) × ker L`, whose first component is `q ↦ (F(q), H(q))`, where `L = D(F,H)(θ_*)`
and `dim ker L = D - m - n`. So for every `c` the set `{q : F(q) = y, H(q) = c}` is, in the domain
of the chart, the slice `{(y, c)} × ker L`. -/
theorem exists_chart (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hθ : θs ∈ U)
    (hg : LinearIndependent ℝ fun j => ∇ (F j) θs) (hH : ∀ i, IsLawFor F U (H i))
    (hk : LinearIndependent ℝ fun i => ∇ (H i) θs) :
    ∃ (L : E →L[ℝ] (Fin m → ℝ) × (Fin n → ℝ))
      (φ : OpenPartialHomeomorph E (((Fin m → ℝ) × (Fin n → ℝ)) × L.ker)),
      finrank ℝ L.ker + m + n = finrank ℝ E ∧ θs ∈ φ.source ∧
        φ θs = ((fun j => F j θs, fun i => H i θs), 0) ∧
        ∀ q, (φ q).1 = (fun j => F j q, fun i => H i q) := sorry

end chart

section attainable

variable [FiniteDimensional ℝ E] {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E}
  {Pi : E → E} {θs : E}

/-- **Theorem `thm:gap`: the attainable limits.** Let `F` be `C¹` near `θ_* ∈ ℳ` with
independent gradients at `θ_*`, let `Π` be a `C¹` limit map on `U`, and let `H_1, …, H_n` be laws
for `F` on `U`. Then there are neighborhoods `V`, `U' ⊆ U` of `θ_*` and `W` of `y` such that for
every `a ∈ W` and every `c`, the limits in `V` of the initializations `θ_0 ∈ U'` with
`F(θ_0) = a` and `H(θ_0) = c` are exactly the points `q ∈ ℳ ∩ V` with `H(q) = c`. (By
`exists_chart` this set is locally a manifold of dimension `D - m - n`, if the gradients of the
`H_i` are independent at `θ_*`.) -/
theorem attainable (hU : IsOpen U) (hF : ∀ j, ContDiffOn ℝ 1 (F j) U) (hθ : θs ∈ U)
    (hy : θs ∈ interp F y) (hg : LinearIndependent ℝ fun j => ∇ (F j) θs)
    (hPi : IsLimitMap F y lam U 1 Pi) {H : Fin n → E → ℝ} (hH : ∀ i, IsLawFor F U (H i)) :
    ∃ (V U' : Set E) (W : Set (Fin m → ℝ)), IsOpen V ∧ θs ∈ V ∧ IsOpen U' ∧ θs ∈ U' ∧ U' ⊆ U ∧
      IsOpen W ∧ y ∈ W ∧ ∀ a ∈ W, ∀ c : Fin n → ℝ,
        {x | ∃ θ₀ ∈ U', (∀ j, F j θ₀ = a j) ∧ (∀ i, H i θ₀ = c i) ∧ Pi θ₀ = x} ∩ V
          = {q | q ∈ interp F y ∧ q ∈ V ∧ ∀ i, H i q = c i} := sorry

end attainable

end Selection

end ConservationLaws
