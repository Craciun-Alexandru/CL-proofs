/-
Theorem `app-m-thm:ext` (ii) (monomials `c (z - z_0)^r`, `r ≥ 2`, with biases) from the lower
bound `K ≥ D - S` for the scalar architectures obtained by the route of Section `app-bias-sec`
(`LimitBias.exists_le_lieRank_of_widths_unified`, Theorem `app-bias-thm`, the case `c = 0`),
the reduction to one input and one output, and the shift of the biases.
-/
import ConservationLaws.Poly.BiasPure
import ConservationLaws.BiasCount

namespace ConservationLaws

open scoped Classical ContDiff
open Module Set

namespace layered

variable {h : ℕ}

/-- The lower bound of Theorem `app-m-thm:ext` (ii) for `z_0 = 0`, by the route of Section
`app-bias-sec`. -/
theorem exists_le_lieRank_bias₀_unified {cc : ℝ} (hcc : cc ≠ 0) (s : ℕ) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  obtain ⟨θ', hθ'⟩ := LimitBias.exists_le_lieRank_of_widths_unified hcc s hh (sc d) (sc_zero d)
    (sc_last d) (sc_pos hd)
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * z ^ (s + 2)) univ :=
    fun z _ => analyticAt_const.mul ((analyticAt_id (𝕜 := ℝ) (z := z)).pow (s + 2))
  have hH : PropertyH (fun z : ℝ => cc * z ^ (s + 2)) 1 0 ((s + 2 : ℕ) : ℝ) := by
    have := propertyH_pow cc 0 (n := s + 2) (by omega)
    simpa using this
  exact exists_le_lieRank_of_scalar d hd (by omega) hσ hH one_ne_zero θ' hθ'

/-- **The lower bound of Theorem `app-m-thm:ext` (ii)**, by the route of Section
`app-bias-sec`: for `σ(z) = c (z - z_0)^r`, `c ≠ 0`, `r ≥ 2`, and any architecture with biases
there is a parameter with `K(θ) ≥ D - S`. -/
theorem exists_le_lieRank_bias_unified {cc : ℝ} (hcc : cc ≠ 0) (z₀ : ℝ) {r : ℕ} (hr : 2 ≤ r)
    (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d True).Param,
      finrank ℝ (layered d True).Param
        ≤ ((layered d True).family (fun z => cc * (z - z₀) ^ r) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_le_lieRank_bias₀_unified hcc s hh d hd
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * z ^ (s + 2)) univ :=
    fun z _ => analyticAt_const.mul ((analyticAt_id (𝕜 := ℝ) (z := z)).pow (s + 2))
  refine ⟨θ - (layered d True).shiftVec z₀, ?_⟩
  have := Graph.lieRank_shift (G := layered d True) hσ z₀ (biased_of_isHidden d)
    (θ - (layered d True).shiftVec z₀)
  rw [sub_add_cancel] at this
  rw [this]
  exact hθ

/-- **Theorem `app-m-thm:ext` (ii)**, by the route of Section `app-bias-sec` (same statement as
`layered.monomial_bias`). Let `σ(z) = c (z - z_0)^r` with `c ≠ 0` and an integer `r ≥ 2`, and let
`d = (d_0, …, d_h)` be any architecture with biases. Then there is a real-analytic function `g`
on the parameter space, not identically zero, such that `K(θ) + S = D` for every `θ` with
`g(θ) ≠ 0`. -/
theorem monomial_bias_unified {cc : ℝ} (hcc : cc ≠ 0) (z₀ : ℝ) {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family (fun z => cc * (z - z₀) ^ r) ∅).lieRank θ
          + Fintype.card (layered d True).Hidden = finrank ℝ (layered d True).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * (z - z₀) ^ r) univ := fun z _ =>
    analyticAt_const.mul (((analyticAt_id (𝕜 := ℝ) (z := z)).sub analyticAt_const).pow r)
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_bias_unified hcc z₀ hr hh d hd
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d True).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d True) hσ
    (propertyH_pow cc z₀ (n := r) (by omega)) (Or.inl (biased_of_isHidden d)) θ
  have := hgK θ hθ
  omega

end layered

end ConservationLaws
