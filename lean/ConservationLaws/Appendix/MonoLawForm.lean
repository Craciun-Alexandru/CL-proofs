/-
The law form of Theorem `app-thm:monomial` (A) and of Theorem `app-m-thm:ext` (ii) (which is the
case of `app-bias-thm` for `σ(z) = c (z - z_0)^r`): near every parameter off the zero set of one
real-analytic function `g ≢ 0`, every `C¹` conservation law is a `C¹` function of the `S` laws
`Λ_{ℓ,k}`. The condition "no coordinate of `θ` vanishes" is absorbed into `g`.
-/
import ConservationLaws.Unified.MainM
import ConservationLaws.Poly.BiasMonomial
import ConservationLaws.MainText.Classification

namespace ConservationLaws.Appendix.MonoLawForm

open Set Filter Module
open scoped RealInnerProductSpace Gradient Topology Classical

variable {h : ℕ}

/-- **Theorem `app-thm:monomial` (A), second sentence**, for `h ≥ 1`. Let `σ(z) = z^r` with an
integer `r ≥ 2`, without biases, and let `d = (d_0, …, d_{h-1}, 1)` have `d_0, …, d_{h-1} ≥ 2`.
There is a real-analytic `g ≢ 0` such that near every parameter `θ₀` with `g(θ₀) ≠ 0` every `C¹`
conservation law is a `C¹` function of the balances `Λ_{ℓ,k}`. -/
theorem partA_laws {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hlast : d (Fin.last h) = 1) (hd : ∀ ℓ : Fin (h + 1), ℓ.val < h → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        ∀ (U : Set (layered d False).Param) (H : (layered d False).Param → ℝ), θ₀ ∈ U →
          ((layered d False).family (fun z => z ^ r) ∅).IsLaw U H →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d False).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d False).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1 θ := by
  have hpos : ∀ ℓ, 0 < d ℓ := by
    intro ℓ
    by_cases hℓ : ℓ.val < h
    · have := hd ℓ hℓ; omega
    · have : ℓ = Fin.last h := Fin.ext (by have := ℓ.isLt; simp; omega)
      rw [this, hlast]; exact one_pos
  obtain ⟨g, hg, hg0, hgL⟩ := layered.monomial_partA_balances_unified hr hh d hpos hlast
    (fun ℓ hℓ => hd ℓ (by omega))
  obtain ⟨g', hg', hg'0, hg'g⟩ := MainText.FC.exists_analytic_ne_zero_and_coord hg hg0
  refine ⟨g', hg', hg'0, fun θ₀ hθ₀ U H hθU hL => ?_⟩
  obtain ⟨h1, h2⟩ := hg'g θ₀ hθ₀
  exact hgL θ₀ h1 h2 U hL.isOpen hθU H hL.contDiffOn (MainText.FC.orth_of_isLaw hL)

/-- **Theorem `app-m-thm:ext` (ii), last sentence; Theorem `app-bias-thm`, the case
`σ(z) = a (z - z_0)^r`.** Let `σ(z) = c (z - z_0)^r` with `c ≠ 0` and an integer `r ≥ 2`, and let
`d = (d_0, …, d_h)`, `h ≥ 1`, be any architecture with biases. There is a real-analytic `g ≢ 0`
such that near every parameter `θ₀` with `g(θ₀) ≠ 0` every `C¹` conservation law is a `C¹`
function of the `S` laws `Λ_{ℓ,k}` (with `(p, q) = (1, -z_0)`). -/
theorem bias_laws {cc : ℝ} (hcc : cc ≠ 0) (z₀ : ℝ) {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        ∀ (U : Set (layered d True).Param) (H : (layered d True).Param → ℝ), θ₀ ∈ U →
          ((layered d True).family (fun z => cc * (z - z₀) ^ r) ∅).IsLaw U H →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d True).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d True).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d True).Hidden => Graph.Lambda 1 (-z₀) r v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d True).Hidden => Graph.Lambda 1 (-z₀) r v.1 θ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * (z - z₀) ^ r) univ := fun z _ =>
    analyticAt_const.mul (((analyticAt_id (𝕜 := ℝ) (z := z)).sub analyticAt_const).pow r)
  obtain ⟨g, hg, hg0, hgK⟩ := layered.monomial_bias_unified hcc z₀ hr hh d hd
  obtain ⟨g', hg', hg'0, hg'g⟩ := MainText.FC.exists_analytic_ne_zero_and_coord hg hg0
  refine ⟨g', hg', hg'0, fun θ₀ hθ₀ U H hθU hL => ?_⟩
  obtain ⟨h1, h2⟩ := hg'g θ₀ hθ₀
  have hH := propertyH_pow cc z₀ (n := r) (by omega)
  refine Graph.exists_eq_comp_balances hσ hH (Or.inl (layered.biased_of_isHidden d))
    (fun v hv => ?_) (hgK θ₀ h1) hL.isOpen hθU hL.contDiffOn (MainText.FC.orth_of_isLaw hL)
  obtain ⟨a, ha⟩ := hv.1
  exact Or.inl ⟨a, ha, by
    rw [one_mul]
    exact Graph.weight_ne_zero_of_forall_ne_zero h2 ha⟩

end ConservationLaws.Appendix.MonoLawForm
