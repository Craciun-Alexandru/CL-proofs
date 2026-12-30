/-
Theorem `thm:monomial` (Networks without biases) of the main text, second sentence: for
`σ(z) = c z^r`, `c ≠ 0`, `r ≥ 2`, the neuron laws are complete near a generic parameter if
`d_0, …, d_{h-2} ≥ 2`.

For `z^r` the rank statement `K + S = D` at a generic parameter is
`layered.monomial_several_outputs_unified`; a network with activation `c z^r` is a nonzero constant
multiple of the network with activation `z^r` (`layered.lieRank_const_mul_pow`), so it has the same
Lie rank. The function form then follows from `Graph.exists_eq_comp_balances`.
-/
import ConservationLaws.Unified.MainM
import ConservationLaws.BalanceCount
import ConservationLaws.MainText.ConstMul
import ConservationLaws.MainText.Activations
import ConservationLaws.MainText.Classification
import ConservationLaws.MainText.Basic

namespace ConservationLaws.MainText.FC

open Set Filter
open scoped Topology Gradient Classical

/-- **Theorem `thm:monomial`, second sentence.** Let `σ(z) = c z^r` with `c ≠ 0` and an integer
`r ≥ 2`, and consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths,
without biases, with `d_0, …, d_{h-2} ≥ 2`. The neuron laws `Λ_v = ½ ‖w‖² - r/2 ‖a‖²` are
conservation laws, and there is a real-analytic `g ≢ 0` such that at every `θ₀` with `g(θ₀) ≠ 0`
they are independent and complete near `θ₀`. -/
theorem monomial_complete {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) {h : ℕ} (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    (∀ v : (layered d False).Hidden,
      ((layered d False).family (fun z => c * z ^ r) ∅).IsLaw univ (Graph.Lambda 1 0 r v.1)) ∧
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        LinearIndependent ℝ
          (fun v : (layered d False).Hidden => ∇ (Graph.Lambda 1 0 r v.1) θ₀) ∧
        CompleteNear ((layered d False).family (fun z => c * z ^ r) ∅)
          (fun v : (layered d False).Hidden => Graph.Lambda 1 0 r v.1) θ₀ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => c * z ^ r) univ :=
    fun z _ => analyticAt_const.mul (analyticAt_id.pow r)
  have hH := propertyH₀_const_mul_pow (c := c) r (by omega)
  refine ⟨fun v => Graph.isLaw_Lambda_of_propertyH₀ hH
    (fun z _ => (hσ z (mem_univ z)).differentiableAt) v.2, ?_⟩
  obtain ⟨g, hg, hg0, hK⟩ := layered.monomial_several_outputs_unified hr (by omega) d hpos
    (fun ℓ hℓ => hd ℓ (by omega))
  obtain ⟨g', hg', hg'0, hg'g⟩ := exists_analytic_ne_zero_and_coord hg hg0
  refine ⟨g', hg', hg'0, fun θ₀ hθ₀ => ?_⟩
  obtain ⟨h1, h2⟩ := hg'g θ₀ hθ₀
  have hnd : ∀ v, (layered d False).IsHidden v →
      (∃ a, (layered d False).adj a v ∧ 1 * Graph.weight θ₀ a v ≠ 0) ∨
        ((layered d False).biased v ∧ 1 * Graph.bias θ₀ v + 0 ≠ 0) := fun v hv => by
    obtain ⟨a, ha⟩ := hv.1
    exact Or.inl ⟨a, ha, by rw [one_mul]; exact Graph.weight_ne_zero_of_forall_ne_zero h2 ha⟩
  refine ⟨Graph.linearIndependent_gradient_Lambda 1 0 r θ₀ hnd, fun U H hL hU => ?_⟩
  refine Graph.exists_eq_comp_balances hσ hH (Or.inr rfl) hnd ?_ hL.isOpen hU hL.contDiffOn
    (orth_of_isLaw hL)
  rw [layered.lieRank_const_mul_pow hpos (by omega) hc r θ₀]
  exact hK θ₀ h1

end ConservationLaws.MainText.FC
