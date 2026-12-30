/-
Proposition `prop:onepower` (Appendix, proof details of Step 3): for `σ(z) = z^r`, `r ≥ 2` an
integer, and the network `(d_0, m, 1)` with `d_0 ≥ 2`, without biases, the `m` balances are
complete near a generic parameter.

The route of the paper: `K + m = D` at a generic parameter (`OnePowerProp.monomial_partA`), and
where `K + m = D` and the balances are nondegenerate every law is locally a `C¹` function of the
balances (`Graph.exists_eq_comp_balances`).
-/
import ConservationLaws.OnePower.Main
import ConservationLaws.BalanceCount
import ConservationLaws.MainText.Generic
import ConservationLaws.MainText.Basic

namespace ConservationLaws.Appendix.OnePowerNet

open Set
open scoped Classical Gradient

/-- **Proposition `prop:onepower`.** Let `σ(z) = z^r` with an integer `r ≥ 2`, and consider the
network with one hidden layer of width `m ≥ 1`, input dimension `d_0 ≥ 2`, and scalar output,
without biases. The `m` balances `Λ_v = ½‖w_v‖² - r/2 a_v²` (`(p, q, r) = (1, 0, r)`) are
conservation laws on the whole parameter space, and there is a real-analytic `g ≢ 0` such that at
every `θ₀` with `g(θ₀) ≠ 0` they are independent and complete near `θ₀`. -/
theorem onePower_complete {r : ℕ} (hr : 2 ≤ r) {d₀ m : ℕ} (hd₀ : 2 ≤ d₀) (hm : 0 < m) :
    (∀ v : (layered ![d₀, m, 1] False).Hidden,
      ((layered ![d₀, m, 1] False).family (fun z => z ^ r) ∅).IsLaw univ
        (Graph.Lambda 1 0 r v.1)) ∧
    ∃ g : (layered ![d₀, m, 1] False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        LinearIndependent ℝ
          (fun v : (layered ![d₀, m, 1] False).Hidden => ∇ (Graph.Lambda 1 0 r v.1) θ₀) ∧
        MainText.CompleteNear ((layered ![d₀, m, 1] False).family (fun z => z ^ r) ∅)
          (fun v : (layered ![d₀, m, 1] False).Hidden => Graph.Lambda 1 0 r v.1) θ₀ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  have hH := propertyH₀_monomial (n := r) (by omega)
  have hpos : ∀ ℓ, 0 < (![d₀, m, 1] : Fin 3 → ℕ) ℓ := by
    intro ℓ; fin_cases ℓ <;> simp <;> omega
  obtain ⟨g, hg, hg0, hgK⟩ := OnePowerProp.monomial_partA hr ![d₀, m, 1] hpos rfl
    (fun ℓ hℓ => by
      have : ℓ = 0 := Fin.ext (by omega)
      subst this; simpa using hd₀)
  obtain ⟨g', hg', hg'0, hg'g⟩ := MainText.FC.exists_analytic_ne_zero_and_coord hg hg0
  have hnd : ∀ θ₀, g' θ₀ ≠ 0 → ∀ v, (layered ![d₀, m, 1] False).IsHidden v →
      (∃ a, (layered ![d₀, m, 1] False).adj a v ∧ 1 * Graph.weight θ₀ a v ≠ 0) ∨
        ((layered ![d₀, m, 1] False).biased v ∧ 1 * Graph.bias θ₀ v + 0 ≠ 0) := by
    intro θ₀ hθ₀ v hv
    obtain ⟨a, ha⟩ := hv.1
    exact Or.inl ⟨a, ha, by
      rw [one_mul]; exact Graph.weight_ne_zero_of_forall_ne_zero (hg'g θ₀ hθ₀).2 ha⟩
  refine ⟨fun v => Graph.isLaw_Lambda hH (fun z _ => (hσ z (mem_univ z)).differentiableAt) v.2
    (Or.inr rfl), g', hg', hg'0, fun θ₀ hθ₀ =>
      ⟨Graph.linearIndependent_gradient_Lambda 1 0 r θ₀ (hnd θ₀ hθ₀), fun Ω H hL hΩ => ?_⟩⟩
  exact Graph.exists_eq_comp_balances hσ hH (Or.inr rfl) (hnd θ₀ hθ₀)
    (hgK θ₀ (hg'g θ₀ hθ₀).1) hL.isOpen hΩ hL.contDiffOn
    (fun θ hθ x o => hL.orth θ hθ x (fun _ _ => notMem_empty _) o)

end ConservationLaws.Appendix.OnePowerNet
