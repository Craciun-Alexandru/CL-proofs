/-
The examples of laws beyond the neuron laws for monomials without biases.
Paper: sections/results.tex, before and after Theorem `thm:monomial`: "For one hidden layer of
width `m` with `σ(z) = z^r` and scalar input and output, the network computes `P(θ) x^r` with
`P = ∑_k a_k w_k^r`. Every training gradient is a multiple of `∇P` ... The `2m - 1` functions
that label these curves are laws, which is `m - 1` more than the neuron laws", and "`(2, 1, m, 1)`
and `(2, m, 1, 1)` have the same number of hidden neurons, yet the first architecture has `m - 1`
additional laws and the second has none."

* `output_eq_monomial`, `field_eq_monomial`: `f_θ(x) = P(θ) x^r` and
  `∇_θ f_θ(x) = x^r ∇P(θ)` for the network `(1, m, 1)` without biases.
* `count_one_m_one`, `count_two_one_m_one`, `count_two_m_one_one`: Theorem `thm:monomial` (the
  count `S + ∑_{ℓ > ℓ₁} d_ℓ (d_{ℓ-1} - 1)`) for `(1, m, 1)` (`2m - 1` laws), `(2, 1, m, 1)`
  (`S + (m - 1)` laws, `S = m + 1`) and `(2, m, 1, 1)` (`S` laws), for `σ(z) = c z^r`, `c ≠ 0`,
  `r ≥ 2`.
-/
import ConservationLaws.MainText.NoBiasCount
import ConservationLaws.Wide.Network

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace MonomialCount

open Set Filter Module Graph ConservationLaws.Wide ConservationLaws.MainText
open scoped RealInnerProductSpace Gradient Topology Classical

/-! ### One hidden layer, scalar input and output -/

variable {m : ℕ}

/-- `P(θ) = ∑_k a_k w_k^r`. -/
noncomputable def coefP (r : ℕ) (θ : (layered ![1, m, 1] False).Param) : ℝ :=
  ∑ k : Fin m, weight θ (vHid k) vOut * weight θ vIn (vHid k) ^ r

theorem pre_hidden (σ : ℝ → ℝ) (θ : (layered ![1, m, 1] False).Param)
    (x : (layered ![1, m, 1] False).Input → ℝ) (k : Fin m) :
    (layered ![1, m, 1] False).pre σ θ x (vHid k) = weight θ vIn (vHid k) * x xIn := by
  show (layered (dims m) False).pre σ θ x ⟨1, k⟩ = _
  rw [layered.pre_eq_layer σ θ x (ℓ' := 0) (ℓ := 1) rfl k]
  rw [bias_of_not_biased θ (fun h => h.1), add_zero]
  rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin (dims m 0))
    (fun j _ hj => absurd (Fin.ext (by have := j.isLt; simp at this; omega)) hj)
    (fun h => absurd (Finset.mem_univ _) h)]
  exact congrArg (weight θ vIn (vHid k) * ·) (Graph.act_of_isInput σ θ x isInput_vIn)

/-- **The output is `P(θ) x^r`.** -/
theorem output_eq_monomial (hm : 0 < m) (r : ℕ) (θ : (layered ![1, m, 1] False).Param)
    (x : (layered ![1, m, 1] False).Input → ℝ) (o : (layered ![1, m, 1] False).Output) :
    ((layered ![1, m, 1] False).family (fun z => z ^ r) ∅).f θ x o = coefP r θ * x xIn ^ r := by
  show (layered ![1, m, 1] False).pre (fun z => z ^ r) θ x o = _
  rw [output_eq hm o]
  show (layered (dims m) False).pre (fun z => z ^ r) θ x ⟨2, ⟨0, by simp⟩⟩ = _
  rw [layered.pre_eq_layer (fun z => z ^ r) θ x (ℓ' := 1) (ℓ := 2) rfl,
    bias_of_not_biased θ (fun h => h.1), add_zero, coefP, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered ![1, m, 1] False).IsInput (vHid k) := fun h => h vIn (adj_vIn_vHid k)
  have e : (layered ![1, m, 1] False).act (fun z => z ^ r) θ x ⟨1, k⟩
      = (weight θ vIn (vHid k) * x xIn) ^ r := by
    have h := Graph.act_of_not_isInput (fun z : ℝ => z ^ r) θ x hnin
    exact h.trans (congrArg (· ^ r) (pre_hidden (m := m) _ θ x k))
  rw [e, mul_pow]
  show weight θ (vHid k) vOut * _ = _
  ring

theorem differentiableAt_coefP (r : ℕ) (θ : (layered ![1, m, 1] False).Param) :
    DifferentiableAt ℝ (coefP r) θ := by
  unfold coefP
  exact DifferentiableAt.fun_sum fun k _ =>
    (differentiableAt_weight _ _ θ).mul ((differentiableAt_weight _ _ θ).pow r)

/-- **Every training gradient is a multiple of `∇P`**: `∇_θ f_θ(x) = x^r ∇P(θ)`. -/
theorem field_eq_monomial (hm : 0 < m) (r : ℕ) (θ : (layered ![1, m, 1] False).Param)
    (x : (layered ![1, m, 1] False).Input → ℝ) (o : (layered ![1, m, 1] False).Output) :
    ((layered ![1, m, 1] False).family (fun z => z ^ r) ∅).field θ x o
      = x xIn ^ r • ∇ (coefP r) θ := by
  unfold Family.field
  have e : (fun θ' => ((layered ![1, m, 1] False).family (fun z => z ^ r) ∅).f θ' x o)
      = fun θ' => x xIn ^ r * coefP r θ' :=
    funext fun θ' => by rw [output_eq_monomial hm]; ring
  rw [e, gradient, fderiv_const_mul (differentiableAt_coefP r θ), map_smul]
  rfl

/-! ### The counts of Theorem `thm:monomial` -/

/-- Theorem `thm:monomial`, last sentence, with the number `N` of laws given explicitly. -/
theorem monomial_count_eq {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) {h : ℕ} (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (ℓ₁ : Fin (h + 1)) (hℓ₁ : d ℓ₁ = 1) (hfirst : ∀ ℓ : Fin (h + 1), ℓ < ℓ₁ → d ℓ ≠ 1)
    (N : ℕ) (hN : Fintype.card (layered d False).Hidden
      + ∑ ℓ : Fin h, (if ℓ₁.val ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) = N) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        (∃ U : Set (layered d False).Param, IsOpen U ∧ θ₀ ∈ U ∧
          ∃ Λ : Fin N → (layered d False).Param → ℝ,
          (∀ j, ((layered d False).family (fun z => c * z ^ r) ∅).IsLaw U (Λ j)) ∧
          (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
          CompleteNear ((layered d False).family (fun z => c * z ^ r) ∅) Λ θ₀) ∧
        ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set (layered d False).Param) (κ : Type) [Fintype κ]
          (H : κ → (layered d False).Param → ℝ),
          (∀ j, ((layered d False).family (fun z => c * z ^ r) ∅).IsLaw U' (H j)) → θ ∈ U' →
            LinearIndependent ℝ (fun j => ∇ (H j) θ) → Fintype.card κ ≤ N := by
  subst hN
  exact FC.monomial_count hc hr hh d hpos hlast ℓ₁ hℓ₁ hfirst

/-- The statement of the count: `N` independent laws near a generic parameter, complete, and no
more independent laws. -/
def HasExactlyLaws {h : ℕ} (d : Fin (h + 1) → ℕ) (σ : ℝ → ℝ) (N : ℕ) : Prop :=
  ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
    ∀ θ₀, g θ₀ ≠ 0 →
      (∃ U : Set (layered d False).Param, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ Λ : Fin N → (layered d False).Param → ℝ,
        (∀ j, ((layered d False).family σ ∅).IsLaw U (Λ j)) ∧
        (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
        CompleteNear ((layered d False).family σ ∅) Λ θ₀) ∧
      ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set (layered d False).Param) (κ : Type) [Fintype κ]
        (H : κ → (layered d False).Param → ℝ),
        (∀ j, ((layered d False).family σ ∅).IsLaw U' (H j)) → θ ∈ U' →
          LinearIndependent ℝ (fun j => ∇ (H j) θ) → Fintype.card κ ≤ N

/-- **`(1, m, 1)`: `2m - 1` laws**, `m - 1` more than the `m` neuron laws. -/
theorem count_one_m_one {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    HasExactlyLaws ![1, m, 1] (fun z => c * z ^ r) (2 * m - 1) := by
  have hpos : ∀ ℓ, 0 < (![1, m, 1] : Fin 3 → ℕ) ℓ := fun ℓ => by fin_cases ℓ <;> simp [hm]
  refine monomial_count_eq hc hr le_rfl _ hpos rfl 0 rfl (fun ℓ hℓ => absurd hℓ (Fin.not_lt_zero ℓ))
    _ ?_
  rw [layered.card_hidden hpos]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]
  omega

/-- **`(2, 1, m, 1)`: `S + (m - 1)` laws**, with `S = m + 1` hidden neurons. -/
theorem count_two_one_m_one {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    HasExactlyLaws ![2, 1, m, 1] (fun z => c * z ^ r) ((m + 1) + (m - 1)) := by
  have hpos : ∀ ℓ, 0 < (![2, 1, m, 1] : Fin 4 → ℕ) ℓ := fun ℓ => by fin_cases ℓ <;> simp [hm]
  refine monomial_count_eq hc hr (by norm_num) _ hpos rfl 1 rfl (fun ℓ hℓ => ?_) _ ?_
  · have : ℓ = 0 := by fin_cases ℓ <;> simp_all
    subst this; simp
  · rw [layered.card_hidden hpos]
    simp [Fin.sum_univ_four, Fin.sum_univ_three]
    omega

/-- **`(2, m, 1, 1)`: exactly the `S = m + 1` neuron laws.** -/
theorem count_two_m_one_one {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) (hm : 0 < m) :
    HasExactlyLaws ![2, m, 1, 1] (fun z => c * z ^ r) (m + 1) := by
  have hpos : ∀ ℓ, 0 < (![2, m, 1, 1] : Fin 4 → ℕ) ℓ := fun ℓ => by fin_cases ℓ <;> simp [hm]
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · refine monomial_count_eq hc hr (by norm_num) _ hpos rfl 2 rfl (fun ℓ hℓ => ?_) _ ?_
    · fin_cases ℓ <;> simp_all; omega
    · rw [layered.card_hidden hpos]
      simp [Fin.sum_univ_four, Fin.sum_univ_three]
  · obtain rfl : m = 1 := by omega
    refine monomial_count_eq hc hr (by norm_num) _ hpos rfl 1 rfl (fun ℓ hℓ => ?_) _ ?_
    · have : ℓ = 0 := by fin_cases ℓ <;> simp_all
      subst this; simp
    · rw [layered.card_hidden hpos]
      simp [Fin.sum_univ_four, Fin.sum_univ_three]

end MonomialCount

end Appendix

end ConservationLaws
