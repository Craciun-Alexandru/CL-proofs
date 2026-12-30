/-
**Theorem `app-thm:exp` (b), kernel part, at the explicit parameter** (sections/appendix/
g-other.tex): for `σ(z) = c e^{γ z}` *without biases*, `N(θexp) = 0`.

The proof is the descending induction `app-eq:exp-b` of the paper, with the Step
`app-eq:exp-step` along the lines `x_0 + t e` (`ExpNet.step_line`, proved by growth instead of the
theorem of Ax). We prove, for `n = h, h - 1, …, 1`: the weights into the layers `> n` of the
variation vanish and `\dot u^n ≡ 0` on every line (`ExpNet.noBias_ind`). The paper's numbers
`s_{ℓ,k}` (with `\dot u^ℓ_k ≡ s_{ℓ,k}`) appear in the step and are shown to vanish at once.

* `ExpNet.kernel_eq_bot_noBias`: `N(θexp) = 0` without biases.
-/
import ConservationLaws.ExpKernel.Main

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace ExpNet

open scoped Classical
open Finset Module

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

theorem bias_noBias (θ : (layered d False).Param) (v : LayeredVertex d) : Graph.bias θ v = 0 :=
  Graph.bias_of_not_biased _ fun hb => hb.1

/-- The weights of `θexp` into the layers `≥ 2` are nonzero. -/
theorem weight_θexp_ne {wb : Prop} {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {a v : LayeredVertex d}
    (hadj : a.1.val + 1 = v.1.val) (h2 : 2 ≤ v.1.val) :
    Graph.weight (θexp (wb := wb) c γ) a v ≠ 0 := by
  rw [weight_θexp_of c γ hadj]
  simp only [wexp]
  have h1 : v.1.val ≠ 1 := by omega
  by_cases hh : v.1.val = h
  · simp [hh]
  · simp only [hh, h1, ↓reduceIte]
    exact div_ne_zero (by positivity) (mul_ne_zero hγ hc)

/-- The variation of the first layer: `\dot u^1_k = ∑_j \dot W_1[k, j] x_j + \dot b_{1,k}`. -/
theorem dpre_one {wb : Prop} (hd : ∀ ℓ, 0 < d ℓ) (c γ : ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (ξ : (layered d wb).Param) {ℓ : Fin (h + 1)}
    (hℓ : ℓ.val = 1) (k : Fin (d ℓ)) :
    (layered d wb).dpre (σe c γ) θ x ξ ⟨ℓ, k⟩
      = ∑ j : Fin (d L0), Graph.weight ξ ⟨L0, j⟩ ⟨ℓ, k⟩
          * x ⟨⟨L0, j⟩, (layered.isInput_iff hd _).mpr rfl⟩ + Graph.bias ξ ⟨ℓ, k⟩ := by
  have hℓ' : (L0 : Fin (h + 1)).val + 1 = ℓ.val := by simp [L0, hℓ]
  rw [dpre_layer hd c γ θ x ξ hℓ' k]
  simp only [show (L0 : Fin (h + 1)).val = 0 from rfl, ↓reduceIte, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [layered.act_layer_zero hd _ _ _ _ rfl]

/-- **The descending induction `app-eq:exp-b`** (without biases): for `1 ≤ n ≤ h`, the weights of
a kernel vector `ξ` into the layers `> n` vanish, and `\dot u^n ≡ 0` on every line. -/
theorem noBias_ind (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    {ξ : (layered d False).Param}
    (hξ : ξ ∈ ((layered d False).family (σe c γ) ∅).kernel (θexp c γ)) :
    ∀ m, m + 1 ≤ h →
      (∀ a v : LayeredVertex d, h - m < v.1.val → Graph.weight ξ a v = 0) ∧
      ∀ (ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ.val = h - m → ∀ x0 t,
        (layered d False).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ, k⟩ = 0 := by
  have hbias : ∀ v, Graph.bias ξ v = 0 := fun v => Graph.bias_of_not_biased _ fun hb => hb.1
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun a v hv => absurd v.1.isLt (by omega), fun ℓ k hℓ x0 t => ?_⟩
    have hout : (layered d False).IsOutput ⟨ℓ, k⟩ :=
      (layered.isOutput_iff hd hh _).mpr (by simpa using hℓ)
    exact ((Family.mem_kernel_iff_fderiv _).mp hξ) (line hd x0 t)
      (admissible_all c γ _ _) ⟨⟨ℓ, k⟩, hout⟩
  | succ m ih =>
    intro hm
    obtain ⟨hw, hu⟩ := ih (by omega)
    set n := h - (m + 1) with hn
    have hn1 : 1 ≤ n := by omega
    let ℓ' : Fin (h + 1) := ⟨n, by omega⟩
    let ℓ : Fin (h + 1) := ⟨n + 1, by omega⟩
    have hℓ : ℓ'.val + 1 = ℓ.val := rfl
    have hℓu : ℓ.val = h - m := by simp [ℓ]; omega
    -- the Step on the layer `ℓ = n + 1`
    have hstep : ∀ (j : Fin (d ℓ)) (x0 : (layered d False).Input → ℝ) (i : Fin (d ℓ')) (t : ℝ),
        Graph.weight ξ ⟨ℓ', i⟩ ⟨ℓ, j⟩ + γ * Graph.weight (θexp (wb := False) c γ) ⟨ℓ', i⟩ ⟨ℓ, j⟩
          * (layered d False).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ', i⟩ = 0 :=
      fun j x0 => (step_line hd hc hγ x0 ξ (by simp [ℓ']; omega) hℓ j 0
        (hu ℓ j hℓu x0)).2
    let j0 : Fin (d ℓ) := ⟨0, hd ℓ⟩
    have hW0 : ∀ i : Fin (d ℓ'), Graph.weight (θexp (wb := False) c γ) ⟨ℓ', i⟩ ⟨ℓ, j0⟩ ≠ 0 :=
      fun i => weight_θexp_ne hc hγ hℓ (by simp [ℓ]; omega)
    -- `\dot u^n_i ≡ s_i`
    let s : Fin (d ℓ') → ℝ := fun i =>
      -Graph.weight ξ ⟨ℓ', i⟩ ⟨ℓ, j0⟩ / (γ * Graph.weight (θexp (wb := False) c γ) ⟨ℓ', i⟩ ⟨ℓ, j0⟩)
    have hs : ∀ i x0 t, (layered d False).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ', i⟩ = s i := by
      intro i x0 t
      have e := hstep j0 x0 i t
      have hne : γ * Graph.weight (θexp (wb := False) c γ) ⟨ℓ', i⟩ ⟨ℓ, j0⟩ ≠ 0 :=
        mul_ne_zero hγ (hW0 i)
      simp only [s]
      rw [eq_div_iff hne]
      linear_combination e
    -- `s_i = 0`
    have hs0 : ∀ i, s i = 0 := by
      intro i
      by_cases hn1' : n = 1
      · have := hs i 0 0
        rw [dpre_one hd c γ _ _ ξ (ℓ := ℓ') hn1' i, hbias, line_zero] at this
        simpa using this.symm
      · let ℓ'' : Fin (h + 1) := ⟨n - 1, by omega⟩
        have := (step_line hd hc hγ 0 ξ (ℓ' := ℓ'') (ℓ := ℓ') (by simp [ℓ'']; omega)
          (by simp [ℓ'', ℓ']; omega) i (s i) (hs i 0)).1
        rw [hbias] at this
        exact this.symm
    refine ⟨fun a v hv => ?_, fun ℓ2 k hℓ2 x0 t => ?_⟩
    · by_cases hv' : h - m < v.1.val
      · exact hw a v hv'
      · by_cases hadj : (layered d False).adj a v
        · have hvv : v.1.val = n + 1 := by omega
          have haa : a.1.val = n := by have : a.1.val + 1 = v.1.val := hadj; omega
          obtain ⟨ℓa, i⟩ := a
          obtain ⟨ℓv, j⟩ := v
          have hℓa : ℓa = ℓ' := Fin.ext haa
          have hℓv : ℓv = ℓ := Fin.ext hvv
          subst hℓa hℓv
          have e := hstep j 0 i 0
          rw [hs i 0 0, hs0 i, mul_zero, add_zero] at e
          exact e
        · exact Graph.weight_of_not_adj _ hadj
    · have hℓ2' : ℓ2 = ℓ' := Fin.ext (by simp [ℓ']; omega)
      subst hℓ2'
      rw [hs k x0 t, hs0 k]

/-- **Theorem `app-thm:exp` (b), kernel part, at the explicit parameter `θexp`**: for
`σ(z) = c e^{γ z}` without biases, `N(θexp) = 0`. -/
theorem kernel_eq_bot_noBias (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {c γ : ℝ} (hc : c ≠ 0)
    (hγ : γ ≠ 0) :
    ((layered d False).family (fun z => c * Real.exp (γ * z)) ∅).kernel (θexp c γ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨hw, hu⟩ := noBias_ind hd hh hc hγ hξ (h - 1) (by omega)
  have h1 : h - (h - 1) = 1 := by omega
  rw [h1] at hw hu
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [show Graph.weight (0 : (layered d False).Param) a v = 0 by simp [Graph.weight]]
    by_cases hv : 1 < v.1.val
    · exact hw a v hv
    · by_cases hadj : (layered d False).adj a v
      · have hvv : v.1.val = 1 := by
          have : a.1.val + 1 = v.1.val := hadj; omega
        have haa : a.1.val = 0 := by have : a.1.val + 1 = v.1.val := hadj; omega
        obtain ⟨ℓa, i⟩ := a
        obtain ⟨ℓv, k⟩ := v
        have hℓa : ℓa = L0 := Fin.ext haa
        subst hℓa
        have hℓv : ℓv.val = 1 := hvv
        let xi : (layered d False).Input := ⟨⟨L0, i⟩, (layered.isInput_iff hd _).mpr rfl⟩
        have e := hu ℓv k hℓv (Pi.single xi 1) 0
        rw [line_zero, dpre_one hd c γ _ _ ξ hℓv k,
          bias_noBias, add_zero,
          Finset.sum_eq_single i] at e
        · simpa [xi] using e
        · intro j _ hj
          have : (⟨⟨L0, j⟩, (layered.isInput_iff hd _).mpr rfl⟩ : (layered d False).Input) ≠ xi :=
            fun e' => hj (by
              have := congrArg (fun v : (layered d False).Input => v.1.2.val) e'
              exact Fin.ext (by simpa [xi] using this))
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · exact Graph.weight_of_not_adj _ hadj
  · rw [bias_noBias, bias_noBias]

end ExpNet

end ConservationLaws
