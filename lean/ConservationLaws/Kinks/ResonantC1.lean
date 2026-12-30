/-
**Theorem `app-s-thm:two` (ii)** (sections/appendix/g-other.tex) for activations of class `C¹`.

In the paper the admissible inputs `𝒳_θ` are the inputs at which no pre-activation is a kink, and
for a `C¹` activation `𝒳_θ = ℝ^{d_0}` (Appendix A). The statement
`TwoLayer.kernel_ne_bot_of_resonance` uses the kink set `{0}` for every `σ`, that is, it tests
`∇_θ f_θ(x)` only at inputs with all `⟨w_k, x⟩ + c_k ≠ 0`; for a `C¹` activation its kernel can
be larger than the paper's `N(θ)`. Here the statement is proved with the kink set `∅`, the paper's
`N(θ)` for `C¹` activations (for instance `z^2 + 1`, `e^z + 1`, `z + e^{-z}` of
Remark `app-rem:computed`).

The proof is the paper's direction `ȧ_k = t_k α a_k`, `ẇ_k = t_k β w_k`,
`ċ_k = t_k (β c_k + γ)` (the resonance relation extends to `z = 0` by continuity). The
degenerate parameters need more care than "a trivial reason" once inputs on the hyperplanes are
admissible:
* some `a_k = 0`: moving `w_k` does not change `f_θ`;
* some `w_k = 0`, with biases: move `c_k` and compensate with the output biases;
* some `w_k = 0`, without biases, and `α ≠ 0`: the paper's direction is still nonzero;
* some `w_k = 0`, without biases, and `α = 0`: then `β z σ'(z) = q(z)` with `β ≠ 0` and `σ` of
  class `C¹`, so `q(0) = 0` and `σ` is a polynomial of degree `≤ deg q`
  (`Kinks.exists_poly_of_resonance_zero`), and the dimension count for polynomial activations
  (`Kinks.finrank_param_le_poly`) gives `N(θ) ≠ 0`.

* `Kinks.kernel_ne_bot_of_resonance_C1`: any number of outputs `d_2`, threshold
  `m > d_2 · binom(d_0 + p, p)` (the paper's for `d_2 = 1`).
* `Kinks.kernel_ne_bot_of_resonant_C1_withoutBiases`, `..._withBiases`: in the terms of
  Definition `app-s-def:res`.
-/
import ConservationLaws.Kinks.PolyKernel

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Kinks

open scoped Classical
open Finset Polynomial Set Module TwoLayer

variable {d : Fin 3 → ℕ} {wb : Prop}

/-- A `C¹` function with `β z σ'(z) = q(z)` for all `z` and `β ≠ 0` is a polynomial of degree at
most `deg q`. -/
theorem exists_poly_of_resonance_zero {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) {β : ℝ} (hβ : β ≠ 0)
    {q : ℝ[X]} (h : ∀ z, β * z * deriv σ z = q.eval z) :
    ∃ P : ℝ[X], P.natDegree ≤ q.natDegree ∧ σ = fun z => P.eval z := by
  have hq0 : q.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, ← h 0]; ring
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr hq0
  have hσd : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have hcd : Continuous (deriv σ) := hσ.continuous_deriv le_rfl
  have hder : deriv σ = fun z => (C β⁻¹ * r).eval z := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcd
      (C β⁻¹ * r).continuous fun z hz => ?_
    have hz : z ≠ 0 := hz
    have := h z
    rw [hr, eval_mul, eval_X] at this
    simp only [eval_mul, eval_C]
    field_simp
    have h' : z * (β * deriv σ z - r.eval z) = 0 := by linarith
    have := (mul_eq_zero.mp h').resolve_left hz
    linarith
  obtain ⟨Q, hQ⟩ := Dilation.exists_antideriv (C β⁻¹ * r)
  have hconst := is_const_of_deriv_eq_zero (f := fun z => σ z - Q.eval z)
    (fun z => (hσd z).sub Q.differentiableAt) (fun z => by
      have h1 : HasDerivAt (fun z => σ z - Q.eval z) (deriv σ z - (derivative Q).eval z) z :=
        (hσd z).hasDerivAt.sub (Q.hasDerivAt z)
      rw [h1.deriv, hQ, hder, sub_self])
  refine ⟨Q + C (σ 0 - Q.eval 0), ?_, funext fun z => ?_⟩
  · refine (natDegree_add_C).le.trans ?_
    have h1 : (derivative Q).natDegree = Q.natDegree - 1 := natDegree_derivative Q
    rw [hQ] at h1
    have h2 : (C β⁻¹ * r).natDegree ≤ r.natDegree := natDegree_C_mul_le _ _
    by_cases hr0 : r = 0
    · subst hr0
      simp only [mul_zero, natDegree_zero] at h1
      have : Q.natDegree ≤ 1 := by omega
      by_cases hQ1 : Q.natDegree = 1
      · exfalso
        have hlead : (derivative Q).coeff 0 = Q.coeff 1 := by
          rw [coeff_derivative]; simp
        rw [hQ, mul_zero, coeff_zero] at hlead
        have : Q.leadingCoeff = 0 := by rw [leadingCoeff, hQ1, ← hlead]
        rw [leadingCoeff_eq_zero] at this
        rw [this, natDegree_zero] at hQ1
        exact zero_ne_one hQ1
      · omega
    · have hqr : q.natDegree = r.natDegree + 1 := by
        rw [hr, natDegree_X_mul hr0, add_comm]
      omega
  · have := hconst z 0
    simp only [eval_add, eval_C]
    linarith

/-- **Theorem `app-s-thm:two` (ii) for a `C¹` activation**, any number of outputs. Let `σ` be of
class `C¹` with `α σ(z) + (β z + γ) σ'(z) = q(z)` for `z ≠ 0`, `(α, β, γ) ≠ 0`, `deg q ≤ p`, and
`γ = 0` without biases. If `m > d_2 · binom(d_0 + p, p)`, then `N(θ) ≠ 0` for every parameter
`θ`, where `N(θ)` is taken over all inputs. -/
theorem kernel_ne_bot_of_resonance_C1 (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    {α β γ : ℝ} {q : ℝ[X]} {p : ℕ}
    (hne : (α, β, γ) ≠ (0, 0, 0)) (hΓ : wb ∨ γ = 0) (hq : q.natDegree ≤ p)
    (hres : ∀ z, z ≠ 0 → α * σ z + (β * z + γ) * deriv σ z = q.eval z)
    (hm : d 2 * (d 0 + p).choose p < d 1) (θ : (layered d wb).Param) :
    ((layered d wb).family σ ∅).kernel θ ≠ ⊥ := by
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ σ z := fun z _ =>
    (hσ.differentiable one_ne_zero) z
  have hglob : ∀ z, α * σ z + (β * z + γ) * deriv σ z = q.eval z := by
    have hc : Continuous σ := hσ.continuous
    have hc' : Continuous (deriv σ) := hσ.continuous_deriv le_rfl
    have e := Continuous.ext_on (dense_compl_singleton (0 : ℝ))
      ((continuous_const.mul hc).add
        (((continuous_const.mul continuous_id).add continuous_const).mul hc'))
      q.continuous (fun z hz => hres z hz)
    exact fun z => congrFun e z
  -- a neuron without output weights: moving its incoming weight does not change `f_θ`
  by_cases hdeg : ∃ k : Fin (d 1), ∀ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ = 0
  · obtain ⟨k, hk⟩ := hdeg
    refine fun hbot => edgeVar_ne_zero (wb := wb) hd k ?_
    rw [← Submodule.mem_bot ℝ, ← hbot]
    refine mem_kernel_of_Phi hd hK fun x _ o => ?_
    simp only [Rel.Phi, Rel.term, relOut, weight_edgeVar, bias_edgeVar]
    rw [Finset.sum_eq_single k]
    · simp [hk o]
    · intro j _ hjk
      have : ∀ i : (layered d wb).Input, ¬ (i.1 = ⟨0, ⟨0, hd 0⟩⟩ ∧
          (⟨1, j⟩ : LayeredVertex d) = ⟨1, k⟩) := fun i h => hjk (by
        have := h.2; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this; exact this)
      simp [hjk, lin_apply]
    · simp
  push Not at hdeg
  -- a neuron with `w_k = 0` and `c_k ≠ 0`: move `c_k` and compensate with the output biases
  by_cases hdeg2 : ∃ k : Fin (d 1), (∀ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ = 0) ∧ wb
  · obtain ⟨k, hk, hwb⟩ := hdeg2
    set c := Graph.bias θ ⟨1, k⟩ with hc
    let ξ : (layered d wb).Param := Graph.paramOf (fun _ _ => 0) fun v =>
      if v = ⟨1, k⟩ then 1 else if v.1 = 2 then -(Graph.weight θ ⟨1, k⟩ v * deriv σ c) else 0
    have hξb : ∀ v, (layered d wb).biased v → Graph.bias ξ v
        = if v = ⟨1, k⟩ then 1 else if v.1 = 2 then -(Graph.weight θ ⟨1, k⟩ v * deriv σ c)
          else 0 := fun v hv => by
      simp only [ξ, Graph.bias_paramOf, ite_eq_left hv]
    have hbias2 : ∀ o : Fin (d 2), (layered d wb).biased ⟨2, o⟩ :=
      fun o => ⟨hwb, ⟨⟨1, k⟩, rfl⟩⟩
    have hbias1 : ∀ j : Fin (d 1), (layered d wb).biased ⟨1, j⟩ :=
      fun j => ⟨hwb, ⟨⟨0, ⟨0, hd 0⟩⟩, rfl⟩⟩
    refine fun hbot => ?_
    have hmem : ξ ∈ ((layered d wb).family σ ∅).kernel θ := by
      refine mem_kernel_of_Phi hd hK fun x hx o => ?_
      have hlin : ∀ j : Fin (d 1),
          lin (fun i : (layered d wb).Input => Graph.weight ξ i.1 ⟨1, j⟩) x = 0 := by
        intro j
        rw [lin_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [ξ, Graph.weight_paramOf]
      have hk0 : lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x = 0 := by
        rw [lin_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨⟨ℓ, i'⟩, hi⟩ := i
        have hℓ : ℓ = 0 := Fin.ext ((layered.isInput_iff hd _).mp hi)
        subst hℓ
        rw [hk i', zero_mul]
      simp only [Rel.Phi, Rel.term, relOut, hlin, zero_add]
      rw [hξb _ (hbias2 o), Finset.sum_eq_single k]
      · rw [hξb _ (hbias1 k), ite_eq_left rfl, hk0, zero_add]
        have h1 : Graph.weight ξ ⟨1, k⟩ ⟨2, o⟩ = 0 := by
          simp [ξ, Graph.weight_paramOf]
        have h2 : ¬ ((⟨2, o⟩ : LayeredVertex d) = ⟨1, k⟩) := by
          simp
        rw [h1, ite_eq_right h2, ite_eq_left rfl]
        ring
      · intro j _ hjk
        have h1 : Graph.weight ξ ⟨1, j⟩ ⟨2, o⟩ = 0 := by
          simp [ξ, Graph.weight_paramOf]
        have h2 : ¬ ((⟨1, j⟩ : LayeredVertex d) = ⟨1, k⟩) := by
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact hjk
        have h3 : ¬ ((⟨1, j⟩ : LayeredVertex d).1 = 2) := by simp
        rw [h1, hξb _ (hbias1 j), ite_eq_right h2, ite_eq_right h3]
        ring
      · simp
    rw [hbot, Submodule.mem_bot] at hmem
    have := hξb ⟨1, k⟩ (hbias1 k)
    rw [hmem, Graph.bias_zero, ite_eq_left rfl] at this
    exact zero_ne_one this
  -- a neuron with `w_k = 0` without biases and `α = 0`: then `σ` is a polynomial
  by_cases hdeg3 : (∃ k : Fin (d 1), ∀ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ = 0) ∧ α = 0
  · obtain ⟨⟨k0, hk0⟩, hα⟩ := hdeg3
    have hγ : γ = 0 := hΓ.resolve_left fun hwb => hdeg2 ⟨k0, hk0, hwb⟩
    have hβ : β ≠ 0 := fun hβ => hne (by rw [hα, hβ, hγ])
    obtain ⟨P, hPdeg, hP⟩ := exists_poly_of_resonance_zero hσ hβ fun z => by
      have := hglob z
      rw [hα, hγ] at this
      linarith
    subst hP
    have h1 := finrank_param_le_poly hd (hPdeg.trans hq) ∅ θ
    have h2 := edges_le_finrank_param d wb
    have h0 := hd 0
    have hpos : 0 < finrank ℝ (((layered d wb).family (fun z => P.eval z) ∅).kernel θ) := by
      nlinarith
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  have hwk : α = 0 → ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0 := by
    intro hα k
    by_contra hk
    push Not at hk
    exact hdeg3 ⟨⟨k, hk⟩, hα⟩
  -- the main case: the paper's direction
  have ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0 :=
    fun k => hdeg k
  -- the polynomials `q(⟨w_k, x⟩ + c_k)`, of total degree `≤ p`
  let P : Fin (d 1) → MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ p := fun k =>
    ⟨Polynomial.aeval (affPoly θ k) q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((MvPolynomial.totalDegree_aeval_le (totalDegree_affPoly_le θ k) q).trans hq)⟩
  let T : (Fin (d 1) → ℝ) →ₗ[ℝ]
      (Fin (d 2) → MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ p) :=
    LinearMap.pi fun o =>
      Fintype.linearCombination ℝ (fun k => Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ • P k)
  have hdim : Module.finrank ℝ
      (Fin (d 2) → MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ p)
      < Module.finrank ℝ (Fin (d 1) → ℝ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun,
      MvPolynomial.finrank_restrictTotalDegree, card_input hd]
    simpa using hm
  obtain ⟨t, ht, ht0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
  have hT : ∀ (o : Fin (d 2)) (x : (layered d wb).Input → ℝ), ∑ k, t k *
      (Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ * q.eval (lin (fun i : (layered d wb).Input =>
        Graph.weight θ i.1 ⟨1, k⟩) x + Graph.bias θ ⟨1, k⟩)) = 0 := by
    intro o x
    have h1 := congrFun (LinearMap.mem_ker.mp ht) o
    have h2 := congrArg (fun F : MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ p =>
      MvPolynomial.eval x (F : MvPolynomial (layered d wb).Input ℝ)) h1
    simp only [T, LinearMap.pi_apply, Fintype.linearCombination_apply, Pi.zero_apply,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, map_sum, map_zero,
      MvPolynomial.smul_eval, P, eval_aeval_affPoly] at h2
    rw [← h2]
  -- the variation `ξ = ∑_k t_k ζ_k`, `ζ_k = (ȧ_k, ẇ_k, ċ_k) = (α a_k, β w_k, β c_k + γ)`
  set ξ : (layered d wb).Param := ∑ k, t k • Graph.zeta β γ (-α) ⟨1, k⟩ θ with hξ
  have hnei : ∀ (i : (layered d wb).Input) (j : Fin (d 1)), i.1 ≠ ⟨1, j⟩ := by
    intro i j h
    have h0 := (layered.isInput_iff hd _).mp i.2
    rw [h] at h0
    simp at h0
  have hWin : ∀ (i : (layered d wb).Input) (k : Fin (d 1)),
      Graph.weight ξ i.1 ⟨1, k⟩ = t k * (β * Graph.weight θ i.1 ⟨1, k⟩) := by
    intro i k
    rw [hξ, weight_sum_zeta, Finset.sum_eq_single k]
    · simp [hnei i k]
    · intro j _ hjk
      have : ¬ ((⟨1, k⟩ : LayeredVertex d) = ⟨1, j⟩) := by
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact Ne.symm hjk
      simp [this, hnei i j]
    · simp
  have hWout : ∀ (k : Fin (d 1)) (o : Fin (d 2)),
      Graph.weight ξ ⟨1, k⟩ ⟨2, o⟩ = t k * (α * Graph.weight θ ⟨1, k⟩ ⟨2, o⟩) := by
    intro k o
    rw [hξ, weight_sum_zeta, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have : ¬ ((⟨1, k⟩ : LayeredVertex d) = ⟨1, j⟩) := by
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact Ne.symm hjk
      simp [this]
    · simp
  have hBh : ∀ k : Fin (d 1), Graph.bias ξ ⟨1, k⟩ = t k * (β * Graph.bias θ ⟨1, k⟩ + γ) := by
    intro k
    rw [hξ, bias_sum_zeta, Finset.sum_eq_single k]
    · simp only [ite_true]
      by_cases hb : (layered d wb).biased ⟨1, k⟩
      · rw [ite_eq_left hb]
      · have hγ : γ = 0 := hΓ.resolve_left fun hwb => hb ⟨hwb, ⟨⟨0, ⟨0, hd 0⟩⟩, rfl⟩⟩
        rw [ite_eq_right hb, Graph.bias_of_not_biased _ hb, hγ]
        ring
    · intro j _ hjk
      have : ¬ ((⟨1, k⟩ : LayeredVertex d) = ⟨1, j⟩) := by
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact Ne.symm hjk
      simp [this]
    · simp
  have hBo : ∀ o : Fin (d 2), Graph.bias ξ ⟨2, o⟩ = 0 := by
    intro o
    rw [hξ, bias_sum_zeta]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp
  have hmem : ξ ∈ ((layered d wb).family σ ∅).kernel θ := by
    refine mem_kernel_of_Phi hd hK fun x hx o => ?_
    rw [← hT o x]
    simp only [Rel.Phi, Rel.term, relOut, hBo, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    set L := lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x with hL
    have hψ : lin (fun i : (layered d wb).Input => Graph.weight ξ i.1 ⟨1, k⟩) x
        = t k * β * L := by
      rw [hL, lin_apply, lin_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hWin]; ring
    rw [hψ, hWout, hBh, ← hglob _]
    ring
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ht0
  simp only [Pi.zero_apply] at hk
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · have hγ : γ ≠ 0 := fun hγ => hne (by rw [hα, hβ, hγ])
      have hwb : wb := hΓ.resolve_right hγ
      have := hBh k
      rw [hmem, Graph.bias_zero, hβ, zero_mul, zero_add] at this
      exact mul_ne_zero hk hγ this.symm
    · obtain ⟨i, hi⟩ := hwk hα k
      have := hWin (inp hd i) k
      rw [hmem, Graph.weight_zero] at this
      exact mul_ne_zero hk (mul_ne_zero hβ hi) this.symm
  · obtain ⟨o, ho⟩ := ha k
    have := hWout k o
    rw [hmem, Graph.weight_zero] at this
    exact mul_ne_zero hk (mul_ne_zero hα ho) this.symm


/-- **Theorem `app-s-thm:two` (ii), without biases, `C¹` activation**: if `σ` is resonant
(`α σ + β z σ' = q` on `z ≠ 0`, `(α, β) ≠ 0`) with `deg q ≤ p`, then `N(θ) ≠ 0` (all inputs
admissible) for every `θ` as soon as `m > d_2 · binom(d_0 + p, p)`. -/
theorem kernel_ne_bot_of_resonant_C1_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) {p : ℕ}
    (hres : ∃ (α β : ℝ) (q : ℝ[X]), (α, β) ≠ (0, 0) ∧ q.natDegree ≤ p ∧
      ∀ z, z ≠ 0 → α * σ z + β * z * deriv σ z = q.eval z)
    (hm : d 2 * (d 0 + p).choose p < d 1) (θ : (layered d False).Param) :
    ((layered d False).family σ ∅).kernel θ ≠ ⊥ := by
  obtain ⟨α, β, q, hne, hq, h⟩ := hres
  refine kernel_ne_bot_of_resonance_C1 hd hσ (γ := 0)
    (fun h0 => hne (by simp only [Prod.mk.injEq] at h0 ⊢; exact ⟨h0.1, h0.2.1⟩))
    (Or.inr rfl) hq (fun z hz => by rw [← h z hz]; ring) hm θ

/-- **Theorem `app-s-thm:two` (ii), with biases, `C¹` activation**: if `σ` is resonant with
biases with `deg q ≤ p`, then `N(θ) ≠ 0` (all inputs admissible) for every `θ` as soon as
`m > d_2 · binom(d_0 + p, p)`. -/
theorem kernel_ne_bot_of_resonant_C1_withBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) {p : ℕ}
    (hres : ∃ (α β γ : ℝ) (q : ℝ[X]), (α, β, γ) ≠ (0, 0, 0) ∧ q.natDegree ≤ p ∧
      ∀ z, z ≠ 0 → α * σ z + (β * z + γ) * deriv σ z = q.eval z)
    (hm : d 2 * (d 0 + p).choose p < d 1) (θ : (layered d True).Param) :
    ((layered d True).family σ ∅).kernel θ ≠ ⊥ := by
  obtain ⟨α, β, γ, q, hne, hq, h⟩ := hres
  exact kernel_ne_bot_of_resonance_C1 hd hσ hne (Or.inl trivial) hq h hm θ

end Kinks

end ConservationLaws
