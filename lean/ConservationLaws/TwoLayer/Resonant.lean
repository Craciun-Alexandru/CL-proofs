/-
**Theorem `app-s-thm:two` (ii)** (sections/appendix/c-no-laws.tex), for any number of outputs:
if `α σ(z) + (β z + γ) σ'(z) = q(z)` for `z ≠ 0`, `(α, β, γ) ≠ 0`, `deg q ≤ p` (with `γ = 0`
without biases), then `N(θ) ≠ 0` for **every** `θ` as soon as `m > d_2 · binom(d_0 + p, p)`.

For one output (`d_2 = 1`) this is the paper's statement. For `d_2` outputs the paper's direction
`ȧ_k = t_k α a_k`, `ẇ_k = t_k β w_k`, `ċ_k = t_k (β c_k + γ)` changes `f_θ` by
`∑_k t_k a_k q(w_k^T x + c_k) ∈ ℝ^{d_2}`, a vector of `d_2` polynomials of degree `≤ p` in `d_0`
variables, so `m > d_2 · binom(d_0 + p, p)` is what the counting gives. The threshold of the
one-output statement does not suffice for several outputs (for `|z|^{3/2} + 1`,
`d = (d_0, 2, 2)`, `a_1 = e_1`, `a_2 = e_2`, `w_1, w_2` independent, `N(θ) = 0` although
`m = 2 > binom(d_0, 0) = 1`).

* `TwoLayer.dpre_out_eq_Phi`, `mem_kernel_of_Phi`: `ξ ∈ N(θ)` iff the relation `app-s-eq:rel2`
  holds for every output at the admissible inputs.
* `TwoLayer.kernel_ne_bot_of_resonance`: the theorem (with the degenerate cases `a_k = 0`,
  `w_k = 0` "for a trivial reason" made explicit).
* `kernel_ne_bot_of_resonant_withoutBiases`, `kernel_ne_bot_of_resonant_withBiases`: the paper's
  forms.
-/
import ConservationLaws.TwoLayer.Multi
import ConservationLaws.ForMathlib.MvPolynomialTotalDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoLayer

open scoped Classical
open Finset Polynomial Set

variable {d : Fin 3 → ℕ} {wb : Prop}

theorem card_input (hd : ∀ ℓ, 0 < d ℓ) : Fintype.card (layered d wb).Input = d 0 := by
  rw [← Fintype.card_fin (d 0)]
  refine (Fintype.card_congr (Equiv.ofBijective (inp (wb := wb) hd) ⟨fun i j h => ?_,
    fun v => ?_⟩)).symm
  · have h1 := congrArg Subtype.val h
    simp only [inp, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1
    exact h1
  · obtain ⟨⟨ℓ, i⟩, hv⟩ := v
    have h0 := (layered.isInput_iff hd _).mp hv
    have hℓ : ℓ = 0 := Fin.ext h0
    subst hℓ
    exact ⟨i, rfl⟩

/-- The variation of the output `o` at an admissible input is the left side of the relation
`app-s-eq:rel2` for this output. -/
theorem dpre_out_eq_Phi (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ ξ : (layered d wb).Param}
    {x : (layered d wb).Input → ℝ} (hadm : x ∈ (layered d wb).admissible σ K θ)
    (o : Fin (d 2)) :
    (layered d wb).dpre σ θ x ξ ⟨2, o⟩ = (relOut θ ξ o).Phi σ x := by
  rw [Graph.dpre_eq_of_admissible hK hadm, sum_hidden_out o]
  simp only [Rel.Phi, Rel.term, relOut]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered d wb).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [if_neg hnin, Graph.act_of_not_isInput σ θ x hnin, pre_one hd, dpre_one hd]
  ring

/-- `ξ ∈ N(θ)` if the relation `app-s-eq:rel2` holds for every output at every admissible
input. -/
theorem mem_kernel_of_Phi (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ ξ : (layered d wb).Param}
    (h : ∀ x ∈ (layered d wb).admissible σ K θ, ∀ o, (relOut θ ξ o).Phi σ x = 0) :
    ξ ∈ ((layered d wb).family σ K).kernel θ := by
  refine (Family.mem_kernel_iff_fderiv _).mpr fun x hx o => ?_
  obtain ⟨⟨ℓ, o'⟩, ho⟩ := o
  have h2 := (layered.isOutput_iff hd (by norm_num) _).mp ho
  have hℓ : ℓ = 2 := Fin.ext h2
  subst hℓ
  show (layered d wb).dpre σ θ x ξ ⟨2, o'⟩ = 0
  rw [dpre_out_eq_Phi hd hK hx o']
  exact h x hx o'

theorem pre_ne_of_admissible (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {K : Set ℝ}
    {θ : (layered d wb).Param} {x : (layered d wb).Input → ℝ}
    (hx : x ∈ (layered d wb).admissible σ K θ) (k : Fin (d 1)) :
    lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x + Graph.bias θ ⟨1, k⟩
      ∉ K := by
  rw [← pre_one hd]
  exact hx ⟨1, k⟩ ((layered.isHidden_iff hd _).mpr ⟨by simp, by simp⟩)

/-- The affine function `x ↦ ⟨w_k, x⟩ + c_k` as a polynomial in the inputs. -/
noncomputable def affPoly (θ : (layered d wb).Param) (k : Fin (d 1)) :
    MvPolynomial (layered d wb).Input ℝ :=
  ∑ i, MvPolynomial.C (Graph.weight θ i.1 ⟨1, k⟩) * MvPolynomial.X i
    + MvPolynomial.C (Graph.bias θ ⟨1, k⟩)

theorem eval_affPoly (θ : (layered d wb).Param) (k : Fin (d 1)) (x : (layered d wb).Input → ℝ) :
    MvPolynomial.eval x (affPoly θ k)
      = lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x
        + Graph.bias θ ⟨1, k⟩ := by
  simp [affPoly, lin_apply]

theorem eval_aeval_affPoly (θ : (layered d wb).Param) (k : Fin (d 1)) (q : ℝ[X])
    (x : (layered d wb).Input → ℝ) :
    MvPolynomial.eval x (Polynomial.aeval (affPoly θ k) q)
      = q.eval (lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x
        + Graph.bias θ ⟨1, k⟩) := by
  rw [← eval_affPoly θ k x]
  calc MvPolynomial.eval x (Polynomial.aeval (affPoly θ k) q)
      = MvPolynomial.aeval x (Polynomial.aeval (affPoly θ k) q) := rfl
    _ = Polynomial.aeval (MvPolynomial.aeval x (affPoly θ k)) q :=
        (Polynomial.aeval_algHom_apply _ _ _).symm
    _ = q.eval (MvPolynomial.eval x (affPoly θ k)) := by
        rw [Polynomial.aeval_def, Polynomial.eval]
        rfl

theorem totalDegree_affPoly_le (θ : (layered d wb).Param) (k : Fin (d 1)) :
    (affPoly θ k).totalDegree ≤ 1 := by
  unfold affPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X _).le

/-- The weights and biases of a combination of the variations `ζ(β, γ, -α)` of the hidden
neurons. -/
theorem weight_sum_zeta (θ : (layered d wb).Param) (t : Fin (d 1) → ℝ) (α β γ : ℝ)
    (a v : LayeredVertex d) :
    Graph.weight (∑ k, t k • Graph.zeta β γ (-α) ⟨1, k⟩ θ) a v
      = ∑ k, t k * ((if v = ⟨1, k⟩ then β * Graph.weight θ a v else 0)
          + (if a = ⟨1, k⟩ then -(-α * Graph.weight θ a v) else 0)) := by
  rw [Graph.weight_sum]
  simp only [Graph.weight_smul, Graph.weight_zeta]
  exact Finset.sum_congr rfl fun k _ => by congr

theorem bias_sum_zeta (θ : (layered d wb).Param) (t : Fin (d 1) → ℝ) (α β γ : ℝ)
    (v : LayeredVertex d) :
    Graph.bias (∑ k, t k • Graph.zeta β γ (-α) ⟨1, k⟩ θ) v
      = ∑ k, t k * (if v = ⟨1, k⟩ then
          (if (layered d wb).biased v then β * Graph.bias θ v + γ else 0) else 0) := by
  rw [Graph.bias_sum]
  simp only [Graph.bias_smul, Graph.bias_zeta]
  exact Finset.sum_congr rfl fun k _ => by congr

/-- A nonzero variation which only moves the weight from the input `0` to the neuron `k`. -/
noncomputable def edgeVar (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) : (layered d wb).Param :=
  Graph.paramOf (fun a v => if a = ⟨0, ⟨0, hd 0⟩⟩ ∧ v = ⟨1, k⟩ then 1 else 0) (fun _ => 0)

theorem weight_edgeVar (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) (a v : LayeredVertex d) :
    Graph.weight (edgeVar (wb := wb) hd k) a v
      = if a = ⟨0, ⟨0, hd 0⟩⟩ ∧ v = ⟨1, k⟩ then 1 else 0 := by
  rw [edgeVar, Graph.weight_paramOf]
  split_ifs with h1 h2 h2 <;> try rfl
  exfalso
  apply h1
  rw [h2.1, h2.2, layered.adj_iff]
  rfl

theorem edgeVar_ne_zero (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) : edgeVar (wb := wb) hd k ≠ 0 := by
  intro h
  have := weight_edgeVar (wb := wb) hd k ⟨0, ⟨0, hd 0⟩⟩ ⟨1, k⟩
  rw [h, Graph.weight_zero, if_pos ⟨rfl, rfl⟩] at this
  exact zero_ne_one this

theorem bias_edgeVar (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) (v : LayeredVertex d) :
    Graph.bias (edgeVar (wb := wb) hd k) v = 0 := by
  rw [edgeVar, Graph.bias_paramOf]
  split_ifs <;> rfl

/-- **Theorem `app-s-thm:two` (ii), any number of outputs.** Let `σ` be differentiable off `0`
and `α σ(z) + (β z + γ) σ'(z) = q(z)` for `z ≠ 0`, with `(α, β, γ) ≠ 0`, a polynomial `q` of
degree `≤ p`, and `γ = 0` without biases. If `m > d_2 · binom(d_0 + p, p)`, then `N(θ) ≠ 0` for
every parameter `θ` of the two-layer network `(d_0, m, d_2)`. -/
theorem kernel_ne_bot_of_resonance (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hK : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ σ z) {α β γ : ℝ} {q : ℝ[X]} {p : ℕ}
    (hne : (α, β, γ) ≠ (0, 0, 0)) (hΓ : wb ∨ γ = 0) (hq : q.natDegree ≤ p)
    (hres : ∀ z, z ≠ 0 → α * σ z + (β * z + γ) * deriv σ z = q.eval z)
    (hm : d 2 * (d 0 + p).choose p < d 1) (θ : (layered d wb).Param) :
    ((layered d wb).family σ {0}).kernel θ ≠ ⊥ := by
  -- degenerate case: a neuron without output weights, or constantly at the kink
  by_cases hdeg : ∃ k : Fin (d 1), (∀ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ = 0) ∨
      ((∀ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ = 0) ∧ Graph.bias θ ⟨1, k⟩ = 0)
  · obtain ⟨k, hk⟩ := hdeg
    refine fun hbot => edgeVar_ne_zero (wb := wb) hd k ?_
    rw [← Submodule.mem_bot ℝ, ← hbot]
    refine mem_kernel_of_Phi hd hK fun x hx o => ?_
    have hz := pre_ne_of_admissible hd hx k
    simp only [Rel.Phi, Rel.term, relOut, weight_edgeVar, bias_edgeVar]
    rw [Finset.sum_eq_single k]
    · rcases hk with ha | ⟨hw, hb⟩
      · simp [ha o]
      · exfalso
        apply hz
        rw [hb, add_zero, lin_apply, Set.mem_singleton_iff]
        refine Finset.sum_eq_zero fun i _ => ?_
        obtain ⟨⟨ℓ, i'⟩, hi⟩ := i
        have hℓ : ℓ = 0 := Fin.ext ((layered.isInput_iff hd _).mp hi)
        subst hℓ
        rw [hw i', zero_mul]
    · intro j _ hjk
      have : ∀ i : (layered d wb).Input, ¬ (i.1 = ⟨0, ⟨0, hd 0⟩⟩ ∧
          (⟨1, j⟩ : LayeredVertex d) = ⟨1, k⟩) := fun i h => hjk (by
        have := h.2; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this; exact this)
      simp [hjk, lin_apply]
    · simp
  push Not at hdeg
  -- a neuron with `w_k = 0` and `c_k ≠ 0`: move `c_k` and compensate with the output biases
  by_cases hdeg2 : ∃ k : Fin (d 1), ∀ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ = 0
  · obtain ⟨k, hk⟩ := hdeg2
    have hb := (hdeg k).2 hk
    have hbk : (layered d wb).biased ⟨1, k⟩ := by
      by_contra hnb; exact hb (Graph.bias_of_not_biased _ hnb)
    have hwb : wb := hbk.1
    set c := Graph.bias θ ⟨1, k⟩ with hc
    let ξ : (layered d wb).Param := Graph.paramOf (fun _ _ => 0) fun v =>
      if v = ⟨1, k⟩ then 1 else if v.1 = 2 then -(Graph.weight θ ⟨1, k⟩ v * deriv σ c) else 0
    have hξb : ∀ v, (layered d wb).biased v → Graph.bias ξ v
        = if v = ⟨1, k⟩ then 1 else if v.1 = 2 then -(Graph.weight θ ⟨1, k⟩ v * deriv σ c)
          else 0 := fun v hv => by
      simp only [ξ, Graph.bias_paramOf, if_pos hv]
    have hbias2 : ∀ o : Fin (d 2), (layered d wb).biased ⟨2, o⟩ :=
      fun o => ⟨hwb, ⟨⟨1, k⟩, rfl⟩⟩
    have hbias1 : ∀ j : Fin (d 1), (layered d wb).biased ⟨1, j⟩ :=
      fun j => ⟨hwb, ⟨⟨0, ⟨0, hd 0⟩⟩, rfl⟩⟩
    refine fun hbot => ?_
    have hmem : ξ ∈ ((layered d wb).family σ {0}).kernel θ := by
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
      · rw [hξb _ (hbias1 k), if_pos rfl, hk0, zero_add]
        have h1 : Graph.weight ξ ⟨1, k⟩ ⟨2, o⟩ = 0 := by
          simp [ξ, Graph.weight_paramOf]
        have h2 : ¬ ((⟨2, o⟩ : LayeredVertex d) = ⟨1, k⟩) := by
          simp
        rw [h1, if_neg h2, if_pos rfl]
        ring
      · intro j _ hjk
        have h1 : Graph.weight ξ ⟨1, j⟩ ⟨2, o⟩ = 0 := by
          simp [ξ, Graph.weight_paramOf]
        have h2 : ¬ ((⟨1, j⟩ : LayeredVertex d) = ⟨1, k⟩) := by
          simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; exact hjk
        have h3 : ¬ ((⟨1, j⟩ : LayeredVertex d).1 = 2) := by simp
        rw [h1, hξb _ (hbias1 j), if_neg h2, if_neg h3]
        ring
      · simp
    rw [hbot, Submodule.mem_bot] at hmem
    have := hξb ⟨1, k⟩ (hbias1 k)
    rw [hmem, Graph.bias_zero, if_pos rfl] at this
    exact zero_ne_one this
  push Not at hdeg2
  -- the main case: the paper's direction
  have ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0 :=
    fun k => (hdeg k).1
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
    · simp only [if_true]
      by_cases hb : (layered d wb).biased ⟨1, k⟩
      · rw [if_pos hb]
      · have hγ : γ = 0 := hΓ.resolve_left fun hwb => hb ⟨hwb, ⟨⟨0, ⟨0, hd 0⟩⟩, rfl⟩⟩
        rw [if_neg hb, Graph.bias_of_not_biased _ hb, hγ]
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
  have hmem : ξ ∈ ((layered d wb).family σ {0}).kernel θ := by
    refine mem_kernel_of_Phi hd hK fun x hx o => ?_
    rw [← hT o x]
    simp only [Rel.Phi, Rel.term, relOut, hBo, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz := pre_ne_of_admissible hd hx k
    set L := lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x with hL
    have hψ : lin (fun i : (layered d wb).Input => Graph.weight ξ i.1 ⟨1, k⟩) x
        = t k * β * L := by
      rw [hL, lin_apply, lin_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hWin]; ring
    rw [hψ, hWout, hBh, ← hres _ (by simpa using hz)]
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
    · obtain ⟨i, hi⟩ := hdeg2 k
      have := hWin (inp hd i) k
      rw [hmem, Graph.weight_zero] at this
      exact mul_ne_zero hk (mul_ne_zero hβ hi) this.symm
  · obtain ⟨o, ho⟩ := ha k
    have := hWout k o
    rw [hmem, Graph.weight_zero] at this
    exact mul_ne_zero hk (mul_ne_zero hα ho) this.symm

/-- **Theorem `app-s-thm:two` (ii), without biases.** If `σ` is resonant
(`α σ + β z σ' = q` on `z ≠ 0`, `(α, β) ≠ 0`) with `deg q ≤ p`, then `N(θ) ≠ 0` for every `θ`
as soon as `m > d_2 · binom(d_0 + p, p)` (for one output: `m > binom(d_0 + p, p)`, as in the
paper). -/
theorem kernel_ne_bot_of_resonant_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → DifferentiableAt ℝ σ y) {p : ℕ}
    (hres : ∃ (α β : ℝ) (q : ℝ[X]), (α, β) ≠ (0, 0) ∧ q.natDegree ≤ p ∧
      ∀ z, z ≠ 0 → α * σ z + β * z * deriv σ z = q.eval z)
    (hm : d 2 * (d 0 + p).choose p < d 1) (θ : (layered d False).Param) :
    ((layered d False).family σ {0}).kernel θ ≠ ⊥ := by
  obtain ⟨α, β, q, hne, hq, h⟩ := hres
  refine kernel_ne_bot_of_resonance hd (fun z hz => hσ z (by simpa using hz)) (γ := 0)
    (fun h0 => hne (by simp only [Prod.mk.injEq] at h0 ⊢; exact ⟨h0.1, h0.2.1⟩))
    (Or.inr rfl) hq (fun z hz => by rw [← h z hz]; ring) hm θ

/-- **Theorem `app-s-thm:two` (ii), with biases.** If `σ` is resonant with biases
(`α σ + (β z + γ) σ' = q` on `z ≠ 0`, `(α, β, γ) ≠ 0`) with `deg q ≤ p`, then `N(θ) ≠ 0` for
every `θ` as soon as `m > d_2 · binom(d_0 + p, p)`. -/
theorem kernel_ne_bot_of_resonant_withBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → DifferentiableAt ℝ σ y) {p : ℕ}
    (hres : ∃ (α β γ : ℝ) (q : ℝ[X]), (α, β, γ) ≠ (0, 0, 0) ∧ q.natDegree ≤ p ∧
      ∀ z, z ≠ 0 → α * σ z + (β * z + γ) * deriv σ z = q.eval z)
    (hm : d 2 * (d 0 + p).choose p < d 1) (θ : (layered d True).Param) :
    ((layered d True).family σ {0}).kernel θ ≠ ⊥ := by
  obtain ⟨α, β, γ, q, hne, hq, h⟩ := hres
  exact kernel_ne_bot_of_resonance hd (fun z hz => hσ z (by simpa using hz)) hne
    (Or.inl trivial) hq h hm θ

end TwoLayer

end ConservationLaws
