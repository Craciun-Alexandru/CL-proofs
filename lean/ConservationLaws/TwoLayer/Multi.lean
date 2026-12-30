/-
**Theorem `app-s-thm:two` (i) for several outputs** (sections/appendix/c-no-laws.tex): the
two-layer network `layered d wb` with `d = (d_0, m, d_2)`, `d_2 ≥ 1` arbitrary, i.e.
`f_θ(x) = ∑_k a_k σ(w_k^T x + c_k) + c_0` with `a_k, c_0 ∈ ℝ^{d_2}`.

The paper states the theorem for one output. The proof works output by output: the relation
`app-s-eq:rel2` holds for every output `o` with the same `ω_k`, `γ_k` (the variations of the
first layer) and with `α_{k,o}`, `a_{k,o}`, `γ_{0,o}`. For a neuron `k` choose an output `o`
with `a_{k,o} ≠ 0`; the argument for this output gives `ω_k^⊥ = 0` (`Rel.psi_eq_smul_of_ne`).
Then, for every output, `g_{k,o} = α_{k,o} σ + (a_{k,o} β_k z + a_{k,o} γ_k') σ'` is a polynomial
on `ℝ \ {0}` (`Rel.core_of_psi`, which does not need `a_{k,o} ≠ 0`), and non-resonance gives
`α_{k,o} = 0` for all `o` and `β_k = γ_k' = 0` from the output with `a_{k,o} ≠ 0`. The
hypothesis "`a_k ≠ 0`" is read for the vector `a_k ∈ ℝ^{d_2}`.

* `TwoLayer.relOut`, `TwoLayer.relOut_Phi`: the relation for the output `o`.
* `TwoLayer.kernel_eq_bot_multi` (and `_withBiases`, `_withoutBiases`): `N(θ) = 0`.
* `TwoLayer.goodPolyMulti`, `dense_goodPolyMulti`: genericity for `d_0 ≥ 2`.
* `TwoLayer.eq_of_isLaw_multi`: no nonconstant law on a connected open set.
* `TwoLayer.known_multi_withoutBiases`, `known_multi_withBiases`: the kernel part of
  `app-thm:known` (1) for every output dimension.
-/
import ConservationLaws.TwoLayer.Known

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoLayer

open scoped Classical Topology
open Finset Polynomial Set

variable {d : Fin 3 → ℕ} {wb : Prop}

theorem sum_hidden_out (o : Fin (d 2)) (F : LayeredVertex d → ℝ) :
    ∑ a, (if (layered d wb).adj a ⟨2, o⟩ then F a else 0) = ∑ k : Fin (d 1), F ⟨1, k⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp [layered.adj_iff]

/-- The relation `app-s-eq:rel2` of a variation `ξ` at `θ`, for the output `o`. -/
noncomputable def relOut (θ ξ : (layered d wb).Param) (o : Fin (d 2)) :
    Rel ((layered d wb).Input → ℝ) (Fin (d 1)) where
  φ k := lin fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩
  ψ k := lin fun i : (layered d wb).Input => Graph.weight ξ i.1 ⟨1, k⟩
  c k := Graph.bias θ ⟨1, k⟩
  γ k := Graph.bias ξ ⟨1, k⟩
  α k := Graph.weight ξ ⟨1, k⟩ ⟨2, o⟩
  a k := Graph.weight θ ⟨1, k⟩ ⟨2, o⟩
  γ0 := Graph.bias ξ ⟨2, o⟩

/-- **The relation `app-s-eq:rel2` for the output `o`** holds off the hyperplanes for every
`ξ ∈ N(θ)`. -/
theorem relOut_Phi (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    {θ ξ : (layered d wb).Param} (hξ : ξ ∈ ((layered d wb).family σ K).kernel θ)
    (o : Fin (d 2)) (x : (layered d wb).Input → ℝ)
    (hx : ∀ k : Fin (d 1), (relOut θ ξ o).φ k x + (relOut θ ξ o).c k ∉ K) :
    (relOut θ ξ o).Phi σ x = 0 := by
  have hadm : x ∈ (layered d wb).admissible σ K θ := by
    intro v hv
    obtain ⟨ℓ, k⟩ := v
    have h1 := (layered.isHidden_iff hd _).mp hv
    have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
    subst hℓ
    rw [pre_one hd]
    exact hx k
  have hout : (layered d wb).IsOutput ⟨2, o⟩ :=
    (layered.isOutput_iff hd (by norm_num) _).mpr rfl
  have h0 : (layered d wb).dpre σ θ x ξ ⟨2, o⟩ = 0 :=
    (Family.mem_kernel_iff_fderiv _).mp hξ x hadm ⟨⟨2, o⟩, hout⟩
  rw [Graph.dpre_eq_of_admissible hK hadm, sum_hidden_out o] at h0
  rw [← h0]
  simp only [Rel.Phi, Rel.term, relOut]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered d wb).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [if_neg hnin, Graph.act_of_not_isInput σ θ x hnin, pre_one hd, dpre_one hd]
  ring

/-- The hypotheses on `θ` give the hypotheses on the relation (for every output). -/
theorem relOut_phi_ne (hd : ∀ ℓ, 0 < d ℓ) (θ ξ : (layered d wb).Param) (o : Fin (d 2))
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) (k : Fin (d 1)) :
    (relOut θ ξ o).φ k ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := hw k
  have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
  simp only [relOut, lin_single, LinearMap.zero_apply] at this
  exact hi this

theorem relOut_par (hd : ∀ ℓ, 0 < d ℓ) (θ ξ : (layered d wb).Param) (o : Fin (d 2))
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩)
    (j k : Fin (d 1)) (hjk : j ≠ k) (s : ℝ) :
    (relOut θ ξ o).φ j ≠ s • (relOut θ ξ o).φ k := by
  intro h
  obtain ⟨i, hi⟩ := hpar j k hjk s
  have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
  simp only [relOut, lin_single, LinearMap.smul_apply, smul_eq_mul] at this
  exact hi this

/-- **Theorem `app-s-thm:two` (i), kernel part, any number of outputs.** Two-layer network
`(d_0, m, d_2)`, with biases (`wb`) or without. Let `σ` be analytic on `ℝ \ {0}`, not a
polynomial on one of the half-lines, and not resonant (`NotResonantFor wb σ`). If every
`a_k ∈ ℝ^{d_2}` is nonzero (some output weight `a_{k,o} ≠ 0`), all `w_k ≠ 0` and the `w_k` are
pairwise non-parallel, then `N(θ) = 0`. -/
theorem kernel_eq_bot_multi (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : NotResonantFor wb σ) (θ : (layered d wb).Param)
    (ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) :
    ((layered d wb).family σ {0}).kernel θ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  set R : Fin (d 2) → Rel ((layered d wb).Input → ℝ) (Fin (d 1)) := relOut θ ξ with hR
  have hK : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ σ z := fun z hz =>
    (hσ z (by simpa using hz)).differentiableAt
  have hφ : ∀ o, ∀ k, (R o).φ k ≠ 0 := fun o => relOut_phi_ne hd θ ξ o hw
  have hpar' : ∀ o, ∀ j k, j ≠ k → ∀ s : ℝ, (R o).φ j ≠ s • (R o).φ k :=
    fun o => relOut_par hd θ ξ o hpar
  have hrel : ∀ o, ∀ x, (R o).Good x → (R o).Phi σ x = 0 := fun o x hx =>
    relOut_Phi hd hK hξ o x fun k => by simpa using hx k
  choose oo hoo using ha
  -- `ω_k^⊥ = 0`, from an output with `a_{k,o} ≠ 0`
  have hψ : ∀ o, ∀ k, ∃ β : ℝ, (R o).ψ k = β • (R o).φ k := fun o k =>
    Rel.psi_eq_smul_of_ne hσ hnp (hpar' (oo k)) (hφ (oo k)) (hoo k) (hrel (oo k))
  -- for every output and neuron, the non-resonance equation
  have hres' : ∀ o k, ∃ β : ℝ, (R o).ψ k = β • (R o).φ k ∧ (R o).α k = 0 ∧
      (R o).a k * β = 0 ∧ (R o).a k * ((R o).γ k - β * (R o).c k) = 0 := by
    intro o k
    obtain ⟨β, hψk, q, hq⟩ := Rel.core_of_psi hσ (hpar' o) (hφ o) (hψ o) (hrel o) k
    have hΓ : wb ∨ (R o).a k * ((R o).γ k - β * (R o).c k) = 0 := by
      by_cases hwb : wb
      · exact Or.inl hwb
      · right
        have hnb : ¬ (layered d wb).biased ⟨1, k⟩ := fun h => hwb h.1
        simp only [hR, relOut, Graph.bias_of_not_biased _ hnb]
        ring
    obtain ⟨h1, h2, h3⟩ := hres ((R o).α k) ((R o).a k * β)
      ((R o).a k * ((R o).γ k - β * (R o).c k)) q hΓ
      fun z hz => by rw [← hq z hz]; simp only [Rel.g]; ring
    exact ⟨β, hψk, h1, h2, h3⟩
  have hk : ∀ k, (R (oo k)).ψ k = 0 ∧ (R (oo k)).γ k = 0 := by
    intro k
    obtain ⟨β, hψk, -, h2, h3⟩ := hres' (oo k) k
    have hβ : β = 0 := (mul_eq_zero.mp h2).resolve_left (hoo k)
    have hγ : (R (oo k)).γ k = 0 := by
      have := (mul_eq_zero.mp h3).resolve_left (hoo k)
      rw [hβ] at this; linarith
    exact ⟨by rw [hψk, hβ, zero_smul], hγ⟩
  have hα : ∀ o k, (R o).α k = 0 := fun o k => by
    obtain ⟨_, _, h1, _⟩ := hres' o k
    exact h1
  -- the output biases
  have hγ0 : ∀ o, (R o).γ0 = 0 := by
    intro o
    obtain ⟨x0, hx0k, hx0j⟩ := exists_generic (R o).φ (R o).c ⟨0, hd 1⟩ (hφ o _)
      (fun j hj => hpar' o j _ hj) 1
    have h := hrel o x0 (Rel.good_of_generic one_ne_zero hx0k hx0j)
    simp only [Rel.Phi, Rel.term] at h
    rw [Finset.sum_eq_zero fun k _ => by
      have e1 : (R o).ψ k = 0 := (hk k).1
      have e2 : (R o).γ k = 0 := (hk k).2
      rw [hα o k, e1, e2]; simp] at h
    linarith
  -- hence `ξ = 0`
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hav : (layered d wb).adj a v
    · obtain ⟨ℓ, i⟩ := a
      obtain ⟨ℓ', k⟩ := v
      have hadj := (layered.adj_iff (withBias := wb)).mp hav
      rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
      · have hℓ' : ℓ' = 1 := Fin.ext (by simp at hadj ⊢; omega)
        subst hℓ'
        have := LinearMap.congr_fun (hk k).1 (Pi.single (inp hd i) 1)
        simp only [hR, relOut, lin_single, LinearMap.zero_apply] at this
        exact this
      · have hℓ' : ℓ' = 2 := Fin.ext (by simp at hadj ⊢; omega)
        subst hℓ'
        exact hα k i
      · exfalso
        have := ℓ'.isLt
        simp at hadj
        omega
    · exact Graph.weight_of_not_adj _ hav
  · rw [Graph.bias_zero]
    obtain ⟨ℓ, k⟩ := v
    rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
    · refine Graph.bias_of_not_biased _ fun hb => ?_
      obtain ⟨a, ha'⟩ := hb.2
      simp at ha'
    · exact (hk k).2
    · exact hγ0 k

/-- **Theorem `app-s-thm:two` (i), with biases, kernel part, any number of outputs.** -/
theorem kernel_eq_bot_multi_withBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : ¬ Dilation.ResonantBiases σ) (θ : (layered d True).Param)
    (ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) :
    ((layered d True).family σ {0}).kernel θ = ⊥ :=
  kernel_eq_bot_multi hd hσ hnp (notResonantFor_true hres) θ ha hw hpar

/-- **Theorem `app-s-thm:two` (i), without biases, kernel part, any number of outputs.** -/
theorem kernel_eq_bot_multi_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : ¬ Dilation.Resonant σ) (θ : (layered d False).Param)
    (ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) :
    ((layered d False).family σ {0}).kernel θ = ⊥ :=
  kernel_eq_bot_multi hd hσ hnp (notResonantFor_false hres) θ ha hw hpar

/-! ### Generic parameters -/

/-- An analytic (polynomial) function of `θ` which vanishes outside of the parameters of
`app-s-thm:two` (i), for any number of outputs: `∏_k ‖a_k‖² ∏_k ‖w_k‖² ∏_{j ≠ k} minors`. -/
noncomputable def goodPolyMulti (θ : (layered d wb).Param) : ℝ :=
  (∏ k : Fin (d 1), ∑ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ^ 2)
    * (∏ k : Fin (d 1), ∑ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ^ 2)
    * ∏ p ∈ (Finset.univ : Finset (Fin (d 1))).offDiag, minors θ p.1 p.2

theorem analytic_goodPolyMulti : AnalyticOnNhd ℝ (goodPolyMulti (d := d) (wb := wb)) univ := by
  intro θ _
  unfold goodPolyMulti minors
  fun_prop

theorem hyp_of_goodPolyMulti {θ : (layered d wb).Param} (h : goodPolyMulti θ ≠ 0) :
    (∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0) ∧
    (∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) ∧
    (∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) := by
  simp only [goodPolyMulti, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun k => ?_, fun k => ?_, fun j k hjk s => ?_⟩
  · by_contra hne
    push Not at hne
    exact h1 k (Finset.mem_univ _) (Finset.sum_eq_zero fun o _ => by rw [hne o]; ring)
  · by_contra hne
    push Not at hne
    exact h2 k (Finset.mem_univ _) (Finset.sum_eq_zero fun i _ => by rw [hne i]; ring)
  · by_contra hne
    push Not at hne
    refine h3 (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩) ?_
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    simp only [hne i, hne i']
    ring

/-- With `d_0 ≥ 2`, `goodPolyMulti` is not identically zero. -/
theorem exists_goodPolyMulti_ne_zero (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) :
    ∃ θ : (layered d wb).Param, goodPolyMulti θ ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_goodPoly_ne_zero (wb := wb) hd h0
  obtain ⟨-, hw, hpar⟩ := hyp_of_goodPoly hd hθ
  refine ⟨θ, ?_⟩
  -- the factors in `w` are those of `goodPoly`; the factor in `a` is positive
  simp only [goodPoly, mul_ne_zero_iff] at hθ
  simp only [goodPolyMulti, mul_ne_zero_iff]
  refine ⟨⟨?_, hθ.1.2⟩, hθ.2⟩
  rw [Finset.prod_ne_zero_iff]
  intro k _
  have h1 := (Finset.prod_ne_zero_iff.mp hθ.1.1) k (Finset.mem_univ _)
  have hpos : 0 < ∑ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1)))
      (Finset.single_le_sum (fun o _ => sq_nonneg
      (Graph.weight θ ⟨1, k⟩ ⟨2, o⟩)) (Finset.mem_univ (⟨0, hd 2⟩ : Fin (d 2))))
  exact hpos.ne'

theorem dense_goodPolyMulti (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) :
    Dense {θ : (layered d wb).Param | goodPolyMulti θ ≠ 0} := by
  obtain ⟨θ0, hθ0⟩ := exists_goodPolyMulti_ne_zero (wb := wb) hd h0
  exact Family.dense_ne_zero_of_analytic analytic_goodPolyMulti hθ0

/-- **Theorem `app-s-thm:two` (i), law part, any number of outputs**: with `d_0 ≥ 2`, every
conservation law on a connected open set `U` is constant. -/
theorem eq_of_isLaw_multi (hd : ∀ ℓ, 0 < d ℓ) (h0 : 2 ≤ d 0) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : NotResonantFor wb σ) {U : Set (layered d wb).Param} {H : (layered d wb).Param → ℝ}
    (hH : ((layered d wb).family σ {0}).IsLaw U H) (hU : IsPreconnected U)
    {θ θ' : (layered d wb).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  refine hH.eq_of_kernel_eq_bot hU (S := {θ | goodPolyMulti θ ≠ 0}) ?_
    (fun θ hθS _ => ?_) hθ hθ'
  · rw [(dense_goodPolyMulti hd h0).closure_eq]; exact subset_univ _
  · obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPolyMulti hθS
    exact kernel_eq_bot_multi hd hσ hnp hres θ ha hw hpar

/-! ### Theorem `app-thm:known` (1), kernel part, any number of outputs -/

/-- **Theorem `app-thm:known` (1), without biases, kernel part, any number of outputs**:
architectures `(d_0, m, d_2)`, `σ` real-analytic and not a polynomial; `N(θ) = 0` where
`goodPolyMulti θ ≠ 0`, a dense set if `d_0 ≥ 2` (`dense_goodPolyMulti`). -/
theorem known_multi_withoutBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ AnalyticStatement.IsPoly σ)
    (θ : (layered d False).Param) (hθ : goodPolyMulti θ ≠ 0) :
    ((layered d False).family σ {0}).kernel θ = ⊥ := by
  obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPolyMulti hθ
  exact kernel_eq_bot_multi_withoutBiases hd (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP)) (fun h => hP ((Dilation.resonant_iff_isPoly hσ).mp h))
    θ ha hw hpar

/-- **Theorem `app-thm:known` (1), with biases, kernel part, any number of outputs**:
`σ` real-analytic and not of the form `p(z) + c e^{λ z}`. -/
theorem known_multi_withBiases (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ)
    (hE : ¬ ∃ (p : ℝ[X]) (c l : ℝ), σ = fun z => p.eval z + c * Real.exp (l * z))
    (θ : (layered d True).Param) (hθ : goodPolyMulti θ ≠ 0) :
    ((layered d True).family σ {0}).kernel θ = ⊥ := by
  have hP : ¬ AnalyticStatement.IsPoly σ := by
    rintro ⟨p, rfl⟩
    exact hE ⟨p, 0, 0, by simp⟩
  obtain ⟨ha, hw, hpar⟩ := hyp_of_goodPolyMulti hθ
  exact kernel_eq_bot_multi_withBiases hd (fun y _ => hσ y (mem_univ y))
    (Or.inl (not_polyOn_Ioi hσ hP)) (fun h => hE ((Dilation.resonantBiases_iff hσ).mp h))
    θ ha hw hpar

end TwoLayer

end ConservationLaws
