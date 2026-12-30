/-
**Theorem `app-thm:two-count`** (sections/appendix/g-other.tex), kernel part, for any number of
outputs: the two-layer network `layered d wb` with `d = (d_0, m, d_2)` and `σ = c_± |z - z₀|^r`
of class (P), not a polynomial: `N(θ) = span {ζ_1(θ), …, ζ_m(θ)}` whenever every `a_k ∈ ℝ^{d_2}`
is nonzero, all `w_k ≠ 0` and the affine functions `⟨w_k, x⟩ + b_k - z₀` are pairwise
non-proportional. This is the paper's statement (the paper has `a_k ∈ ℝ^n`).

The proof is the paper's, output by output: the relation `app-eq:two-rel` holds for each output
`o` with the same `v̇_k` and with `ȧ_{k,o}`, `a_{k,o}`, `ḃ_{0,o}`. For a neuron `k` an output
with `a_{k,o} ≠ 0` gives `v̇_k = t_k v_k` (`TwoCount.claim_of_ne`); for every other output the
step `P = 0` (`TwoCount.step_gen`, which allows `a_{k,o} = 0`) gives `ȧ_{k,o} = -r t_k a_{k,o}`.

* `TwoCount.relzOut`, `relzOut_Phi`: the relation for the output `o`.
* `TwoCount.kernel_eq_zetaSpan_multi`: the theorem, cases (a) (`wb`) and (b) (`¬ wb`, `z₀ = 0`).
-/
import ConservationLaws.TwoCount.Main
import ConservationLaws.TwoLayer.Multi

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoCount

open scoped Classical
open Finset Polynomial Set TwoLayer

variable {d : Fin 3 → ℕ} {wb : Prop} {cp cm r z0 : ℝ}

/-- The relation `app-eq:two-rel` of a variation `ξ` at `θ` for the output `o`, with
`v_k = ⟨w_k, x⟩ + b_k - z₀`. -/
noncomputable def relzOut (z0 : ℝ) (θ ξ : (layered d wb).Param) (o : Fin (d 2)) :
    TwoLayer.Rel ((layered d wb).Input → ℝ) (Fin (d 1)) :=
  { relOut θ ξ o with c := fun k => Graph.bias θ ⟨1, k⟩ - z0 }

/-- **The relation `app-eq:two-rel` for the output `o`** holds off the hyperplanes for every
`ξ ∈ N(θ)`. -/
theorem relzOut_Phi (hd : ∀ ℓ, 0 < d ℓ) (hr0 : 0 < r) {θ ξ : (layered d wb).Param}
    (hξ : ξ ∈ ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ) (o : Fin (d 2))
    (x : (layered d wb).Input → ℝ) (hx : (relzOut z0 θ ξ o).Good x) :
    (relzOut z0 θ ξ o).Phi (sP cp cm r) x = 0 := by
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz
  have h0 := relOut_Phi hd hK hξ o x fun k h => by
    apply hx k
    simp only [relzOut, relOut, Set.mem_singleton_iff] at h ⊢
    linarith
  rw [← h0]
  simp only [Rel.Phi, Rel.term, relzOut, relOut]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [deriv_powerAbout, powerAbout_eq_sP]
  simp only [add_sub_assoc]

/-- **Theorem `app-thm:two-count`, kernel part, any number of outputs.** Two-layer network
`(d_0, m, d_2)` with `σ = c_± |z - z₀|^r` (`powerAbout cp cm z₀ r`, `r > 0`) of class (P) and not
a polynomial. Case (a): with biases (`wb`); case (b): without biases and `z₀ = 0`. If every
`a_k ∈ ℝ^{d_2}` is nonzero, all `w_k ≠ 0` and the affine functions `⟨w_k, x⟩ + b_k - z₀` are
pairwise non-proportional, then `N(θ) = span {ζ_1(θ), …, ζ_m(θ)}`. -/
theorem kernel_eq_zetaSpan_multi (hd : ∀ ℓ, 0 < d ℓ) (hr0 : 0 < r)
    (hcls : ClassPNonPoly cp cm r) (hbias : wb ∨ z0 = 0) (θ : (layered d wb).Param)
    (ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      (∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) ∨
        Graph.bias θ ⟨1, j⟩ - z0 ≠ s * (Graph.bias θ ⟨1, k⟩ - z0)) :
    ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ =
      layered.zetaSpan 1 (-z0) r θ := by
  have hhid : ∀ k : Fin (d 1), (layered d wb).IsHidden ⟨1, k⟩ := fun k =>
    (layered.isHidden_iff hd _).mpr ⟨by simp, by simp⟩
  apply le_antisymm
  swap
  · refine Submodule.span_le.mpr ?_
    rintro ξ ⟨v, hv, rfl⟩
    refine Graph.zeta_mem_kernel (propertyH_powerAbout cp cm z0 hr0)
      (fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz) hv ?_ θ
    rcases hbias with hwb | hz
    · left
      have := (layered.isHidden_iff hd v).mp hv
      exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    · right; simp [hz]
  intro ξ hξ
  set R : Fin (d 2) → TwoLayer.Rel ((layered d wb).Input → ℝ) (Fin (d 1)) :=
    relzOut z0 θ ξ with hR
  have hφ : ∀ o, ∀ k, (R o).φ k ≠ 0 := fun o => relOut_phi_ne hd θ ξ o hw
  have hpar' : ∀ o, ∀ j k, j ≠ k → ∀ s : ℝ, (R o).φ j ≠ s • (R o).φ k ∨
      (R o).c j ≠ s * (R o).c k := by
    intro o j k hjk s
    rcases hpar j k hjk s with hi | hc
    · left
      intro h
      obtain ⟨i, hi⟩ := hi
      have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
      simp only [hR, relzOut, relOut, lin_single, LinearMap.smul_apply, smul_eq_mul] at this
      exact hi this
    · right
      simpa [hR, relzOut] using hc
  have hrel : ∀ o, ∀ x, (R o).Good x → (R o).Phi (sP cp cm r) x = 0 :=
    fun o => relzOut_Phi hd hr0 hξ o
  choose oo hoo using ha
  -- the claim, from an output with `a_{k,o} ≠ 0`
  have hcl : ∀ k, ∃ t : ℝ, (R (oo k)).ψ k = t • (R (oo k)).φ k ∧
      (R (oo k)).γ k = t * (R (oo k)).c k :=
    fun k => by
      obtain ⟨t, h1, h2, -⟩ := claim_of_ne hr0 hcls (hφ (oo k)) (hpar' (oo k)) (hrel (oo k))
        (k := k) (hoo k)
      exact ⟨t, h1, h2⟩
  choose t ht using hcl
  -- `ȧ_{k,o} = -r t_k a_{k,o}` for every output
  have hα : ∀ o k, (R o).α k = -(r * t k * (R o).a k) := by
    intro o k
    obtain ⟨x, hxk, hx⟩ := exists_generic_aff (R o).φ (R o).c k (hφ o k)
      fun j hj => hpar' o j k hj
    obtain ⟨e, he⟩ := exists_eq_one (hφ o k)
    have h2 := (step_gen hr0 hcls (hrel o) hxk hx he).2
    have hψe : (R o).ψ k e = t k := by
      have e1 : (R o).ψ k = t k • (R o).φ k := (ht k).1
      rw [e1, LinearMap.smul_apply, he, smul_eq_mul, mul_one]
    rw [h2, hψe]
  have htt : ∀ o k, ∃ s : ℝ, (R o).ψ k = s • (R o).φ k ∧ (R o).γ k = s * (R o).c k ∧
      (R o).α k = -(r * s * (R o).a k) := fun o k => ⟨t k, (ht k).1, (ht k).2, hα o k⟩
  have hγ0 : ∀ o, (R o).γ0 = 0 := fun o =>
    gamma0_eq_zero (hφ o) (hpar' o) (hrel o) ⟨0, hd 1⟩ (htt o)
  -- the components
  have hW : ∀ a v, Graph.weight (∑ k, t k • Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) a v
      = ∑ k, t k * Graph.weight (Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) a v := fun a v => by
    rw [← Graph.weightL_apply, map_sum]
    simp
  have hB : ∀ v, Graph.bias (∑ k, t k • Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) v
      = ∑ k, t k * Graph.bias (Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) v := fun v => by
    rw [← Graph.biasL_apply, map_sum]
    simp
  have hsum : ξ = ∑ k, t k • Graph.zeta 1 (-z0) r ⟨1, k⟩ θ := by
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · rw [hW]
      by_cases hav : (layered d wb).adj a v
      · obtain ⟨ℓ, i⟩ := a
        obtain ⟨ℓ', k⟩ := v
        have hadj := (layered.adj_iff (withBias := wb)).mp hav
        rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
        · have hℓ' : ℓ' = 1 := Fin.ext (by simp at hadj ⊢; omega)
          subst hℓ'
          simp only [Graph.weight_zeta]
          simp
          have := LinearMap.congr_fun (ht k).1 (Pi.single (inp hd i) 1)
          simp only [hR, relzOut, relOut, lin_single, LinearMap.smul_apply,
            smul_eq_mul] at this
          exact this
        · have hℓ' : ℓ' = 2 := Fin.ext (by simp at hadj ⊢; omega)
          subst hℓ'
          simp only [Graph.weight_zeta]
          simp
          have := hα k i
          simp only [hR, relzOut, relOut] at this
          rw [this]
          ring
        · exfalso
          have := ℓ'.isLt
          simp at hadj
          omega
      · simp only [Graph.weight_of_not_adj _ hav, mul_zero, Finset.sum_const_zero]
    · rw [hB]
      obtain ⟨ℓ, k⟩ := v
      rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
      · have hnb : ¬ (layered d wb).biased ⟨0, k⟩ := fun hb => by
          obtain ⟨a, ha'⟩ := hb.2
          simp at ha'
        simp only [Graph.bias_of_not_biased _ hnb, mul_zero, Finset.sum_const_zero]
      · simp only [Graph.bias_zeta]
        simp
        by_cases hb : (layered d wb).biased ⟨1, k⟩
        · rw [if_pos hb]
          have := (ht k).2
          simp only [hR, relzOut, relOut] at this
          rw [this]
          ring
        · rw [if_neg hb, Graph.bias_of_not_biased _ hb]
      · simp only [Graph.bias_zeta]
        simp
        have := hγ0 k
        simp only [hR, relzOut, relOut] at this
        exact this
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, k⟩, hhid k, rfl⟩)

end TwoCount

end ConservationLaws
