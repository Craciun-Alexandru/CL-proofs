/-
**Theorem `app-thm:two-count`** (sections/appendix/g-other.tex), kernel part, on the two-layer
network `layered d wb` with `d = (d_0, m, 1)` and `σ = c_± |z - z₀|^r` of class (P), not a
polynomial: `N(θ) = span {ζ_1(θ), …, ζ_m(θ)}`.

* `TwoCount.relz`: the relation `app-eq:two-rel` with `v_k = ⟨w_k, x⟩ + b_k - z₀` and
  `s(v) = σ(z₀ + v)`; `TwoCount.relz_Phi`: it holds off the hyperplanes for `ξ ∈ N(θ)`.
* `TwoCount.kernel_eq_zetaSpan`: the theorem, cases (a) (`wb`) and (b) (`¬ wb`, `z₀ = 0`).
-/
import ConservationLaws.TwoCount.Claim
import ConservationLaws.TwoLayer.Kernel
import ConservationLaws.Peel

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoCount

open scoped Classical
open Finset Polynomial Set TwoLayer

variable {d : Fin 3 → ℕ} {wb : Prop} {cp cm r z0 : ℝ}

theorem powerAbout_eq_sP : powerAbout cp cm z0 r = fun y => sP cp cm r (y - z0) := by
  funext y
  simp only [sP, powerAbout, sub_nonneg, sub_zero, zero_sub, neg_sub]

theorem deriv_powerAbout (y : ℝ) :
    deriv (powerAbout cp cm z0 r) y = deriv (sP cp cm r) (y - z0) := by
  rw [powerAbout_eq_sP, deriv_comp_sub_const]

/-- The relation `app-eq:two-rel` of a variation `ξ` at `θ`, with `v_k = ⟨w_k, x⟩ + b_k - z₀`. -/
noncomputable def relz (hd : ∀ ℓ, 0 < d ℓ) (z0 : ℝ) (θ ξ : (layered d wb).Param) :
    TwoLayer.Rel ((layered d wb).Input → ℝ) (Fin (d 1)) :=
  { rel hd θ ξ with c := fun k => Graph.bias θ ⟨1, k⟩ - z0 }

/-- **The relation `app-eq:two-rel`** holds off the hyperplanes for every `ξ ∈ N(θ)`. -/
theorem relz_Phi (hd : ∀ ℓ, 0 < d ℓ) (hr0 : 0 < r) {θ ξ : (layered d wb).Param}
    (hξ : ξ ∈ ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ)
    (x : (layered d wb).Input → ℝ) (hx : (relz hd z0 θ ξ).Good x) :
    (relz hd z0 θ ξ).Phi (sP cp cm r) x = 0 := by
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz
  have hadm : x ∈ (layered d wb).admissible (powerAbout cp cm z0 r) {z0} θ := by
    intro v hv
    obtain ⟨ℓ, k⟩ := v
    have h1 := (layered.isHidden_iff hd _).mp hv
    have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
    subst hℓ
    rw [pre_one hd, Set.mem_singleton_iff]
    intro h
    apply hx k
    simp only [relz, rel]
    linarith
  have hout : (layered d wb).IsOutput (outV hd) :=
    (layered.isOutput_iff hd (by norm_num) _).mpr rfl
  have h0 : (layered d wb).dpre (powerAbout cp cm z0 r) θ x ξ (outV hd) = 0 :=
    (Family.mem_kernel_iff_fderiv _).mp hξ x hadm ⟨outV hd, hout⟩
  rw [Graph.dpre_eq_of_admissible hK hadm, sum_hidden hd] at h0
  rw [← h0]
  simp only [Rel.Phi, Rel.term, relz, rel]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered d wb).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [if_neg hnin, Graph.act_of_not_isInput _ θ x hnin, pre_one hd, dpre_one hd,
    deriv_powerAbout, powerAbout_eq_sP]
  simp only [add_sub_assoc]
  ring

/-- **Theorem `app-thm:two-count`, kernel part.** Two-layer network `(d_0, m, 1)` with
`σ = c_± |z - z₀|^r` (`powerAbout cp cm z₀ r`, `r > 0`) of class (P) and not a polynomial.
Case (a): with biases (`wb`); case (b): without biases and `z₀ = 0`. If all `a_k ≠ 0`, all
`w_k ≠ 0` and the affine functions `⟨w_k, x⟩ + b_k - z₀` are pairwise non-proportional, then
`N(θ) = span {ζ_1(θ), …, ζ_m(θ)}`, with `ζ_k = ζ(1, -z₀, r)` at the hidden neuron `k`. -/
theorem kernel_eq_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (hr0 : 0 < r)
    (hcls : ClassPNonPoly cp cm r) (hbias : wb ∨ z0 = 0) (θ : (layered d wb).Param)
    (ha : ∀ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd) ≠ 0)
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
  set R := relz hd z0 θ ξ with hR
  have hφ : ∀ k, R.φ k ≠ 0 := by
    intro k h
    obtain ⟨i, hi⟩ := hw k
    have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
    simp only [hR, relz, rel, lin_single, LinearMap.zero_apply] at this
    exact hi this
  have hpar' : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k ∨ R.c j ≠ s * R.c k := by
    intro j k hjk s
    rcases hpar j k hjk s with ⟨i, hi⟩ | hc
    · left
      intro h
      have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
      simp only [hR, relz, rel, lin_single, LinearMap.smul_apply, smul_eq_mul] at this
      exact hi this
    · right
      simpa [hR, relz] using hc
  have ha' : ∀ k, R.a k ≠ 0 := ha
  have hrel := relz_Phi hd hr0 hξ
  choose t ht using fun k => claim hr0 hcls hφ ha' hpar' hrel k
  have hγ0 : R.γ0 = 0 := gamma0_eq_zero hφ hpar' hrel ⟨0, hd 1⟩ fun k => ⟨t k, ht k⟩
  -- the components
  have hW : ∀ a v, Graph.weight (∑ k, t k • Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) a v
      = ∑ k, t k * Graph.weight (Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) a v := fun a v => by
    rw [← Graph.weightL_apply, map_sum]
    simp
  have hB : ∀ v, Graph.bias (∑ k, t k • Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) v
      = ∑ k, t k * Graph.bias (Graph.zeta 1 (-z0) r ⟨1, k⟩ θ) v := fun v => by
    rw [← Graph.biasL_apply, map_sum]
    simp
  have hvout : ∀ k : Fin (d 2), (⟨2, k⟩ : LayeredVertex d) = outV hd := fun k => by
    simp only [outV]
    congr
    ext
    have := k.isLt
    omega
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
          simp only [hR, relz, rel, lin_single, LinearMap.smul_apply, smul_eq_mul] at this
          exact this
        · have hℓ' : ℓ' = 2 := Fin.ext (by simp at hadj ⊢; omega)
          subst hℓ'
          rw [hvout k]
          simp only [Graph.weight_zeta]
          simp [outV]
          have := (ht i).2.2
          simp only [hR, relz, rel, outV] at this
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
          have := (ht k).2.1
          simp only [hR, relz, rel] at this
          rw [this]
          ring
        · rw [if_neg hb, Graph.bias_of_not_biased _ hb]
      · rw [hvout k]
        simp only [Graph.bias_zeta]
        simp [outV]
        exact hγ0
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, k⟩, hhid k, rfl⟩)

end TwoCount

end ConservationLaws
