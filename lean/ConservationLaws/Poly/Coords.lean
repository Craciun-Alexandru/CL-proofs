/-
Coordinates on the parameters of the network `(1, d_1, …, d_{h+1})`: first weights `w`, first
biases `b` (present only with biases) and the tail parameter `ϑ`. The map `Φ` assembles a
parameter from them (`wt_Φ`, `btY_Φ`, `tP_Φ`) and is a left inverse of the coordinates
(`Φ_coords`).
-/
import ConservationLaws.Poly.Split

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolySplit

open Graph Graph.Bi Finset
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-- The index type of the first biases: empty without biases. -/
abbrev FB (d : Fin (h + 2) → ℕ) (wb : Prop) : Type := {i : Fin (dt d 0) // wb}

/-- The slow coordinates `y = (b, ϑ)`. -/
abbrev Yt (d : Fin (h + 2) → ℕ) (wb : Prop) : Type :=
  (FB d wb → ℝ) × (layered (dt d) wb).Param

/-- The first biases as a vector on all of `Fin d_1` (zero without biases). -/
noncomputable def bfull (b : FB d wb → ℝ) : Fin (dt d 0) → ℝ :=
  fun i => if hw : wb then b ⟨i, hw⟩ else 0

/-- The first biases, as coordinates. -/
noncomputable def btY (θ : (layered d wb).Param) : FB d wb → ℝ := fun r => bt θ r.1

theorem ι0_eq_iff {i j : Fin (dt d 0)} : ι d ⟨0, i⟩ = ι d ⟨0, j⟩ ↔ i = j := by
  constructor
  · intro e
    have := ι_injective e
    simpa using this
  · rintro rfl; rfl

theorem bt_eq_bfull (θ : (layered d wb).Param) : bt θ = bfull (btY θ) := by
  funext i
  unfold bfull btY
  split_ifs with hw
  · rfl
  · exact bias_of_not_biased θ fun hb => hw hb.1

theorem bias_extB_eq (η : (layered (dt d) wb).Param) (v : LayeredVertex d) :
    bias (extB (G := layered d wb) (ι d) η) v
      = if (layered d wb).biased v then ∑ v', if ι d v' = v then bias η v' else 0 else 0 := by
  rw [extB, bias_paramOf]
  split_ifs
  · exact Finset.sum_congr rfl fun v' _ => by congr 1
  · rfl

theorem bias_extB_ι (η : (layered (dt d) wb).Param) (u : LayeredVertex (dt d)) :
    bias (extB (G := layered d wb) (ι d) η) (ι d u)
      = if (layered d wb).biased (ι d u) then bias η u else 0 := by
  rw [bias_extB_eq]
  congr 1
  rw [Finset.sum_eq_single u (fun b _ hb => if_neg fun e => hb (ι_injective e)) (by simp)]
  simp

section coords

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)

/-- The unit vector of the first weight `w_i`. -/
noncomputable def eW (i : Fin (dt d 0)) : (layered d wb).Param :=
  paramOf (fun a v => if a = inp hd0 ∧ v = ι d ⟨0, i⟩ then 1 else 0) 0

/-- The unit vector of the first bias `b_i` (zero without biases). -/
noncomputable def eB (i : Fin (dt d 0)) : (layered d wb).Param :=
  paramOf 0 (fun v => if v = ι d ⟨0, i⟩ then 1 else 0)

/-- **The parameter with first weights `w`, first biases `b` and tail parameter `ϑ`.** -/
noncomputable def Φ (w : Fin (dt d 0) → ℝ) (y : Yt d wb) : (layered d wb).Param :=
  ∑ i, w i • eW hd0 i + ∑ r : FB d wb, y.1 r • eB r.1 + extB (G := layered d wb) (ι d) y.2

theorem weight_Φ (w : Fin (dt d 0) → ℝ) (y : Yt d wb) (a v : LayeredVertex d) :
    weight (Φ hd0 w y) a v = (∑ i, w i * (if (layered d wb).adj a v ∧ a = inp hd0
      ∧ v = ι d ⟨0, i⟩ then 1 else 0)) + weight (extB (G := layered d wb) (ι d) y.2) a v := by
  simp only [Φ, weight_add, weight_sum, weight_smul, eW, eB, weight_paramOf]
  simp only [Pi.zero_apply, ite_self, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : (layered d wb).adj a v <;> simp [ha]

theorem bias_Φ (w : Fin (dt d 0) → ℝ) (y : Yt d wb) (v : LayeredVertex d) :
    bias (Φ hd0 w y) v = (∑ r : FB d wb, y.1 r * (if (layered d wb).biased v ∧
      v = ι d ⟨0, r.1⟩ then 1 else 0)) + bias (extB (G := layered d wb) (ι d) y.2) v := by
  simp only [Φ, bias_add, bias_sum, bias_smul, eW, eB, bias_paramOf]
  simp only [Pi.zero_apply, ite_self, mul_zero, Finset.sum_const_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hb : (layered d wb).biased v <;> simp [hb]

theorem wt_Φ (w : Fin (dt d 0) → ℝ) (y : Yt d wb) : wt hd0 (Φ hd0 w y) = w := by
  funext i
  rw [wt, weight_Φ, weight_extB_of_notMem_left _ (fun hm => by
    have := mem_range_ι.mp hm; exact this rfl), add_zero]
  have hadj' : (layered d wb).adj (inp hd0) (ι d ⟨0, i⟩) := by simp [layered.adj_iff, inp, ι]
  rw [Finset.sum_eq_single i]
  · simp [hadj']
  · intro j _ hj
    rw [if_neg fun h' => hj (ι0_eq_iff.mp h'.2.2).symm, mul_zero]
  · simp

theorem btY_Φ (w : Fin (dt d 0) → ℝ) (y : Yt d wb) : btY (Φ hd0 w y) = y.1 := by
  funext r
  rw [btY, bt, bias_Φ, show (ι d ⟨0, r.1⟩ : LayeredVertex d) = ι d ⟨0, r.1⟩ from rfl,
    bias_extB_ι]
  have hb : (layered d wb).biased (ι d ⟨0, r.1⟩) := ⟨r.2, ⟨inp hd0, by simp [inp, ι]⟩⟩
  have h0 : bias y.2 ⟨0, r.1⟩ = 0 := bias_of_not_biased _ fun hb' => by
    obtain ⟨a, ha⟩ := hb'.2; simp at ha
  rw [if_pos hb, h0, add_zero, Finset.sum_eq_single r]
  · simp [hb]
  · intro r' _ hr
    rw [if_neg fun h' => hr (Subtype.ext (ι0_eq_iff.mp h'.2).symm), mul_zero]
  · simp

include hd in
theorem tP_Φ (w : Fin (dt d 0) → ℝ) (y : Yt d wb) : tP (Φ hd0 w y) = y.2 := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_tP, weight_Φ, weight_extB ι_injective hadj]
    rw [Finset.sum_eq_zero fun i _ => by
      rw [if_neg fun h' => by have := congrArg (fun v : LayeredVertex d => v.1) h'.2.1
                              simp [inp, ι] at this, mul_zero], zero_add]
  · unfold tP restrB
    rw [bias_paramOf]
    split_ifs with hb
    · have hv : v.1 ≠ 0 := fun e => by obtain ⟨a, ha⟩ := hb.2; rw [e] at ha; simp at ha
      rw [bias_Φ, bias_extB_ι, if_pos ((biased_ι_iff hd hv).mp hb)]
      rw [Finset.sum_eq_zero fun r _ => by
        rw [if_neg fun h' => hv (by
          have := congrArg (fun v : LayeredVertex d => v.1) h'.2
          exact Fin.succ_injective _ this), mul_zero], zero_add]
    · exact (bias_of_not_biased _ hb).symm

include hd in
/-- **`Φ` is a left inverse of the coordinates** `θ ↦ (w, b, ϑ)`. -/
theorem Φ_coords (θ : (layered d wb).Param) : Φ hd0 (wt hd0 θ) (btY θ, tP θ) = θ := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_Φ]
    by_cases ha0 : a.1 = 0
    · have hai := eq_inp hd0 ha0
      subst hai
      rw [weight_extB_of_notMem_left _ (fun hm => (mem_range_ι.mp hm) rfl), add_zero]
      by_cases hadj' : (layered d wb).adj (inp hd0) v
      · have hv1 : v.1 = (0 : Fin (h + 1)).succ := by
          apply Fin.ext; have : (0 : ℕ) + 1 = v.1.val := hadj'; simp [← this]
        obtain ⟨i, rfl⟩ := eq_ι0 hv1
        rw [Finset.sum_eq_single i]
        · simp [hadj', wt]
        · intro j _ hj
          rw [if_neg fun h' => hj (ι0_eq_iff.mp h'.2.2).symm, mul_zero]
        · simp
      · rw [weight_of_not_adj θ hadj']
        exact Finset.sum_eq_zero fun i _ => by rw [if_neg fun h' => hadj' h'.1, mul_zero]
    · obtain ⟨a', rfl⟩ := mem_range_ι.mpr ha0
      rw [Finset.sum_eq_zero fun i _ => by
        rw [if_neg fun h' => ha0 (by rw [h'.2.1]; rfl), mul_zero], zero_add]
      by_cases hv0 : v.1 = 0
      · rw [weight_extB_of_notMem_right _ _ (fun hm => (mem_range_ι.mp hm) hv0),
          weight_of_not_adj θ (fun ha => by
            have : (ι d a').1.val + 1 = v.1.val := ha
            rw [hv0] at this; simp at this)]
      · obtain ⟨v', rfl⟩ := mem_range_ι.mpr hv0
        rw [weight_extB ι_injective hadj, weight_tP]
  · rw [bias_Φ]
    by_cases hv0 : v.1 = 0
    · have hnb : ¬ (layered d wb).biased v := fun hb => by
        obtain ⟨a, ha⟩ := hb.2; rw [hv0] at ha; simp at ha
      rw [bias_of_not_biased θ hnb, bias_extB_eq, if_neg hnb]
      simp [hnb]
    obtain ⟨u, rfl⟩ := mem_range_ι.mpr hv0
    rw [bias_extB_ι]
    by_cases hu : u.1 = 0
    · obtain ⟨ℓ, k⟩ := u
      simp only at hu
      subst hu
      have h0 : bias (tP θ) ⟨0, k⟩ = 0 := bias_of_not_biased _ fun hb' => by
        obtain ⟨a, ha⟩ := hb'.2; simp at ha
      rw [h0, ite_self, add_zero]
      by_cases hw : wb
      · have hb : (layered d wb).biased (ι d ⟨0, k⟩) := ⟨hw, ⟨inp hd0, by simp [inp, ι]⟩⟩
        rw [Finset.sum_eq_single ⟨k, hw⟩]
        · simp [hb, btY, bt]
        · intro r _ hr
          rw [if_neg fun h' => hr (Subtype.ext (ι0_eq_iff.mp h'.2).symm), mul_zero]
        · simp
      · have : IsEmpty (FB d wb) := ⟨fun r => hw r.2⟩
        rw [Finset.univ_eq_empty, Finset.sum_empty]
        exact (bias_of_not_biased θ fun hb => hw hb.1).symm
    · rw [Finset.sum_eq_zero fun r _ => by
        rw [if_neg fun h' => hu (by
          have := congrArg (fun v : LayeredVertex d => v.1) h'.2
          exact Fin.succ_injective _ this), mul_zero], zero_add, bias_tP hd θ hu]
      split_ifs with hb
      · rfl
      · exact (bias_of_not_biased θ hb).symm

end coords

end PolySplit

end ConservationLaws
