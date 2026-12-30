/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.Step
import ConservationLaws.Poly.Base
import ConservationLaws.Poly.Diagonal

/-!
# Networks with one hidden layer, without biases (blueprint `polynomial-rest`, §1)

The architecture `(1, m, 1)` without biases computes `f(x) = ∑_i W_i σ(w_i x)`. In the
coordinates `p_i = (w_i, W_i) ∈ ℝ²` (`πL`) the field at the input `s` is the diagonal of the
one-neuron field `Z_s(w, W) = (s W σ'(s w), σ(s w))` (`Zs`, `rel`). Hence full rank of the network
follows from full rank of the diagonal system at one point (`fullRank_of_diag`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyDepthTwo

open PolySplit PolyNet PolyRead Graph Finset Module Polynomial Diagonal
open scoped Classical ContDiff

variable {d : Fin (1 + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)

/-- The output weights `W_i` of the one-layer tail. -/
noncomputable def WoutL : (layered (dt d) False).Param →L[ℝ] (Fin (dt d 0) → ℝ) :=
  ContinuousLinearMap.pi fun i => weightL (G := layered (dt d) False) ⟨0, i⟩ (oT hd)

/-- The coordinates `θ ↦ ((w_i, W_i))_i`. -/
noncomputable def πL : (layered d False).Param →L[ℝ] (Fin (dt d 0) → Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj i).comp (wtL hd0),
      (ContinuousLinearMap.proj i).comp ((WoutL hd).comp tPL)]

theorem πL_apply (θ : (layered d False).Param) (i : Fin (dt d 0)) :
    πL hd hd0 θ i = ![wt hd0 θ i, weight (tP θ) ⟨0, i⟩ (oT hd)] := by
  funext j
  fin_cases j
  · rfl
  · simp [πL, WoutL, tPL_apply]

/-- The one-neuron field at the input `s`: `Z_s(w, W) = (s W σ'(s w), σ(s w))`. -/
noncomputable def Zs (σ : ℝ → ℝ) (s : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![s * q 1 * deriv σ (s * q 0), σ (s * q 0)]

theorem contDiff_Zs (P : ℝ[X]) (s : ℝ) : ContDiff ℝ ∞ (Zs (σP P) s) := by
  have hd' : deriv (σP P) = fun z => (derivative P).eval z := funext fun z => Polynomial.deriv P
  have h0 : ContDiff ℝ ∞ fun q : Fin 2 → ℝ => s * q 0 :=
    contDiff_const.mul (contDiff_pi.1 contDiff_id 0)
  have h1 : ContDiff ℝ ∞ fun q : Fin 2 → ℝ => q 1 := contDiff_pi.1 contDiff_id 1
  refine contDiff_pi.2 fun j => ?_
  fin_cases j
  · simp only [Zs, hd', Fin.zero_eta, Matrix.cons_val_zero]
    exact (contDiff_const.mul h1).mul (((analyticOnNhd_poly (derivative P)).contDiff).comp h0)
  · simp only [Zs, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ((analyticOnNhd_poly P).contDiff).comp h0

/-- `G_i = W_i` for the one-layer tail. -/
theorem Gi_one (σ : ℝ → ℝ) (ϑ : (layered (dt d) False).Param)
    (xt : (layered (dt d) False).Input → ℝ) (i : Fin (dt d 0)) :
    Gi hd σ ϑ xt i = weight ϑ ⟨0, i⟩ (oT hd) := by
  unfold Gi
  rw [Finset.sum_eq_single (oT hd)]
  · rw [back_self, mul_one]
  · intro t _ ht
    by_cases ha : (layered (dt d) False).adj ⟨0, i⟩ t
    · have h1 : t.1.val = 1 := (PolyBase.layer_one_of_adj ha).2
      have hb := PolyBase.back_out (e := dt d) (wb := False) σ ϑ xt (outT hd one_pos) h1
      rw [show ((outT hd one_pos : (layered (dt d) False).Output) : LayeredVertex (dt d))
        = oT hd from rfl, if_neg ht] at hb
      rw [hb, mul_zero]
    · rw [weight_of_not_adj _ ha, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (hdl : d (Fin.last 2) = 1)

include hdl in
/-- **The network field in the coordinates `(w_i, W_i)`** is the diagonal of the one-neuron
field. -/
theorem rel (P : ℝ[X]) (k : ((layered d False).Input → ℝ) × (layered d False).Output)
    (θ : (layered d False).Param) :
    πL hd hd0 (((layered d False).family (σP P) ∅).gens k θ)
      = Diagonal.diag (dt d 0) (Zs (σP P) (k.1 (PolyStep.inpI hd hd0))) (πL hd hd0 θ) := by
  obtain ⟨x, o⟩ := k
  have key : ((layered d False).family (σP P) ∅).gens (x, o) θ
      = F hd one_pos (σP P) θ (x (PolyStep.inpI hd hd0)) := by
    show ((layered d False).family (σP P) ∅).field θ x o = _
    rw [PolyStep.outF_eq hd one_pos hdl o]
    conv_lhs => rw [PolyStep.x_eq hd hd0 x]
    rfl
  rw [key]
  set s := x (PolyStep.inpI hd hd0)
  have hb : ∀ i, bt θ i = 0 := fun i => by rw [bt_eq_bfull]; simp [bfull]
  funext i j
  simp only [Diagonal.diag, πL_apply, Zs]
  fin_cases j
  · simp only [F, Fin.zero_eta, Matrix.cons_val_zero]
    rw [wt_field hd hd0 one_pos (Polynomial.differentiable P)]
    simp only [gf, u1, hb, add_zero, Gi_one hd, Zs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [mul_comm (wt hd0 θ i) s]
    ring
  · simp only [F, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Zs]
    rw [tP_field hd hd0 one_pos (Polynomial.differentiable P), tfield,
      Graph.weight_field (Polynomial.differentiable P),
      if_pos (show (layered (dt d) False).adj ⟨0, i⟩ (oT hd) from by
        show (0 : ℕ) + 1 = (Fin.last 1 : ℕ); simp)]
    rw [show ((outT hd one_pos : (layered (dt d) False).Output) : LayeredVertex (dt d))
      = oT hd from rfl, back_self, one_mul,
      Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hd) _).mpr rfl), tin_apply]
    simp only [u1, hb, add_zero, Matrix.cons_val_zero]
    rw [mul_comm]

include hdl in
theorem πL_injective : Function.Injective (πL hd hd0) := by
  intro θ ξ h
  apply ρ0_injective hd0 hd
  rw [ρ0_apply, ρ0_apply]
  have hw : wt hd0 θ = wt hd0 ξ := funext fun i => by
    have := congrFun (congrFun h i) 0
    simpa [πL_apply] using this
  refine Prod.ext hw (Prod.ext (funext fun r => r.2.elim) ?_)
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · by_cases ha : (layered (dt d) False).adj a v
    · obtain ⟨ha0, hv1⟩ := PolyBase.layer_one_of_adj ha
      have hv : v = oT hd := by
        refine vx_ext (Fin.ext (by simp [oT, hv1])) ?_
        have hk := v.2.isLt
        have e : dt d v.1 = 1 := by
          have : v.1 = Fin.last 1 := Fin.ext (by simp [hv1])
          rw [this]; simp only [dt, Fin.succ_last]; exact hdl
        show (v.2 : ℕ) = 0
        omega
      subst hv
      obtain ⟨⟨ℓ, hℓ⟩, k⟩ := a
      simp only at ha0
      subst ha0
      have := congrFun (congrFun h k) 1
      simpa [πL_apply] using this
    · rw [weight_of_not_adj _ ha, weight_of_not_adj _ ha]
  · have hnb : ¬ (layered (dt d) False).biased v := fun hb => hb.1
    rw [bias_of_not_biased _ hnb, bias_of_not_biased _ hnb]

include hd hd0 hdl in
/-- **Full rank from the diagonal system**: if the diagonal of the one-neuron fields `Z_s` has full
rank at the point `p_i = (w_i, 0)`, the network `(1, m, 1)` without biases has full Lie rank. -/
theorem fullRank_of_diag (P : ℝ[X]) (w : Fin (dt d 0) → ℝ)
    (htop : lieEval (fun s : ℝ => Diagonal.diag (dt d 0) (Zs (σP P) s)) (fun i => ![w i, 0]) = ⊤) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (σP P) ∅).lieRank θ = finrank ℝ (layered d False).Param := by
  set θ : (layered d False).Param := Φ hd0 w (0, 0) with hθ
  refine ⟨θ, ?_⟩
  have hπθ : πL hd hd0 θ = fun i => ![w i, 0] := by
    funext i
    rw [πL_apply, hθ, wt_Φ, tP_Φ hd hd0]
    simp
  have hB : ∀ k, ContDiff ℝ ∞ (((layered d False).family (σP P) ∅).gens k) := fun k =>
    (layered d False).contDiff_field (analyticOnNhd_poly P) k.1 k.2
  have hB' : ∀ k : ((layered d False).Input → ℝ) × (layered d False).Output,
      ContDiff ℝ ∞ (Diagonal.diag (dt d 0) (Zs (σP P) (k.1 (PolyStep.inpI hd hd0)))) :=
    fun k => contDiff_diag (contDiff_Zs P _)
  have hmap := map_lieEval_of_related (πL hd hd0) 0 hB hB' (fun k p => by
    rw [add_zero]; exact rel hd hd0 hdl P k p) θ
  rw [add_zero, hπθ] at hmap
  have hmono : lieEval (fun s : ℝ => Diagonal.diag (dt d 0) (Zs (σP P) s)) (fun i => ![w i, 0])
      ≤ lieEval (fun k : ((layered d False).Input → ℝ) × (layered d False).Output =>
        Diagonal.diag (dt d 0) (Zs (σP P) (k.1 (PolyStep.inpI hd hd0)))) (fun i => ![w i, 0]) :=
    lieEval_mono (fun s => by
      have hx : PolySplit.xs (d := d) (wb := False) s (PolyStep.inpI hd hd0) = s := rfl
      have h := LieSpan.gen (B := fun k : ((layered d False).Input → ℝ) × (layered d False).Output =>
        Diagonal.diag (dt d 0) (Zs (σP P) (k.1 (PolyStep.inpI hd hd0))))
        (PolySplit.xs (d := d) (wb := False) s, outF (d := d) (wb := False) hd one_pos)
      simp only [hx] at h
      exact h) _
  rw [htop, ← hmap, top_le_iff] at hmono
  rw [Family.lieRank_eq]
  unfold lieDim
  refine le_antisymm (Submodule.finrank_le _) ?_
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := (πL hd hd0).toLinearMap)
    (by exact πL_injective hd hd0 hdl)
  have h2 := Submodule.finrank_map_le (πL hd hd0).toLinearMap
    (lieEval ((layered d False).family (σP P) ∅).gens θ)
  rw [hmono, finrank_top] at h2
  exact h1.trans h2

end PolyDepthTwo

end ConservationLaws
