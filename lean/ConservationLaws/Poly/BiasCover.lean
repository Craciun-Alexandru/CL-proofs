/-
The fields `app-bias-eq:Y` for `σ = a z^n + c` (Appendix E, Section `app-bias-sec`, proof of
Theorem `app-bias-thm`, the case `c ≠ 0`), in the coordinates `σ_i = τ_i + n c ⟨w_i, b_2⟩`.

* `fderiv_sCoord_Yf`: the coordinate change `PolyBias.sCoord` carries the fields `Yf` to the
  fields `Ys`, which do not involve `b` (the computation of `τ̇_i` in the paper, with
  `⟨w_i, ∇_{w_i} G⟩ = A_i ∂_{A_i} G` and `∂_{A_i} G = ⟨w_i, ∇_{b_2} G⟩`).
* `Ys_single`: the fields with `A = x e_i` move only `σ_i` and the parameters of the scalar
  sub-network `F'` through the input `i`; they are the fields `Ss` of `F'` (the fields
  `app-bias-eq:s` in the coordinate `σ_i`), extended by zero.
* `lieEval_Ys_eq_top`: if the fields `Ss` generate the full rank at the points of all these
  sub-networks, the fields `Ys` generate the full rank ("the values of the Lie algebra contain
  `∂_{w_i}` and `∂_{τ_i}` for every `i`, and modulo these the directions of `y'`").
-/
import ConservationLaws.Poly.BiasCoords

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set
open scoped Classical ContDiff RealInnerProductSpace

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section ys

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (P : ℝ[X]) (hwb : wb)

/-- `⟨w_i, ∇_{w_i} G(A)⟩ = A_i ∂_{A_i} G(A)`. -/
theorem wdot_field (ϑ : (layered (dt d) wb).Param) (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) :
    wdot ϑ (((layered (dt d) wb).family (σP P) ∅).field ϑ (tin A) (outT hd hh)) i
      = A i * Gi hd (σP P) ϑ (tin A) i := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  unfold wdot Gi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Graph.weight_field hσ]
  by_cases ha : (layered (dt d) wb).adj ⟨0, i⟩ t
  · rw [ite_eq_left ha, Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hd) _).mpr rfl),
      tin_apply]
    simp only [outT]
    ring
  · rw [weight_of_not_adj _ ha, zero_mul, zero_mul, mul_zero]

include hwb in
/-- `⟨w_i, ∇_{b_2} G(A)⟩ = ∂_{A_i} G(A)`. -/
theorem wbias_field (ϑ : (layered (dt d) wb).Param) (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) :
    wbias ϑ (((layered (dt d) wb).family (σP P) ∅).field ϑ (tin A) (outT hd hh)) i
      = Gi hd (σP P) ϑ (tin A) i :=
  (Gi_eq_sum_bias hd hh hwb (Polynomial.differentiable P) ϑ A i).symm

include hwb in
/-- **The coordinate change carries `app-bias-eq:Y` to the fields `Ys`** (the computation of
`τ̇_i` in the proof of Theorem `app-bias-thm`), at a point where `ψ_i(b_i) b_i = 1`. -/
theorem fderiv_sCoord_Yf (c : ℝ) {ψ : Fin (dt d 0) → ℝ → ℝ} (y : Yt d wb)
    (hψ : ∀ i, ψ i (y.1 ⟨i, hwb⟩) * y.1 ⟨i, hwb⟩ = 1) (A : Fin (dt d 0) → ℝ) :
    fderiv ℝ (sCoord (P.natDegree : ℝ) c) y (Yf hd hh P c ψ A y)
      = Ys hd hh P c A (sCoord (P.natDegree : ℝ) c y) := by
  rw [fderiv_sCoord_apply]
  refine Prod.ext (funext fun r => ?_) rfl
  obtain ⟨i, hi⟩ := r
  simp only [Yf, Ys, sCoord]
  rw [wdot_field hd hh P, wbias_field hd hh P hwb]
  have := hψ i
  linear_combination ((P.natDegree : ℝ) * (A i - c) * Gi hd (σP P) y.2 (tin A) i) * this

theorem contDiff_wdot (i : Fin (dt d 0)) :
    ContDiff ℝ ∞ fun η : (layered (dt d) wb).Param => wdot η η i := by
  have e : (fun η : (layered (dt d) wb).Param => wdot η η i) = fun η =>
      ∑ t, weightL (G := layered (dt d) wb) ⟨0, i⟩ t η
        * weightL (G := layered (dt d) wb) ⟨0, i⟩ t η := by
    funext η; simp [wdot]
  rw [e]
  exact ContDiff.sum fun t _ =>
    ((weightL (G := layered (dt d) wb) ⟨0, i⟩ t).contDiff (n := ∞)).mul
      ((weightL (G := layered (dt d) wb) ⟨0, i⟩ t).contDiff (n := ∞))

theorem contDiff_wbias_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → (layered (dt d) wb).Param} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin (dt d 0)) : ContDiff ℝ ∞ fun p => wbias (f p) (g p) i := by
  have e : (fun p => wbias (f p) (g p) i) = fun p =>
      ∑ t, weightL (G := layered (dt d) wb) ⟨0, i⟩ t (f p)
        * biasL (G := layered (dt d) wb) t (g p) := by
    funext p; simp [wbias]
  rw [e]
  exact ContDiff.sum fun t _ => ((weightL _ t).contDiff.comp hf).mul ((biasL t).contDiff.comp hg)

theorem contDiff_sCoord (κ c : ℝ) : ContDiff ℝ ∞ (sCoord (d := d) (wb := wb) κ c) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun r => ?_) contDiff_snd
  have h1 : ContDiff ℝ ∞ fun y : Yt d wb => y.1 r := by fun_prop
  refine (((h1.pow 2).div_const 2).sub (contDiff_const.mul ((contDiff_wdot r.1).comp
    contDiff_snd))).add (contDiff_const.mul ?_)
  exact contDiff_wbias_left contDiff_snd contDiff_snd r.1

theorem contDiff_Ys (c : ℝ) (A : Fin (dt d 0) → ℝ) : ContDiff ℝ ∞ (Ys (wb := wb) hd hh P c A) := by
  have hX : ContDiff ℝ ∞ fun y : Yt d wb =>
      ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh) :=
    ((layered (dt d) wb).contDiff_field (analyticOnNhd_poly P) _ _).comp contDiff_snd
  refine ContDiff.prodMk (contDiff_pi.mpr fun r => ?_) hX
  exact contDiff_const.mul (contDiff_wbias_left hX contDiff_snd r.1)

end ys

/-! ### The scalar sub-network through the input `i` -/

section sub

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)

/-- The widths `(1, d_2, …, d_{h+1})` of the scalar network `F'` of the paper. -/
abbrev dF (d : Fin (h + 2) → ℕ) : Fin (h + 1) → ℕ := layered.sc (dt d)

/-- The output of the tail used for the sub-networks. -/
def oL : Fin (dt d (Fin.last h)) := ⟨0, dt_pos hd _⟩

/-- The embedding of `F'` into the tail `G` through the input `i`. -/
def emb (i : Fin (dt d 0)) : LayeredVertex (dF d) → LayeredVertex (dt d) :=
  layered.embS (dt d) i (oL hd)

include hh in
theorem isSub_emb (i : Fin (dt d 0)) :
    IsSub (layered (dt d) wb) (layered (dF d) wb) (emb hd i) :=
  layered.isSub_embS (dt_pos hd) hh wb i (oL hd)

/-- The input vertex of `F'`. -/
def v0 : LayeredVertex (dF d) := ⟨0, ⟨0, layered.sc_pos (dt_pos hd) 0⟩⟩

/-- The output of `F'`. -/
def oF : (layered (dF d) wb).Output :=
  ⟨⟨Fin.last h, ⟨0, layered.sc_pos (dt_pos hd) _⟩⟩,
    (layered.isOutput_iff (layered.sc_pos (dt_pos hd)) hh _).mpr rfl⟩

theorem emb_v0 (i : Fin (dt d 0)) : emb hd i (v0 hd) = ⟨0, i⟩ := by
  simp [emb, v0, layered.embS]

theorem emb_oF (i : Fin (dt d 0)) : emb hd i (oF (wb := wb) hd hh).1 = oT hd := by
  have hl : (Fin.last h : Fin (h + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e; simp at this; omega
  simp [emb, oF, layered.embS, hl, oT, oL]

/-- The tail input `A = x e_i` is the extension by zero of the scalar input `x` of `F'`. -/
theorem tin_single_eq (i : Fin (dt d 0)) (x : ℝ) :
    tin (wb := wb) (Pi.single i x) = xext (isSub_emb (wb := wb) hd hh i).inp (fun _ => x) := by
  funext u
  rcases u with ⟨⟨ℓ, k⟩, hu⟩
  have hℓ : ℓ = 0 := Fin.ext ((layered.isInput_iff (dt_pos hd) _).mp hu)
  subst hℓ
  rw [tin_apply]
  by_cases hk : k = i
  · subst hk
    have hv : (layered (dF d) wb).IsInput (v0 hd) :=
      (layered.isInput_iff (layered.sc_pos (dt_pos hd)) _).mpr rfl
    have := xext_apply (isSub_emb (wb := wb) hd hh k).inj (isSub_emb (wb := wb) hd hh k).inp
      (fun _ => x) (v0 hd) hv
    simp only [emb_v0] at this
    rw [Pi.single_eq_same]
    exact this.symm
  · rw [Pi.single_eq_of_ne hk]
    unfold xext
    rw [dif_neg]
    rintro ⟨a', ha'⟩
    have h0 : a'.1 = 0 := by
      have := congrArg (fun v : LayeredVertex (dt d) => v.1) ha'
      simpa [emb, layered.embS_fst] using this
    have : emb hd i a' = ⟨0, i⟩ := by
      unfold emb layered.embS; rw [dif_pos h0]
    rw [this] at ha'
    exact hk (by
      have := congrArg (fun v : LayeredVertex (dt d) => v.2.val) ha'
      exact (Fin.ext this).symm)

/-- **The tail field at `A = x e_i` is the field of `F'` extended by zero** (Lemma
`app-m-lem:glue`, used in the proof of Theorem `app-bias-thm`: the fields with `A = x e_i`
fix the columns `w_j`, `j ≠ i`). -/
theorem field_single (P : ℝ[X]) (θ : (layered (dt d) wb).Param) (i : Fin (dt d 0)) (x : ℝ) :
    ((layered (dt d) wb).family (σP P) ∅).field θ (tin (Pi.single i x)) (outT hd hh)
      = extB (emb hd i) (((layered (dF d) wb).family (σP P) ∅).field
          (restrB (emb hd i) θ) (fun _ => x) (oF hd hh)) := by
  have hs := isSub_emb (wb := wb) hd hh i
  rw [tin_single_eq hd hh i x, ← hs.field_eq (Polynomial.differentiable P)]
  congr 1
  exact Subtype.ext (emb_oF hd hh i).symm

include hh in
/-- A sum over the vertices of the tail of a function vanishing off the image of `F'`. -/
theorem sum_emb {f : LayeredVertex (dt d) → ℝ} (i : Fin (dt d 0))
    (hf : ∀ t, t ∉ Set.range (emb hd i) → f t = 0) :
    ∑ t, f t = ∑ t', f (emb hd i t') := by
  have hinj := (isSub_emb (wb := True) hd hh i).inj
  rw [← Finset.sum_image (fun a _ b _ e => hinj e)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => hf t ?_).symm
  rintro ⟨t', rfl⟩
  exact ht (Finset.mem_image.mpr ⟨t', Finset.mem_univ _, rfl⟩)

end sub

/-! ### The fields `app-bias-eq:s` of `F'`, in the coordinate `σ_i` -/

section ss

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (P : ℝ[X]) (hwb : wb)

/-- `⟨w'(θ), b'(η)⟩` for the network `F'`: first weights of `θ`, first biases of `η`. -/
noncomputable def wbiasF (θ η : (layered (dF d) wb).Param) : ℝ :=
  ∑ t, weight θ (v0 hd) t * bias η t

/-- **The fields `app-bias-eq:s` in the coordinate `σ = τ + n c ⟨w', b'⟩`** on `ℝ × Θ_{F'}`:
`σ̇ = n c ⟨∇_{w'} F'(x), b'⟩`, `θ̇' = ∇_{θ'} F'(x)`. -/
noncomputable def Ss (c x : ℝ) (q : ℝ × (layered (dF d) wb).Param) :
    ℝ × (layered (dF d) wb).Param :=
  ((P.natDegree : ℝ) * c * wbiasF hd (((layered (dF d) wb).family (σP P) ∅).field q.2
      (fun _ => x) (oF hd hh)) q.2,
    ((layered (dF d) wb).family (σP P) ∅).field q.2 (fun _ => x) (oF hd hh))

theorem contDiff_Ss (c x : ℝ) : ContDiff ℝ ∞ (Ss (wb := wb) hd hh P c x) := by
  have hX : ContDiff ℝ ∞ fun q : ℝ × (layered (dF d) wb).Param =>
      ((layered (dF d) wb).family (σP P) ∅).field q.2 (fun _ => x) (oF hd hh) :=
    ((layered (dF d) wb).contDiff_field (analyticOnNhd_poly P) _ _).comp contDiff_snd
  refine ContDiff.prodMk (contDiff_const.mul ?_) hX
  have e : (fun q : ℝ × (layered (dF d) wb).Param => wbiasF hd
      (((layered (dF d) wb).family (σP P) ∅).field q.2 (fun _ => x) (oF hd hh)) q.2) = fun q =>
      ∑ t, weightL (G := layered (dF d) wb) (v0 hd) t
        (((layered (dF d) wb).family (σP P) ∅).field q.2 (fun _ => x) (oF hd hh))
        * biasL (G := layered (dF d) wb) t q.2 := by
    funext q; simp [wbiasF]
  rw [e]
  exact ContDiff.sum fun t _ => ((weightL _ t).contDiff.comp hX).mul
    ((biasL t).contDiff.comp contDiff_snd)

/-- The projection `(σ, ϑ) ↦ (σ_i, ϑ|_{F'})` to the coordinates moved by the fields with
`A = x e_i`. -/
noncomputable def projI (i : Fin (dt d 0)) : Yt d wb →L[ℝ] ℝ × (layered (dF d) wb).Param :=
  ((ContinuousLinearMap.proj (⟨i, hwb⟩ : FB d wb)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((restrBL (G := layered (dt d) wb) (G' := layered (dF d) wb) (emb hd i)).comp
      (ContinuousLinearMap.snd ℝ _ _))

/-- The extension by zero, a section of `projI`. -/
noncomputable def extI (i : Fin (dt d 0)) : ℝ × (layered (dF d) wb).Param →L[ℝ] Yt d wb :=
  ((LinearMap.toContinuousLinearMap (LinearMap.single ℝ (fun _ : FB d wb => ℝ) ⟨i, hwb⟩)).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod
    ((extBL (G := layered (dt d) wb) (G' := layered (dF d) wb) (emb hd i)).comp
      (ContinuousLinearMap.snd ℝ _ _))

theorem projI_apply (i : Fin (dt d 0)) (y : Yt d wb) :
    projI hd hwb i y = (y.1 ⟨i, hwb⟩, restrB (emb hd i) y.2) := rfl

theorem extI_apply (i : Fin (dt d 0)) (q : ℝ × (layered (dF d) wb).Param) :
    extI hd hwb i q = (Pi.single ⟨i, hwb⟩ q.1, extB (emb hd i) q.2) := rfl

include hh in
theorem projI_extI (i : Fin (dt d 0)) (q : ℝ × (layered (dF d) wb).Param) :
    projI hd hwb i (extI hd hwb i q) = q := by
  have hs := isSub_emb (wb := wb) hd hh i
  rw [extI_apply, projI_apply]
  simp only [Pi.single_eq_same]
  rw [restrB_extB hs.inj hs.adj hs.bi]

include hh in
/-- **The fields with `A = x e_i` are the fields `app-bias-eq:s` of `F'`, extended by zero.** -/
theorem Ys_single (c : ℝ) (i : Fin (dt d 0)) (x : ℝ) (y : Yt d wb) :
    Ys hd hh P c (Pi.single i x) y = extI hd hwb i (Ss hd hh P c x (projI hd hwb i y)) := by
  have hs := isSub_emb (wb := wb) hd hh i
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  rw [extI_apply, projI_apply]
  simp only [Ys, Ss]
  rw [field_single hd hh P y.2 i x]
  refine Prod.ext (funext fun r => ?_) rfl
  obtain ⟨j, hj⟩ := r
  simp only
  by_cases hji : j = i
  · subst hji
    rw [Pi.single_eq_same]
    congr 1
    unfold wbias wbiasF
    rw [sum_emb hd hh j fun t ht => by rw [weight_extB_of_notMem_right _ _ ht, zero_mul]]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← emb_v0 hd j, weight_extB hs.inj hs.adj, bias_restrB hs.bi]
  · rw [Pi.single_eq_of_ne (fun e => hji (congrArg Subtype.val e))]
    rw [← field_single hd hh P y.2 i x]
    unfold wbias
    rw [Finset.sum_eq_zero fun t _ => ?_, mul_zero]
    rw [Graph.weight_field hσ]
    split_ifs with ha
    · rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hd) _).mpr rfl), tin_apply,
        Pi.single_eq_of_ne hji]
      ring
    · ring

end ss

/-! ### Covering by the sub-networks -/

section cover

variable (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (hwb : wb)

include hh in
/-- The parameters of the sub-networks `F'` through the inputs `i` span the parameters of the
tail (the tail has one output). -/
theorem iSup_range_extB_eq_top (hdl : d (Fin.last (h + 1)) = 1) :
    ⨆ i, LinearMap.range (extBL (G := layered (dt d) wb) (G' := layered (dF d) wb)
      (emb hd i)).toLinearMap = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro ξ hξ
  have hz : ∀ i, restrB (G' := layered (dF d) wb) (emb hd i) ξ = 0 := by
    intro i
    have hs := isSub_emb (wb := wb) hd hh i
    have h2 := (Submodule.mem_orthogonal _ _).mp hξ
      (extB (G := layered (dt d) wb) (emb hd i) (restrB (emb hd i) ξ))
      (Submodule.mem_iSup_of_mem i ⟨_, rfl⟩)
    rw [inner_extB hs.inj hs.adj hs.bi] at h2
    exact inner_self_eq_zero.mp h2
  have e1 : dt d (Fin.last h) = 1 := by simp [dt, Fin.succ_last, hdl]
  have hlast : ∀ o : Fin (dt d (Fin.last h)), o = oL hd := fun o =>
    Fin.ext (by
      have := o.isLt
      have := (oL hd : Fin (dt d (Fin.last h))).isLt
      omega)
  rw [Submodule.mem_bot]
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_zero]
    by_cases hav : (layered (dt d) wb).adj a v
    · obtain ⟨j, a', v', rfl, rfl⟩ := layered.cover_edge (dt_pos hd) wb a v hav
      rw [hlast j.2]
      show weight ξ (emb hd j.1 a') (emb hd j.1 v') = 0
      rw [← weight_restrB (G' := layered (dF d) wb) (isSub_emb hd hh j.1).adj, hz j.1,
        weight_zero]
    · exact weight_of_not_adj ξ hav
  · rw [bias_zero]
    by_cases hb : (layered (dt d) wb).biased v
    · obtain ⟨j, v', rfl⟩ := layered.cover_bias (dt_pos hd) hh wb v hb
      rw [hlast j.2]
      show bias ξ (emb hd j.1 v') = 0
      rw [← bias_restrB (G' := layered (dF d) wb) (isSub_emb hd hh j.1).bi, hz j.1, bias_zero]
    · exact bias_of_not_biased ξ hb

include hh in
/-- **Covering**: a subspace containing the extensions by zero of all vectors of all the
sub-networks `ℝ × Θ_{F'}` is everything. -/
theorem eq_top_of_extI (hdl : d (Fin.last (h + 1)) = 1) (W : Submodule ℝ (Yt d wb))
    (hW : ∀ i q, extI hd hwb i q ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨s, θ⟩ -
  have hs : ((s, 0) : Yt d wb) = ∑ i, extI hd hwb i (s ⟨i, hwb⟩, 0) := by
    refine Prod.ext (funext fun r => ?_) ?_
    · obtain ⟨j, hj⟩ := r
      simp only [extI_apply, Prod.fst_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne]
        intro e
        exact hb (congrArg Subtype.val e).symm
      · simp
    · simp only [extI_apply, Prod.snd_sum]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact map_zero (extBL (G := layered (dt d) wb) (G' := layered (dF d) wb) (emb hd i))
  have hθ : ((0, θ) : Yt d wb) ∈ W := by
    have hmem : θ ∈ ⨆ i, LinearMap.range (extBL (G := layered (dt d) wb)
        (G' := layered (dF d) wb) (emb hd i)).toLinearMap :=
      by rw [iSup_range_extB_eq_top hd hh hdl]; exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun θ => ((0, θ) : Yt d wb) ∈ W) hmem
      (fun i x hx => ?_) W.zero_mem (fun x y hx hy => ?_)
    · obtain ⟨η, rfl⟩ := hx
      have := hW i (0, η)
      rw [extI_apply] at this
      simpa using this
    · have := W.add_mem hx hy
      simpa using this
  have : ((s, θ) : Yt d wb) = (s, 0) + (0, θ) := by simp
  rw [this, hs]
  exact W.add_mem (W.sum_mem fun i _ => hW i _) hθ

end cover

end PolyBias

end ConservationLaws
