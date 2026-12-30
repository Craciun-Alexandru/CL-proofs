/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.BiasedNet
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.Base
import ConservationLaws.BiasCount

/-!
# Theorem A2 at depth two: one hidden layer with biases, `σ(z) = a (z − z₀)^n + c`

For the layered network `(1, d_1, 1)` with biases and the activation `σ(z) = a z^n + c`
(`a ≠ 0`, `c ≠ 0`, `n ≥ 2`), the tail has the single output neuron, `G_i(A; ϑ) = W_i` (the weight
from the first hidden neuron `i` to the output) and `∇_ϑ G(A; ϑ) = ∑_j A_j e_{W_j} + e_β`.
The lifted tail gradients of `PolyBiasedNet.net_lifted_mem_vertSp` give in the vertical space
`E(y)` the constant field `K_0 = T_{c𝟙} = (0, c ∑_j e_{W_j} + e_β)` and the linear fields
`L_j(b, ϑ) = b_j (T_{c𝟙 + e_j} − T_{c𝟙}) = (n W_j e_{b_j}, b_j e_{W_j})`. Their brackets
`[K_0, L_j] = n c e_{b_j}` and `[n c e_{b_j}, L_j] = n c e_{W_j}` together with `K_0` give every
coordinate direction, so Step N4 (`PolyStep.exists_fullRank_of_targets`) applies; no change of
coordinates `τ` is needed. The shift `z₀` is removed with `Graph.lieRank_shift`.

Main result: `shiftedPower_depthTwo` (Theorem A2-2).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyBiasedTwo

open PolySplit PolyFrame PolyNet PolyRead PolyWitness PolyChain Graph Finset Module Polynomial
  PipelineExc PolyBiasedNet VectorField
open scoped Classical Topology ContDiff

/-- The bracket of a constant field with a linear field. -/
theorem lieBracket_const_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : E)
    (L : E →L[ℝ] E) : lieBracket ℝ (fun _ : E => k) (fun y => L y) = fun _ => L k := by
  funext x
  rw [lieBracket_eq]
  simp

/-- The choice of the bias `β` of `exists_beta`, with moreover `β ≠ 0`. -/
theorem exists_beta' {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (P : ℝ[X])
    (hn2 : 2 ≤ P.natDegree) :
    ∃ β : ℝ, β ≠ 0 ∧ (derivative P).eval β ≠ 0 ∧ (derivative (derivative P)).eval β ≠ 0 ∧
      (Kc P h 0).eval (S0 (d := d) P 1 β) ≠ 0 := by
  set s : ℝ := ∑ j : Fin (dt d 0), av (d := d) 1 j with hsdef
  have hs : s ≠ 0 := by
    apply ne_of_gt
    exact Finset.sum_pos (fun j _ => by unfold av; positivity) ⟨⟨0, dt_pos hd 0⟩, mem_univ _⟩
  have hS0 : ∀ β, S0 (d := d) P 1 β = (C s * P).eval β := fun β => by
    rw [eval_mul, eval_C, hsdef, Finset.sum_mul]; rfl
  have h1 : derivative P ≠ 0 := derivative_ne_zero.mpr (by omega)
  have h2 : derivative (derivative P) ≠ 0 :=
    derivative_ne_zero.mpr (by rw [natDegree_derivative]; omega)
  have h3 : (Kc P h 0).comp (C s * P) ≠ 0 := by
    intro hc
    rcases comp_eq_zero_iff.mp hc with h4 | ⟨-, h4⟩
    · exact Kc_ne_zero P hn2 h 0 h4
    · have := congrArg natDegree h4
      rw [natDegree_C, natDegree_C_mul hs] at this
      omega
  have hR : X * derivative P * derivative (derivative P) * (Kc P h 0).comp (C s * P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero h1) h2) h3
  obtain ⟨β, hβ⟩ : ∃ β, (X * derivative P * derivative (derivative P) *
      (Kc P h 0).comp (C s * P)).eval β ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hR (Polynomial.funext fun t => by simp only [hc t, eval_zero])
  rw [eval_mul, eval_mul, eval_mul, eval_comp, eval_X] at hβ
  refine ⟨β, fun e => hβ (by rw [e]; ring), fun e => hβ (by rw [e]; ring),
    fun e => hβ (by rw [e]; ring), fun e => hβ ?_⟩
  rw [← hS0, e, mul_zero]

/-! ### Coordinates of the tail `(d_1, 1)` -/

section coords

variable {d : Fin (1 + 2) → ℕ} {wb : Prop} (hwb : wb) (hd : ∀ ℓ, 0 < d ℓ)
  (hdl : d (Fin.last 2) = 1)

theorem adjT (j : Fin (dt d 0)) : (layered (dt d) wb).adj ⟨0, j⟩ (oT hd) := by
  change (0 : ℕ) + 1 = 1
  rfl

/-- The edge `⟨0, j⟩ → output` of the tail. -/
def edgeT (j : Fin (dt d 0)) : (layered (dt d) wb).Edge := ⟨(⟨0, j⟩, oT hd), adjT hd j⟩

/-- The bias of the output of the tail. -/
def biasT : (layered (dt d) wb).Bias :=
  ⟨oT hd, hwb, ⟨⟨0, ⟨0, dt_pos hd 0⟩⟩, rfl⟩⟩

theorem edgeT_inj {j j' : Fin (dt d 0)} : edgeT (wb := wb) hd j = edgeT hd j' ↔ j = j' := by
  constructor
  · intro e
    exact Fin.ext (congrArg (fun ed : (layered (dt d) wb).Edge => ed.1.1.2.val) e)
  · rintro rfl; rfl

include hdl in
theorem eq_oT {t : LayeredVertex (dt d)} (ht : t.1.val = 1) : t = oT hd := by
  have h2 : dt d t.1 = 1 := by
    have : t.1 = 1 := Fin.ext ht
    rw [this]; exact hdl
  have := t.2.isLt
  refine vx_ext (Fin.ext ht) ?_
  simp only [oT]
  omega

include hdl in
theorem edge_eq (ed : (layered (dt d) wb).Edge) : ∃ j, ed = edgeT hd j := by
  obtain ⟨⟨⟨a1, a2⟩, v⟩, hav⟩ := ed
  have hl := PolyBase.layer_one_of_adj (e := dt d) hav
  have ha : a1 = 0 := Fin.ext hl.1
  subst ha
  refine ⟨a2, ?_⟩
  have hv : v = oT hd := eq_oT hd hdl hl.2
  subst hv
  rfl

include hdl in
theorem bias_eq (b : (layered (dt d) wb).Bias) : b = biasT hwb hd :=
  Subtype.ext (eq_oT hd hdl (PolyBase.layer_one_of_biased (e := dt d) b.2))

/-- The coordinate vector of the weight `W_j`. -/
noncomputable def eW (j : Fin (dt d 0)) : (layered (dt d) wb).Param :=
  EuclideanSpace.single (Sum.inl (edgeT hd j)) 1

/-- The coordinate vector of the output bias. -/
noncomputable def eβ : (layered (dt d) wb).Param := EuclideanSpace.single (Sum.inr (biasT hwb hd)) 1

theorem weight_eq (ϑ : (layered (dt d) wb).Param) (i : Fin (dt d 0)) :
    weight ϑ ⟨0, i⟩ (oT hd) = ϑ (Sum.inl (edgeT hd i)) := by
  rw [weight, dif_pos (adjT hd i)]; rfl

variable (P : ℝ[X])

include hdl in
/-- `G_i(A; ϑ) = W_i`. -/
theorem GiT_eq (i : Fin (dt d 0)) (A : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) :
    GiT hd P i A ϑ = ϑ (Sum.inl (edgeT hd i)) := by
  unfold GiT Gi
  rw [Finset.sum_eq_single (oT hd)]
  · rw [back_self, mul_one, weight_eq]
  · intro t _ ht
    rw [weight_of_not_adj]
    · simp
    · intro hadj
      exact ht (eq_oT hd hdl (PolyBase.layer_one_of_adj (e := dt d) hadj).2)
  · simp

include hdl in
/-- `∇_ϑ G(A; ϑ) = ∑_j A_j e_{W_j} + e_β`. -/
theorem gradT_eq (A : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) :
    gradT hd Nat.one_pos P A ϑ = ∑ j, A j • eW hd j + eβ hwb hd := by
  ext k
  rcases k with ed | b
  · obtain ⟨j, rfl⟩ := edge_eq hd hdl ed
    rw [gradT, PolyBase.field_edge (dt_pos hd) _ (Polynomial.differentiable P)]
    simp [eW, eβ, Pi.single_apply, edgeT, outT, tin_apply]
  · obtain rfl := bias_eq hwb hd hdl b
    rw [gradT, PolyBase.field_bias _ (Polynomial.differentiable P)]
    simp [eW, eβ, Pi.single_apply, biasT, outT]

end coords

/-! ### The targets -/

section targets

variable {d : Fin (1 + 2) → ℕ} {wb : Prop} (hwb : wb) (hd : ∀ ℓ, 0 < d ℓ)
  (hdl : d (Fin.last 2) = 1) (n : ℕ) (c : ℝ)

/-- The bias coordinate of the first hidden neuron `j`. -/
def rB (j : Fin (dt d 0)) : FB d wb := (eB hwb).symm j

/-- The linear field `L_j(b, ϑ) = (n W_j e_{b_j}, b_j e_{W_j})`. -/
noncomputable def Lj (j : Fin (dt d 0)) : Yt d wb →L[ℝ] Yt d wb :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (Pi.single (rB hwb j) ((n : ℝ) * y.2 (Sum.inl (edgeT hd j))),
        y.1 (rB hwb j) • eW hd j)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · simp [mul_add, Pi.single_add]
        · simp [add_smul]
      map_smul' := fun r x => by
        refine Prod.ext ?_ ?_
        · funext k
          by_cases hk : k = rB hwb j <;> simp [hk, mul_left_comm]
        · simp [mul_smul] }

theorem Lj_apply (j : Fin (dt d 0)) (y : Yt d wb) :
    Lj hwb hd n j y = (Pi.single (rB hwb j) ((n : ℝ) * y.2 (Sum.inl (edgeT hd j))),
      y.1 (rB hwb j) • eW hd j) := rfl

/-- The constant field `K_0 = (0, c ∑_j e_{W_j} + e_β)`. -/
noncomputable def K0 : Yt d wb := (0, c • ∑ j, eW hd j + eβ hwb hd)

/-- The targets: `K_0` and the `L_j`. -/
noncomputable def T : Option (Fin (dt d 0)) → Yt d wb → Yt d wb
  | none => fun _ => K0 hwb hd c
  | some j => fun y => Lj hwb hd n j y

theorem contDiff_T (o : Option (Fin (dt d 0))) : ContDiff ℝ ∞ (T hwb hd n c o) := by
  cases o with
  | none => exact contDiff_const
  | some j => exact (Lj hwb hd n j).contDiff

theorem K0_W (j : Fin (dt d 0)) :
    (c • ∑ i, eW (wb := wb) hd i + eβ hwb hd) (Sum.inl (edgeT hd j)) = c := by
  simp [eW, eβ, Pi.single_apply, edgeT_inj]

theorem Lj_K0 (j : Fin (dt d 0)) :
    Lj hwb hd n j (K0 hwb hd c) = ((n : ℝ) * c) • (Pi.single (rB hwb j) 1, 0) := by
  rw [Lj_apply, K0]
  refine Prod.ext ?_ ?_
  · simp only [K0_W]
    funext k
    by_cases hk : k = rB hwb j <;> simp [hk]
  · simp

theorem Lj_Lj_K0 (j : Fin (dt d 0)) :
    Lj hwb hd n j (((n : ℝ) * c) • (Pi.single (rB hwb j) 1, 0)) = ((n : ℝ) * c) • (0, eW hd j) := by
  rw [Lj_apply]
  refine Prod.ext ?_ ?_
  · simp
  · simp

include hdl in
theorem lieEval_T_top (hn : n ≠ 0) (hc : c ≠ 0) (y : Yt d wb) :
    lieEval (T hwb hd n c) y = ⊤ := by
  set S := lieEval (T hwb hd n c) y
  have hnc : (n : ℝ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hc
  have g0 : LieSpan (T hwb hd n c) (fun _ => K0 hwb hd c) := LieSpan.gen none
  have gj : ∀ j, LieSpan (T hwb hd n c) (fun y => Lj hwb hd n j y) := fun j => LieSpan.gen (some j)
  have hb : ∀ j, LieSpan (T hwb hd n c) (fun _ => Lj hwb hd n j (K0 hwb hd c)) := fun j => by
    rw [← lieBracket_const_clm]; exact LieSpan.bracket g0 (gj j)
  have hw : ∀ j, LieSpan (T hwb hd n c)
      (fun _ => Lj hwb hd n j (Lj hwb hd n j (K0 hwb hd c))) := fun j => by
    rw [← lieBracket_const_clm]; exact LieSpan.bracket (hb j) (gj j)
  -- the coordinate vectors of the biases `b`
  have hB : ∀ r : FB d wb, ((Pi.single r 1, 0) : Yt d wb) ∈ S := fun r => by
    have h := (hb (eB hwb r)).mem_lieEval y
    rw [Lj_K0] at h
    have hr : rB hwb (eB hwb r) = r := (eB hwb).symm_apply_apply r
    rw [hr] at h
    exact (S.smul_mem_iff hnc).mp h
  -- the coordinate vectors of the weights `W`
  have hW : ∀ j, ((0, eW hd j) : Yt d wb) ∈ S := fun j => by
    have h := (hw j).mem_lieEval y
    rw [Lj_K0, Lj_Lj_K0] at h
    exact (S.smul_mem_iff hnc).mp h
  -- the coordinate vector of the output bias
  have hβ : ((0, eβ hwb hd) : Yt d wb) ∈ S := by
    have h0 : K0 hwb hd c ∈ S := g0.mem_lieEval y
    have hs : ∑ j, c • ((0, eW hd j) : Yt d wb) ∈ S := S.sum_mem fun j _ => S.smul_mem c (hW j)
    have := S.sub_mem h0 hs
    convert this using 1
    rw [K0, ← Finset.smul_sum]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  have h1 : S.comap (LinearMap.inl ℝ (FB d wb → ℝ) (layered (dt d) wb).Param) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (FB d wb)).span_eq, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    simpa [Pi.basisFun_apply] using hB r
  have h2 : S.comap (LinearMap.inr ℝ (FB d wb → ℝ) (layered (dt d) wb).Param) = ⊤ := by
    rw [eq_top_iff, ← (EuclideanSpace.basisFun _ ℝ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with ed | b
    · obtain ⟨j, rfl⟩ := edge_eq hd hdl ed
      simpa [eW] using hW j
    · obtain rfl := bias_eq hwb hd hdl b
      simpa [eβ] using hβ
  rw [eq_top_iff]
  intro v _
  have hv : v = LinearMap.inl ℝ (FB d wb → ℝ) (layered (dt d) wb).Param v.1
      + LinearMap.inr ℝ (FB d wb → ℝ) (layered (dt d) wb).Param v.2 := by simp
  rw [hv]
  refine S.add_mem ?_ ?_
  · have : v.1 ∈ S.comap (LinearMap.inl ℝ (FB d wb → ℝ) (layered (dt d) wb).Param) := by
      rw [h1]; trivial
    exact this
  · have : v.2 ∈ S.comap (LinearMap.inr ℝ (FB d wb → ℝ) (layered (dt d) wb).Param) := by
      rw [h2]; trivial
    exact this

end targets

/-! ### Assembly -/

section assembly

variable {d : Fin (1 + 2) → ℕ} {wb : Prop} (hwb : wb) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
  (hdl : d (Fin.last 2) = 1) {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n)

include hdl ha hn2 in
/-- The targets lie in the vertical space at every slow point with nonzero first biases, a
constant frame and the nondegeneracy conditions. -/
theorem T_mem_vertSp (y : Yt d wb) (hb : ∀ r, y.1 r ≠ 0)
    (hF : Frm hd hd0 Nat.one_pos (C a * X ^ n + C c) y)
    (hG : Gne hd (C a * X ^ n + C c) y.2) (o : Option (Fin (dt d 0))) :
    T hwb hd n c o y ∈ TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 Nat.one_pos
        (σP (C a * X ^ n + C c)))) (Qf (qN (wb := wb) hd hd0 Nat.one_pos
        (σP (C a * X ^ n + C c)))) 0 y := by
  set P : ℝ[X] := C a * X ^ n + C c with hP
  have hmem := net_lifted_mem_vertSp hwb hd hd0 Nat.one_pos P ha hn2 hP y hb hF hG
  cases o with
  | none =>
    convert hmem (fun _ => c) using 1
    refine Prod.ext ?_ ?_
    · funext r
      simp [T, K0, liftedTailι]
    · show c • ∑ j, eW hd j + eβ hwb hd = gradT hd Nat.one_pos P (fun _ => c) y.2
      rw [gradT_eq hwb hd hdl, Finset.smul_sum]
  | some j =>
    have h1 := hmem ((fun _ => c) + Pi.single j 1)
    have h0 := hmem (fun _ => c)
    convert (Submodule.smul_mem _ (y.1 (rB hwb j)) (Submodule.sub_mem _ h1 h0)) using 1
    refine Prod.ext ?_ ?_
    · funext r
      simp only [T, Lj_apply, liftedTailι, GiT_eq hd hdl, Prod.smul_fst, Prod.fst_sub,
        Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, sub_self, mul_zero, zero_mul,
        zero_div, sub_zero, add_sub_cancel_left]
      by_cases hr : r = rB hwb j
      · subst hr
        have he : eB hwb (rB hwb j) = j := (eB hwb).apply_symm_apply j
        rw [he]
        simp only [Pi.single_eq_same, mul_one]
        field_simp [hb (rB hwb j)]
      · have he : eB hwb r ≠ j := fun e => hr (by rw [← e]; exact ((eB hwb).symm_apply_apply r).symm)
        simp [hr, he]
    · simp only [T, Lj_apply, liftedTailι, Prod.smul_snd, Prod.snd_sub]
      congr 1
      rw [gradT_eq hwb hd hdl, gradT_eq hwb hd hdl]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_right_eq_sub,
        add_sub_cancel_left]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp

include hwb hd hd0 hdl ha hc hn2 in
/-- **Theorem A2-2 for `σ = a z^n + c`** (one hidden layer with biases): full Lie rank at some
parameter. -/
theorem power_depthTwo :
    ∃ θ : (layered d wb).Param, ((layered d wb).family (σP (C a * X ^ n + C c)) ∅).lieRank θ =
      finrank ℝ (layered d wb).Param := by
  set P : ℝ[X] := C a * X ^ n + C c with hP
  have hdeg : P.natDegree = n := by
    rw [hP, natDegree_add_C, natDegree_C_mul_X_pow n a ha]
  have hn0 : n ≠ 0 := by omega
  set U : Set (Yt d wb) :=
    {y | Kry hd hd0 Nat.one_pos P y ∧ Gne hd P y.2 ∧ ∀ r, y.1 r ≠ 0} with hU
  have hUo : IsOpen U := by
    refine IsOpen.and ?_ (IsOpen.and (PolyStep.isOpen_Gne hd P) ?_)
    · exact isOpen_krylov (analyticOnNhd_gN (wb := wb) hd hd0 Nat.one_pos P).contDiff
    · rw [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun r =>
        isOpen_ne_fun ((continuous_apply r).comp continuous_fst) continuous_const
  have hUne : U.Nonempty := by
    obtain ⟨β, hβ0, h1, h2, h3⟩ := exists_beta' (d := d) hd P (by omega)
    refine ⟨ystar 1 β, kry_ystar hd hd0 Nat.one_pos P 1 β (Or.inl hwb) one_ne_zero h1 h2 h3,
      gne_chain hd Nat.one_pos P 1 one_pos (by omega), fun r => hβ0⟩
  exact PolyStep.exists_fullRank_of_targets hd hd0 Nat.one_pos P hdl hUo hUne
    (fun y hy => frm_of_kry hd hd0 Nat.one_pos P y hy.1) (T hwb hd n c) (contDiff_T hwb hd n c)
    (fun y hy o => T_mem_vertSp hwb hd hd0 hdl ha hn2 y hy.2.2 (frm_of_kry hd hd0 Nat.one_pos P y hy.1)
      hy.2.1 o)
    (fun y _ => by
      unfold lieDim
      rw [lieEval_T_top hwb hd hdl n c hn0 hc y]
      exact finrank_top ℝ _)

end assembly

open scoped Classical in
/-- **Theorem A2-2** (blueprint `polynomial-rest`, one hidden layer with biases): for
`σ(z) = a (z − z₀)^n + c` with `a ≠ 0`, `c ≠ 0`, `n ≥ 2`, the layered network `(1, d_1, 1)`
with biases has full Lie rank at some parameter. -/
theorem shiftedPower_depthTwo {wb : Prop} (hwb : wb) (a z₀ c : ℝ) (n : ℕ) (ha : a ≠ 0)
    (hc : c ≠ 0) (hn2 : 2 ≤ n) (d : Fin (1 + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hdl : d (Fin.last 2) = 1) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (fun z => a * (z - z₀) ^ n + c) ∅).lieRank θ =
        finrank ℝ (layered d wb).Param := by
  obtain ⟨θ₀, hθ₀⟩ := power_depthTwo hwb hd hd0 hdl ha hc hn2
  refine ⟨θ₀ - (layered d wb).shiftVec z₀, ?_⟩
  have hb : ∀ v, (layered d wb).IsHidden v → (layered d wb).biased v := fun v hv => ⟨hwb, hv.1⟩
  have := Graph.lieRank_shift (σ₀ := σP (C a * X ^ n + C c))
    (analyticOnNhd_poly (C a * X ^ n + C c)) z₀ hb (θ₀ - (layered d wb).shiftVec z₀)
  rw [sub_add_cancel, hθ₀] at this
  rw [← this]
  congr 3
  funext z
  simp [σP]

end PolyBiasedTwo

end ConservationLaws
