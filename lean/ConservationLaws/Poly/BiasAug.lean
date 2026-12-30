/-
The fields `app-bias-eq:s` (Appendix E, proof of Theorem `app-bias-thm`, the case `c ≠ 0`) on
`ℝ × Θ_{F'}` for a scalar network `F' = (1, d_2, …, d_h, 1)` with biases, in the coordinate
`σ = τ + n c ⟨w', b'⟩`:

  `σ̇ = n c ⟨∇_{w'} F'(x), b'⟩`,  `θ̇' = ∇_{θ'} F'(x)`  (`Sa`).

* `Sa` does not depend on `σ`, so its rank does not either (`lieDim_Sa_fst`).
* The projection to `θ'` carries `Sa` onto the fields of `F'` (`map_snd_lieEval_Sa`).
* For one layer of weights `F'(x) = w' x + b'` and the bracket of the fields at `x = 0` and
  `x = 1` is `n c ∂_σ`; with the full rank of `F'` this gives the full rank of `Sa`
  (`lieEval_Sa_eq_top_one`, the base of the induction on the depth).
-/
import ConservationLaws.Poly.BiasCover
import ConservationLaws.Poly.Base

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyNet PolyRead Graph Graph.Bi Finset Module Polynomial Set VectorField
open scoped Classical ContDiff

section gen

variable {k : ℕ} {e : Fin (k + 1) → ℕ} {wb : Prop} (he : ∀ ℓ, 0 < e ℓ) (hk : 0 < k)
  (P : ℝ[X])

/-- The input vertex. -/
def vI : LayeredVertex e := ⟨0, ⟨0, he 0⟩⟩

/-- The first output. -/
def oI : (layered e wb).Output :=
  ⟨⟨Fin.last k, ⟨0, he _⟩⟩, (layered.isOutput_iff he hk _).mpr rfl⟩

/-- `⟨w'(θ), b'(η)⟩`: the weights out of the input of `θ` against the biases of `η`. -/
noncomputable def wbiasE (θ η : (layered e wb).Param) : ℝ :=
  ∑ t, weight θ (vI he) t * bias η t

/-- **The fields `app-bias-eq:s`** in the coordinate `σ = τ + n c ⟨w', b'⟩`. -/
noncomputable def Sa (c x : ℝ) (q : ℝ × (layered e wb).Param) : ℝ × (layered e wb).Param :=
  ((P.natDegree : ℝ) * c * wbiasE he (((layered e wb).family (σP P) ∅).field q.2
      (fun _ => x) (oI he hk)) q.2,
    ((layered e wb).family (σP P) ∅).field q.2 (fun _ => x) (oI he hk))

theorem analyticOnNhd_wbiasE {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → (layered e wb).Param} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) : AnalyticOnNhd ℝ (fun p => wbiasE he (f p) (g p)) univ := by
  have e1 : (fun p => wbiasE he (f p) (g p)) = fun p =>
      ∑ t, weightL (G := layered e wb) (vI he) t (f p) * biasL (G := layered e wb) t (g p) := by
    funext p; simp [wbiasE]
  rw [e1]
  intro p _
  refine Finset.analyticAt_fun_sum _ fun t _ => ?_
  exact (((weightL _ t).analyticAt _).comp (hf p (mem_univ _))).mul
    (((biasL t).analyticAt _).comp (hg p (mem_univ _)))

theorem analyticOnNhd_Sa (c x : ℝ) :
    AnalyticOnNhd ℝ (Sa (wb := wb) he hk P c x) univ := by
  have hX : AnalyticOnNhd ℝ (fun q : ℝ × (layered e wb).Param =>
      ((layered e wb).family (σP P) ∅).field q.2 (fun _ => x) (oI he hk)) univ := fun q _ =>
    ((layered e wb).analyticOnNhd_field (analyticOnNhd_poly P) _ _ q.2 (mem_univ _)).comp
      analyticAt_snd
  have hS : AnalyticOnNhd ℝ (fun q : ℝ × (layered e wb).Param => q.2) univ :=
    fun q _ => analyticAt_snd
  intro q _
  exact (analyticAt_const.mul (analyticOnNhd_wbiasE he hX hS q (mem_univ _))).prod
    (hX q (mem_univ _))

theorem contDiff_Sa (c x : ℝ) : ContDiff ℝ ∞ (Sa (wb := wb) he hk P c x) :=
  (analyticOnNhd_Sa he hk P c x).contDiff

/-- `Sa` does not depend on the first coordinate. -/
theorem Sa_add_fst (c x s : ℝ) (q : ℝ × (layered e wb).Param) :
    Sa he hk P c x (q + (s, 0)) = Sa he hk P c x q := by
  simp [Sa]

/-- **The rank of `Sa` does not depend on `σ`.** -/
theorem lieDim_Sa_fst (c s s' : ℝ) (θ : (layered e wb).Param) :
    lieDim (Sa (wb := wb) he hk P c) (s, θ) = lieDim (Sa (wb := wb) he hk P c) (s', θ) := by
  have := lieDim_eq_of_equiv (ContinuousLinearEquiv.refl ℝ (ℝ × (layered e wb).Param))
    (s' - s, 0) (B := Sa he hk P c) (B' := Sa he hk P c) (fun x => contDiff_Sa he hk P c x)
    (fun x => contDiff_Sa he hk P c x) (fun x p => by
      simp only [ContinuousLinearEquiv.refl_apply]
      exact (Sa_add_fst he hk P c x _ p).symm) (s, θ)
  rw [← this]
  congr 1
  simp

variable (he0 : e 0 = 1) (hel : e (Fin.last k) = 1)

include he0 in
theorem input_eq (u : (layered e wb).Input) : u.1 = vI he := by
  obtain ⟨⟨ℓ, j⟩, hu⟩ := u
  have hℓ : ℓ.val = 0 := (layered.isInput_iff he _).mp hu
  refine PolySplit.vx_ext (Fin.ext hℓ) ?_
  have := j.isLt
  have h0 : ℓ = 0 := Fin.ext hℓ
  subst h0
  simp only [vI]
  omega

include hel in
theorem output_eq (o : (layered e wb).Output) : o = oI he hk := by
  obtain ⟨v, hv⟩ := o
  have hℓ : v.1.val = k := (layered.isOutput_iff he hk _).mp hv
  refine Subtype.ext (PolySplit.vx_ext (Fin.ext hℓ) ?_)
  obtain ⟨ℓ, j⟩ := v
  have h0 : ℓ = Fin.last k := Fin.ext hℓ
  subst h0
  have := j.isLt
  simp only [oI]
  omega

include he0 hel in
/-- On the scalar network every field is the field at a scalar input and the output. -/
theorem gens_eq (kk : ((layered e wb).Input → ℝ) × (layered e wb).Output) :
    ((layered e wb).family (σP P) ∅).gens kk
      = ((layered e wb).family (σP P) ∅).gens
          ((fun _ => kk.1 ⟨vI he, (layered.isInput_iff he _).mpr rfl⟩), oI he hk) := by
  obtain ⟨x, o⟩ := kk
  have hx : x = fun _ => x ⟨vI he, (layered.isInput_iff he _).mpr rfl⟩ := by
    funext u
    congr 1
    exact Subtype.ext (input_eq he he0 u)
  simp only
  rw [output_eq he hk hel o]
  conv_lhs => rw [hx]

include he0 hel in
/-- **The projection to `θ'`**: the values of the Lie algebra of `Sa` project onto the values
of the Lie algebra of the network. -/
theorem map_snd_lieEval_Sa (c : ℝ) (q : ℝ × (layered e wb).Param) :
    (lieEval (Sa (wb := wb) he hk P c) q).map
        ((ContinuousLinearMap.snd ℝ ℝ (layered e wb).Param :
          ℝ × (layered e wb).Param →L[ℝ] (layered e wb).Param) :
          ℝ × (layered e wb).Param →ₗ[ℝ] (layered e wb).Param)
      = ((layered e wb).family (σP P) ∅).lieEval q.2 := by
  set F := (layered e wb).family (σP P) ∅
  have hB : ∀ k, ContDiff ℝ ∞ (F.gens k) := fun k =>
    (layered e wb).contDiff_field (analyticOnNhd_poly P) k.1 k.2
  have hmap := map_lieEval_of_related (ContinuousLinearMap.snd ℝ ℝ _) 0
    (B := Sa he hk P c) (B' := fun x => F.gens ((fun _ => x), oI he hk))
    (fun x => contDiff_Sa he hk P c x) (fun x => hB _) (fun x p => by simp [Sa, Family.gens, F])
    q
  simp only [ContinuousLinearMap.coe_snd', add_zero] at hmap
  rw [hmap, Family.lieEval_eq]
  refine le_antisymm (lieEval_mono (fun x => LieSpan.gen _) _) (lieEval_mono (fun kk => ?_) _)
  rw [gens_eq he hk P he0 hel kk]
  exact LieSpan.gen (B := fun x => F.gens ((fun _ => x), oI he hk)) _

/-- A subspace of `ℝ × M` containing `(1, 0)` and projecting onto `M` is everything. -/
theorem eq_top_of_mem_of_map_snd {M : Type*} [AddCommGroup M] [Module ℝ M]
    {W : Submodule ℝ (ℝ × M)} (h1 : ((1 : ℝ), (0 : M)) ∈ W)
    (h2 : W.map (LinearMap.snd ℝ ℝ M) = ⊤) : W = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨s, m⟩ -
  have hm : m ∈ W.map (LinearMap.snd ℝ ℝ M) := by rw [h2]; exact Submodule.mem_top
  obtain ⟨⟨s', m'⟩, hw, hm'⟩ := hm
  simp only [LinearMap.snd_apply] at hm'
  subst hm'
  have : ((s, m') : ℝ × M) = (s', m') + (s - s') • ((1 : ℝ), (0 : M)) := by
    simp
  rw [this]
  exact W.add_mem hw (W.smul_mem _ h1)

end gen

/-! ### One layer of weights -/

section one

variable {e : Fin 2 → ℕ} {wb : Prop} (he : ∀ ℓ, 0 < e ℓ) (P : ℝ[X])

include he in
/-- For one layer of weights the field does not depend on the parameter. -/
theorem field_one_eq (θ : (layered e wb).Param) (x : (layered e wb).Input → ℝ)
    (o : (layered e wb).Output) :
    ((layered e wb).family (σP P) ∅).field θ x o = ((layered e wb).family (σP P) ∅).field 0 x o := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  ext i
  rcases i with ed | b
  · rw [PolyBase.field_edge he _ hσ, PolyBase.field_edge he _ hσ]
  · rw [PolyBase.field_bias _ hσ, PolyBase.field_bias _ hσ]

theorem weight_field_one (x : ℝ) (t : LayeredVertex e) :
    weight (((layered e wb).family (σP P) ∅).field 0 (fun _ => x) (oI he one_pos)) (vI he) t
      = if t = (oI (wb := wb) he one_pos).1 then x else 0 := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  rw [Graph.weight_field hσ]
  by_cases ha : (layered e wb).adj (vI he) t
  · rw [ite_eq_left ha, PolyBase.back_out (σP P) 0 _ _ (PolyBase.layer_one_of_adj ha).2,
      layered.act_layer_zero he _ _ _ _ rfl]
    split_ifs <;> simp
  · rw [if_neg ha]
    split_ifs with ht
    · exfalso; apply ha; subst ht; show (0 : ℕ) + 1 = 1; rfl
    · rfl

theorem bias_field_one (hwb : wb) (x : ℝ) (t : LayeredVertex e) :
    bias (((layered e wb).family (σP P) ∅).field 0 (fun _ => x) (oI he one_pos)) t
      = if t = (oI (wb := wb) he one_pos).1 then 1 else 0 := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  rw [Graph.bias_field hσ]
  by_cases hb : (layered e wb).biased t
  · rw [if_pos hb, PolyBase.back_out (σP P) 0 _ _ (PolyBase.layer_one_of_biased hb)]
  · rw [if_neg hb]
    split_ifs with ht
    · exfalso; apply hb; subst ht; exact ⟨hwb, vI he, rfl⟩
    · rfl

/-- The linear part of `Sa` for one layer of weights. -/
noncomputable def Lone (c x : ℝ) : ℝ × (layered e wb).Param →L[ℝ] ℝ × (layered e wb).Param :=
  (((P.natDegree : ℝ) * c) • ((∑ t, weight (((layered e wb).family (σP P) ∅).field 0
      (fun _ => x) (oI he one_pos)) (vI he) t • biasL (G := layered e wb) t).comp
      (ContinuousLinearMap.snd ℝ ℝ _))).prod 0

theorem Lone_apply (c x : ℝ) (p : ℝ × (layered e wb).Param) :
    Lone he P c x p = ((P.natDegree : ℝ) * c * ∑ t, weight (((layered e wb).family (σP P) ∅).field 0
      (fun _ => x) (oI he one_pos)) (vI he) t * bias p.2 t, 0) := by
  simp [Lone, Finset.mul_sum]

theorem Sa_one_eq (c x : ℝ) :
    Sa (wb := wb) he one_pos P c x = fun q => Lone he P c x q
      + (0, ((layered e wb).family (σP P) ∅).field 0 (fun _ => x) (oI he one_pos)) := by
  funext q
  simp only [Sa, Lone, field_one_eq he P q.2]
  refine Prod.ext ?_ ?_
  · simp [wbiasE, Finset.mul_sum, mul_comm, mul_assoc]
  · simp

theorem fderiv_Sa_one (c x : ℝ) (q : ℝ × (layered e wb).Param) :
    fderiv ℝ (Sa (wb := wb) he one_pos P c x) q = Lone he P c x := by
  rw [Sa_one_eq]
  exact ((Lone he P c x).hasFDerivAt.add_const _).fderiv

/-- **The bracket `[S_0, S_1] = n c ∂_σ`** for one layer of weights. -/
theorem lieBracket_Sa_one (hwb : wb) (c : ℝ) (q : ℝ × (layered e wb).Param) :
    lieBracket ℝ (Sa (wb := wb) he one_pos P c 0) (Sa he one_pos P c 1) q
      = ((P.natDegree : ℝ) * c, 0) := by
  rw [VectorField.lieBracket_eq]
  beta_reduce
  rw [fderiv_Sa_one, fderiv_Sa_one, Sa_one_eq, Sa_one_eq]
  simp only [map_add, Lone_apply, weight_field_one]
  have h0 : ∀ t : LayeredVertex e, (if t = (oI (wb := wb) he one_pos).1 then (0 : ℝ) else 0) = 0 :=
    fun t => by split_ifs <;> rfl
  simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_zero, Prod.snd_zero, Prod.snd_add, bias_add,
      bias_zero, zero_add, add_zero, sub_zero]
    simp [bias_field_one he P hwb]
  · simp

/-- **The base of the induction**: for one layer of weights the fields `Sa` have full rank at
every point. -/
theorem lieEval_Sa_eq_top_one (hwb : wb) (he0 : e 0 = 1) (hel : e (Fin.last 1) = 1) {c : ℝ}
    (hc : c ≠ 0) (hn : P.natDegree ≠ 0) (q : ℝ × (layered e wb).Param) :
    lieEval (Sa (wb := wb) he one_pos P c) q = ⊤ := by
  have hB : ∀ x, ContDiff ℝ ∞ (Sa (wb := wb) he one_pos P c x) := fun x =>
    contDiff_Sa he one_pos P c x
  refine eq_top_of_mem_of_map_snd ?_ ?_
  · have hbr := (LieSpan.bracket (LieSpan.gen (B := Sa (wb := wb) he one_pos P c) 0)
      (LieSpan.gen 1)).mem_lieEval q
    rw [lieBracket_Sa_one he P hwb c q] at hbr
    have hnc : (P.natDegree : ℝ) * c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) hc
    have := (lieEval (Sa (wb := wb) he one_pos P c) q).smul_mem ((P.natDegree : ℝ) * c)⁻¹ hbr
    rw [show ((1 : ℝ), (0 : (layered e wb).Param))
        = ((P.natDegree : ℝ) * c)⁻¹ • ((P.natDegree : ℝ) * c, (0 : (layered e wb).Param)) by
      rw [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ hnc, smul_zero]]
    exact this
  · have h := map_snd_lieEval_Sa he one_pos P he0 hel c q
    have htop : ((layered e wb).family (σP P) ∅).lieEval q.2 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (PolyBase.lieRank_one_layer he _ (Polynomial.differentiable P) q.2)
    rw [htop] at h
    exact h

end one

end PolyBias

end ConservationLaws
