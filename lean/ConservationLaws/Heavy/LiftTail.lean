/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Heavy.LiftTailPoly
import ConservationLaws.Heavy.A2
import ConservationLaws.Lift.TL
import ConservationLaws.Lift.GaugeLift
import ConservationLaws.ForMathlib.Cramer

/-!
# L(G): from closed rational forms to the lifted tail fields

Blueprint `polynomial-heavy` §4.5, first part of the proof of L(G): if the lifted fields
`T̃_A = (∇_ϑ G(A), κ (G_i(A))_i)` were rank-deficient on an open set of tail parameters, Lemma TL
(`LiftTL.exists_primitive_gen`) would give `l ≠ 0` and a smooth `Φ` with
`dΦ(∇_ϑ G(A)) = κ ∑_i l_i G_i(A)`, and Lemma RAT (`MvPolynomial.exists_closedForm_of_fderiv`)
a closed rational form `ω` over `ℝ(ϑ)` with `ω(∇_ϑ G(A)) = ∑_i lv_i G_i(A)`, `lv = κ l ≠ 0`.

`NoClosedLift`: no such form exists (the second part of the proof, by Lemma AN at
`A = s e_i`). `liftFull_of_noClosedLift` proves `LiftFull` from it and from the full rank of the
tail gradient fields; density comes from FR→ALG (`exists_frame_of_lieDim_eq`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace HeavyLG

open MvPolynomial PolySplit PolyRead Graph Finset Heavy HeavyA2 PolyBiasedNet Module Set
open scoped Classical ContDiff

/-! ### Generators -/

section gens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I J : Type*}

theorem lieSpan_mono_gens {B : I → E → E} {B' : J → E → E} (h : ∀ k, ∃ j, B k = B' j)
    {Y : E → E} (hY : LieSpan B Y) : LieSpan B' Y := by
  induction hY with
  | gen k => obtain ⟨j, hj⟩ := h k; rw [hj]; exact .gen j
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | smul c _ ih => exact ih.smul c
  | bracket _ _ ih₁ ih₂ => exact ih₁.bracket ih₂

theorem lieDim_eq_of_gens {B : I → E → E} {B' : J → E → E} (h : ∀ k, ∃ j, B k = B' j)
    (h' : ∀ j, ∃ k, B' j = B k) (p : E) : lieDim B p = lieDim B' p := by
  have e : lieEval B p = lieEval B' p := by
    unfold lieEval
    congr 1
    ext v
    exact ⟨fun ⟨Y, hY, hv⟩ => ⟨Y, lieSpan_mono_gens h hY, hv⟩,
      fun ⟨Y, hY, hv⟩ => ⟨Y, lieSpan_mono_gens h' hY, hv⟩⟩
  unfold lieDim; rw [e]

end gens

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
  (hdl : d (Fin.last (h + 1)) = 1) (P : Polynomial ℝ) (κ : ℝ)

include hdl in
/-- The tail gradient fields at all inputs are the fields `∇_ϑ G(A)`. -/
theorem lieRank_tail (ϑ : (layered (dt d) True).Param) :
    ((layered (dt d) True).family (σP P) ∅).lieRank ϑ =
      lieDim (fun A => gradT (wb := True) hd hh P A) ϑ := by
  rw [Family.lieRank_eq]
  refine lieDim_eq_of_gens (fun k => ?_) (fun A => ⟨(tin A, outT hd hh), rfl⟩) ϑ
  obtain ⟨x, o⟩ := k
  refine ⟨fun j => x ⟨⟨0, j⟩, (layered.isInput_iff (dt_pos hd) _).2 rfl⟩, ?_⟩
  have hx : x = tin fun j => x ⟨⟨0, j⟩, (layered.isInput_iff (dt_pos hd) _).2 rfl⟩ := by
    funext u
    have hu := (layered.isInput_iff (dt_pos hd) u.1).1 u.2
    have hu' : u.1.1 = 0 := Fin.ext hu
    simp only [tin, hu', dite_true]
    congr 1
    obtain ⟨⟨ℓ, k⟩, hk⟩ := u
    simp only at hu'
    subst hu'
    rfl
  have ho : o = outT hd hh := by
    obtain ⟨v, hv⟩ := o
    have hv' := (layered.isOutput_iff (dt_pos hd) hh v).1 hv
    apply Subtype.ext
    show v = oT hd
    obtain ⟨ℓ, k⟩ := v
    simp only at hv'
    have hl : ℓ = Fin.last h := Fin.ext hv'
    subst hl
    have hk : k.val = 0 := by
      have e : dt d (Fin.last h) = 1 := by simpa [dt] using hdl
      have h2 : (k : ℕ) < 1 := lt_of_lt_of_eq k.isLt e
      omega
    simp only [oT]
    congr 1
    exact Fin.ext hk
  funext θ
  simp only [Family.gens]
  rw [← hx, ← ho]

/-! ### TL and RAT -/

/-- **No closed rational lift** (the second part of the proof of L(G), blueprint `polynomial-heavy`
§4.5): a closed rational form `ω` over `ℝ(ϑ)` with `ω(∇_ϑ G(A)) = ∑_i lv_i G_i(A)` for all `A`
has `lv = 0`. -/
def NoClosedLift : Prop :=
  ∀ w : TY d True → FractionRing (MvPolynomial (TY d True) ℝ), IsClosedForm w →
    ∀ lv : Fin (dt d 0) → ℝ, (∀ A, w ⬝ᵥ polyField (Xp hd P A) =
      algebraMap (MvPolynomial (TY d True) ℝ) _ (∑ i, C (lv i) * Gp hd P i A)) → lv = 0

theorem clm_sum {m : ℕ} (l : (Fin m → ℝ) →L[ℝ] ℝ) (v : Fin m → ℝ) :
    l v = ∑ i, v i * l (Pi.single i 1) := by
  conv_lhs => rw [show v = ∑ i, v i • (Pi.single i 1 : Fin m → ℝ) by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum]

theorem mapField_real {σ : Type*} [Fintype σ] (Q : σ → MvPolynomial σ ℝ) : mapField ℝ Q = Q := by
  funext i; simp [mapField, Algebra.algebraMap_self, map_id]

/-- The coordinates as a continuous linear equivalence. -/
noncomputable abbrev crdL : (layered (dt d) True).Param ≃L[ℝ] (TY d True → ℝ) :=
  EuclideanSpace.equiv _ ℝ

include hdl in
/-- **L(G) from `NoClosedLift`** (blueprint `polynomial-heavy` §4.5, Lemmas TL and RAT): if the tail
gradient fields have full rank, `NoClosedLift` gives full rank of the lifted fields on a dense
set. -/
theorem liftFull_of_noClosedLift (hκ : κ ≠ 0) (hT : TailFull d P) (hN : NoClosedLift hd P) :
    LiftFull (wb := True) hd hh P κ := by
  obtain ⟨ϑ₀, hϑ₀⟩ := hT
  rw [lieRank_tail hd hh hdl P] at hϑ₀
  have hcard : finrank ℝ (layered (dt d) True).Param = Fintype.card (TY d True) :=
    finrank_euclideanSpace
  have hrel : ∀ A ϑ, crdL (gradT hd hh P A ϑ) = polyEval (Xp hd P A) (crdL ϑ) := fun A ϑ => by
    funext l; exact (eval_Xp hd hh P A ϑ l).symm
  have hX0 : lieDim (fun A => polyEval (Xp hd P A)) (crdL ϑ₀) = Fintype.card (TY d True) := by
    have := lieDim_eq_of_equiv (crdL (d := d)) 0 (fun A => contDiff_gradT hd hh P A)
      (fun A => contDiff_polyEval _) (fun A p => by rw [add_zero, hrel]) ϑ₀
    rw [add_zero] at this
    rw [this, hϑ₀, hcard]
  obtain ⟨Z, hZl, -, hZdet⟩ := exists_frame_of_lieDim_eq hX0
  have hfullO : ∀ x, eval x (Matrix.of Z).det ≠ 0 →
      lieDim (fun A => polyEval (Xp hd P A)) x = Fintype.card (TY d True) := by
    intro x hx
    have hM : (Matrix.of fun a i => eval x (Z a i)).det ≠ 0 := by
      rw [RingHom.map_det] at hx; convert hx using 2; ext a i; rfl
    have hli : LinearIndependent ℝ fun a => polyEval (Z a) x :=
      Matrix.linearIndependent_rows_of_det_ne_zero hM
    let v : TY d True → lieEval (fun A => polyEval (Xp hd P A)) x :=
      fun a => ⟨_, (hZl a).mem_lieEval x⟩
    have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (Submodule.subtype _) hli
    apply le_antisymm
    · calc lieDim _ x ≤ finrank ℝ (TY d True → ℝ) := Submodule.finrank_le _
        _ = Fintype.card (TY d True) := Module.finrank_fintype_fun_eq_card ℝ
    · exact hv.fintype_card_le_finrank
  have hFR : FieldFullRank (fun A => polyField (Xp hd P A)) := by
    have := fieldFullRank_of_lieDim_eq hX0 ℝ
    simpa only [mapField_real] using this
  by_contra hcon
  simp only [LiftFull, not_forall, not_exists, not_and, not_le] at hcon
  obtain ⟨V, hVo, hVne, hV⟩ := hcon
  set V' : Set (TY d True → ℝ) := crdL.symm ⁻¹' V with hV'
  have hV'o : IsOpen V' := hVo.preimage (crdL (d := d)).symm.continuous
  have hV'ne : V'.Nonempty := by
    obtain ⟨ϑ, hϑ⟩ := hVne
    exact ⟨crdL ϑ, by simpa [hV'] using hϑ⟩
  have hdetne : (Matrix.of Z).det ≠ 0 := fun h0 => hZdet (by rw [h0, map_zero])
  set O : Set (TY d True → ℝ) := V' ∩ {x | eval x (Matrix.of Z).det ≠ 0} with hO
  have hOo : IsOpen O :=
    hV'o.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hOne : O.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := exists_eval_ne_zero_of_open hV'o hV'ne hdetne
    exact ⟨x, hx, hx'⟩
  set X' : (Fin (dt d 0) → ℝ) → (TY d True → ℝ) → (TY d True → ℝ) :=
    fun A => polyEval (Xp hd P A) with hX'
  set φ' : (Fin (dt d 0) → ℝ) → (TY d True → ℝ) → (Fin (dt d 0) → ℝ) :=
    fun A x i => κ * eval x (Gp hd P i A) with hφ'
  have hXc : ∀ A, ContDiff ℝ ∞ (X' A) := fun A => contDiff_polyEval _
  have hφc : ∀ A, ContDiff ℝ ∞ (φ' A) := fun A =>
    contDiff_pi.2 fun i => contDiff_const.mul (contDiff_eval _)
  have hlift : ∀ ϑ, lieDim (LiftTL.transLift X' φ') (crdL ϑ, 0) =
      lieDim (liftF (wb := True) hd hh P κ) (ϑ, 0) := by
    intro ϑ
    have := lieDim_eq_of_equiv ((crdL (d := d)).prodCongr (ContinuousLinearEquiv.refl ℝ
      (Fin (dt d 0) → ℝ))) 0 (fun A => contDiff_liftF hd hh P κ A)
      (fun A => LiftTL.contDiff_transLift hXc hφc A) (fun A p => by
        rw [add_zero]
        refine Prod.ext ?_ ?_
        · exact hrel A p.1
        · funext i
          simp only [ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
            liftF, LiftTL.transLift, hφ']
          rw [← eval_Gp hd hh P i A p.1]
          rfl) (ϑ, 0)
    simpa using this
  obtain ⟨O', hO'O, hO'ne, hO'o, l, hl0, Φ, hΦ, hΦX⟩ :=
    LiftTL.exists_primitive_gen (X := X') (φ := φ') hXc hφc hOo hOne
      (fun b hb => by rw [hfullO b hb.2, Module.finrank_fintype_fun_eq_card])
      (fun b hb => by
        have e : b = crdL (crdL.symm b) := (ContinuousLinearEquiv.apply_symm_apply _ b).symm
        rw [e, hlift]
        have := hV _ hb.1
        rw [Module.finrank_prod, hcard, Module.finrank_fintype_fun_eq_card] at this
        rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card])
  set lv : Fin (dt d 0) → ℝ := fun i => κ * l (Pi.single i 1) with hlv
  have hval : ∀ A, ∀ x ∈ O', fderiv ℝ Φ x (polyEval (Xp hd P A) x) =
      eval x (∑ i, C (lv i) * Gp hd P i A) := by
    intro A x hx
    rw [hΦX A x hx, clm_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hφ', hlv, map_mul, eval_C]
    ring
  obtain ⟨Δ, N, -, hcl, hω, -⟩ := exists_closedForm_of_fderiv hFR
    (fun A => ∑ i, C (lv i) * Gp hd P i A) hO'o hO'ne (contDiffOn_infty.1 hΦ 2) hval
  have hlv0 := hN _ hcl lv hω
  apply hl0
  ext v
  rw [clm_sum]
  show _ = (0 : ℝ)
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun hlv0 i
  simp only [hlv, Pi.zero_apply, mul_eq_zero, hκ, false_or] at this
  simp [this]

/-- `NoClosedLift` for all biased tails of depth `≥ 2` and `σ = a X^n + c` (named hypothesis). -/
def NCL : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (a c : ℝ) (n : ℕ), 2 ≤ h →
    d (Fin.last (h + 1)) = 1 → a ≠ 0 → c ≠ 0 → 2 ≤ n → NoClosedLift hd (Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)

theorem LG_of_NCL (H : NCL) : LG := fun h d hd hh a c n h2 hdl ha hc hn2 hT =>
  liftFull_of_noClosedLift hd hh hdl _ (-c) (neg_ne_zero.2 hc) hT (H h d hd a c n h2 hdl ha hc hn2)

/-- **`polyShiftedPowerBiased` from `NoClosedLift`.** -/
theorem polyShiftedPowerBiased_of_NCL (H : NCL) : AnalyticStatement.polyShiftedPowerBiased :=
  polyShiftedPowerBiased_of_LG (LG_of_NCL H)

end HeavyLG

end ConservationLaws
