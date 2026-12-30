/-
Reading the constant frame on the network (blueprint `polynomial`, Step N3):
if at the slow point `y = (b, ϑ)` the Krylov condition and the nondegeneracy conditions on
`G_i` hold, every covector annihilating the vertical space `E(0, y)` annihilates the bias
directions `(e_r, 0)` and all tail gradients `(0, ∇_ϑ f_ϑ(A))` (`lam_targets`). The proof is
Lemma CF (`ConstFrame.exists_symm`) followed by Lemma R (`Reading.reading`).
-/
import ConservationLaws.Poly.Net
import ConservationLaws.Poly.Reading
import ConservationLaws.Poly.ConstFrame

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyRead

open PolySplit PolyFrame PolyLine PolyNet Graph Graph.Bi Finset Module Polynomial
open scoped Classical Topology ContDiff Matrix

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-! ### The tail input is linear in `A` -/

theorem tin_add (A B : Fin (dt d 0) → ℝ) : tin (wb := wb) (A + B) = tin A + tin B := by
  funext u; simp only [tin, Pi.add_apply]; split_ifs <;> simp

theorem tin_smul (c : ℝ) (A : Fin (dt d 0) → ℝ) : tin (wb := wb) (c • A) = c • tin A := by
  funext u; simp only [tin, Pi.smul_apply]; split_ifs <;> simp

theorem update_eq {n : ℕ} (A : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    Function.update A i x = Function.update A i 0 + x • Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem tin_update (A : Fin (dt d 0) → ℝ) (k : Fin (dt d 0)) (x : ℝ) :
    tin (wb := wb) (Function.update A k x)
      = tin (Function.update A k 0) + x • tin (Pi.single k 1) := by
  rw [update_eq A k x, tin_add, tin_smul]

/-! ### `G_i` and `R` are separately polynomial -/

/-- The activation of a polynomial. -/
abbrev σP (P : ℝ[X]) : ℝ → ℝ := fun z => P.eval z

theorem polyLe_of_sepPoly {f : ℝ → ℝ} {N : ℕ} (hf : PolyLe f N) : ∃ p : ℝ[X], ∀ x, f x = p.eval x :=
  let ⟨p, _, hp⟩ := hf; ⟨p, hp⟩

theorem sepPoly_Gi (hd : ∀ ℓ, 0 < d ℓ) (P : ℝ[X]) (ϑ : (layered (dt d) wb).Param)
    (i : Fin (dt d 0)) :
    Reading.SepPoly (fun A => Gi hd (σP P) ϑ (tin (wb := wb) A) i) := by
  intro A k
  choose N hN using fun t : LayeredVertex (dt d) =>
    exists_polyLe_back (G := layered (dt d) wb) P (oT hd) t
  have hb : ∀ t, PolyLe (fun x => (layered (dt d) wb).back (σP P) ϑ
      (tin (Function.update A k x)) (oT hd) t) (∑ t, N t) := fun t => by
    have := hN t ϑ (tin (Function.update A k 0)) (tin (Pi.single k 1))
    have e : (fun x => (layered (dt d) wb).back (σP P) ϑ (tin (Function.update A k x)) (oT hd) t)
        = fun x => (layered (dt d) wb).back (σP P) ϑ
          (tin (Function.update A k 0) + x • tin (Pi.single k 1)) (oT hd) t := by
      funext x; rw [tin_update]
    rw [e]
    exact this.mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  have := PolyLe.sum Finset.univ fun t _ => (hb t).const_mul (weight ϑ ⟨0, i⟩ t)
  exact polyLe_of_sepPoly this

theorem lin_eq_sum {ι : Type*} [Fintype ι] (lam : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ ι) : lam x = ∑ i, x i * lam (EuclideanSpace.single i 1) := by
  conv_lhs => rw [euclid_sum x]
  simp [map_sum]

theorem sepPoly_R (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (P : ℝ[X]) (ϑ : (layered (dt d) wb).Param)
    (lam : (layered (dt d) wb).Param →L[ℝ] ℝ) :
    Reading.SepPoly (fun A => lam (((layered (dt d) wb).family (σP P) ∅).field ϑ
      (tin (wb := wb) A) (outT hd hh))) := by
  intro A k
  obtain ⟨N, hN⟩ := exists_polyLe_field (G := layered (dt d) wb) P
  have hc : ∀ i, PolyLe (fun x => ((layered (dt d) wb).family (σP P) ∅).field ϑ
      (tin (Function.update A k x)) (outT hd hh) i) N := fun i => by
    have := hN ϑ (tin (Function.update A k 0)) (tin (Pi.single k 1)) (outT hd hh) i
    have e : (fun x => ((layered (dt d) wb).family (σP P) ∅).field ϑ
        (tin (Function.update A k x)) (outT hd hh) i) = fun x =>
          ((layered (dt d) wb).family (σP P) ∅).field ϑ
          (tin (Function.update A k 0) + x • tin (Pi.single k 1)) (outT hd hh) i := by
      funext x; rw [tin_update]
    rw [e]
    exact this
  have := PolyLe.sum Finset.univ fun i _ =>
    ((hc i).mul (polyLe_const (lam (EuclideanSpace.single i 1))))
  obtain ⟨p, hp⟩ := polyLe_of_sepPoly this
  exact ⟨p, fun x => by
    show lam _ = _
    exact (lin_eq_sum _ _).trans (by convert hp x)⟩

/-! ### The fields `g` and `q` in terms of the tail -/

section formulas

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
include hσ

theorem gN_eq (v : Vt d) (y : Yt d wb) :
    gN hd hd0 hh σ (v, y) = fun i => deriv σ (v i + bfull y.1 i)
      * Gi hd σ y.2 (tin fun j => σ (v j + bfull y.1 j)) i := by
  have hu : u1 hd0 (Φ hd0 v y) 1 = fun i => v i + bfull y.1 i := by
    funext i; simp [u1, wt_Φ, bt_eq_bfull, btY_Φ]
  simp only [gN, F]
  rw [wt_field hd hd0 hh hσ, hu, tP_Φ hd hd0]
  funext i; simp [gf]

theorem qN_eq (v : Vt d) (y : Yt d wb) :
    qN hd hd0 hh σ (v, y) = (fun r => deriv σ (v r.1 + bfull y.1 r.1)
      * Gi hd σ y.2 (tin fun j => σ (v j + bfull y.1 j)) r.1,
      ((layered (dt d) wb).family σ ∅).field y.2 (tin fun j => σ (v j + bfull y.1 j))
        (outT hd hh)) := by
  have hu : u1 hd0 (Φ hd0 v y) 1 = fun i => v i + bfull y.1 i := by
    funext i; simp [u1, wt_Φ, bt_eq_bfull, btY_Φ]
  simp only [qN, F]
  refine Prod.ext ?_ ?_
  · funext r
    simp only [btY]
    rw [bt_field hd hd0 hh hσ, hu, tP_Φ hd hd0]
    show (if wb then _ else _) = _
    rw [if_pos r.2]
    rfl
  · rw [tP_field hd hd0 hh hσ, hu, tP_Φ hd hd0]
    rfl

end formulas

/-! ### The reading -/

section reading

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- The Krylov condition at the slow point `y`: the vectors `(-L)^j e`, `e = g(0, y)`,
`L = D_v g(0, y)`, span `ℝ^{d_1}`. -/
def Kry (y : Yt d wb) : Prop :=
  Submodule.span ℝ (Set.range fun j : ℕ =>
    ((-fderiv ℝ (fun w => gN hd hd0 hh (σP P) (w, y)) 0) ^ j) (gN hd hd0 hh (σP P) (0, y))) = ⊤

/-- The constant frame at the slow point `y` (the conclusion of Step N2): the Lie algebra of the
frozen system at `y` contains fields `(c_j, Ω_j v)` with `(c_j)` a basis of `ℝ^{d_1}`. -/
def Frm (y : Yt d wb) : Prop :=
  ∃ (n : ℕ) (c : Basis (Fin n) ℝ (Vt d)) (Ω : Fin n → Vt d →L[ℝ] Yt d wb),
    ∀ j, LieSpan (aux (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) y) (ConstFrame.frameField c Ω j)

/-- Step N2 with `s = 2`: the Krylov condition gives the constant frame. -/
theorem frm_of_kry (y : Yt d wb) (hK : Kry hd hd0 hh P y) : Frm hd hd0 hh P y := by
  obtain ⟨N, hN2, hpoly⟩ := hpoly_net (wb := wb) hd hd0 hh P
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  exact exists_frame hga.contDiff hqa.contDiff hpoly hN2 y hK

/-- The nondegeneracy conditions of Lemma R on the functions `G_i(A)` of the tail at `ϑ`. -/
def Gne (ϑ : (layered (dt d) wb).Param) : Prop :=
  (∀ i, ∃ A, Gi hd (σP P) ϑ (tin A) i ≠ 0) ∧
    (P.natDegree = 2 → ∀ i k, i ≠ k → ∃ A, Gi hd (σP P) ϑ (tin A) i + Gi hd (σP P) ϑ (tin A) k ≠ 0)

theorem good_aux {g : Vt d × Yt d wb → Vt d} {q : Vt d × Yt d wb → Yt d wb}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hq : AnalyticOnNhd ℝ q Set.univ) (y : Yt d wb) (t : ℝ) :
    ConstFrame.Good (aux g q y t) := by
  refine ⟨fun p _ => ?_, fun p q' => rfl⟩
  have hl : AnalyticAt ℝ (fun p : Vt d × Yt d wb => (t • p.1, y)) p :=
    ((analyticAt_fst.const_smul (c := t))).prod analyticAt_const
  exact ((hg _ (Set.mem_univ _)).comp hl |>.const_smul (c := t)).prod
    ((hq _ (Set.mem_univ _)).comp hl)

theorem bilin_eq {n : ℕ} (B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (v w : Fin n → ℝ) :
    B v w = ∑ i, ((Matrix.of fun i j => B (Pi.single j 1) (Pi.single i 1)) *ᵥ v) i * w i := by
  rw [LinearMap.pi_apply_eq_sum_univ (B v) w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm, Matrix.mulVec, dotProduct]
  congr 1
  have := LinearMap.pi_apply_eq_sum_univ (B.flip (fun j => if i = j then 1 else 0)) v
  simp only [LinearMap.flip_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k; simp [Pi.single_apply, eq_comm]
  have e2 : (fun k => if i = k then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext k; simp [Pi.single_apply, eq_comm]
  rw [e1, e2, smul_eq_mul, mul_comm]
  rfl

theorem lam_split (lam : Yt d wb →L[ℝ] ℝ) (a : FB d wb → ℝ) (η : (layered (dt d) wb).Param) :
    lam (a, η) = ∑ r, a r * lam (Pi.single r 1, 0) + lam (0, η) := by
  have e : ((a, η) : Yt d wb) = (a, 0) + (0, η) := by simp
  rw [e, map_add]
  congr 1
  have := LinearMap.pi_apply_eq_sum_univ
    ((lam : Yt d wb →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ (FB d wb → ℝ) _)) a
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, ContinuousLinearMap.coe_coe] at this
  rw [this]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : (fun k : FB d wb => if r = k then (1 : ℝ) else 0) = Pi.single r 1 := by
    funext k; simp [Pi.single_apply, eq_comm]
  rw [e1, smul_eq_mul]

theorem sum_FB (β' : FB d wb → ℝ) (f : Fin (dt d 0) → ℝ) :
    ∑ r : FB d wb, f r.1 * β' r = ∑ i, (if hw : wb then β' ⟨i, hw⟩ else 0) * f i := by
  by_cases hw : wb
  · rw [← (Equiv.subtypeUnivEquiv (p := fun _ : Fin (dt d 0) => wb) fun _ => hw).sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [hw, mul_comm]
  · have : IsEmpty (FB d wb) := ⟨fun r => hw r.2⟩
    simp [hw]

/-- **Step N3 of the blueprint** (Lemma CF followed by Lemma R): at a slow point `y` with a
constant frame and the nondegeneracy conditions, a covector annihilating the vertical space
`E(0, y)` annihilates the bias directions and the tail gradients. -/
theorem lam_targets (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, (wb ∨ z₀ = 0) → P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀))
    (y : Yt d wb) (hK : Frm hd hd0 hh P y) (hG : Gne hd P y.2) (lam : Yt d wb →L[ℝ] ℝ)
    (hlam : ∀ η ∈ TwoScale.vertSp (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) 0 y,
      lam η = 0) :
    (∀ r : FB d wb, lam (Pi.single r 1, 0) = 0) ∧
      ∀ A, lam (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh)) = 0 := by
  have hσ : Differentiable ℝ (σP P) := Polynomial.differentiable P
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  obtain ⟨n, c, Ω, hC⟩ := hK
  haveI : Nonempty (Fin (dt d 0)) := ⟨⟨0, hd 1⟩⟩
  haveI : Nonempty (Fin n) := c.index_nonempty
  obtain ⟨B, hBs, hB⟩ := ConstFrame.exists_symm c Ω (fun t => good_aux hga hqa y t) hC 0 lam hlam
  have h1 : ∀ v, B v (gN hd hd0 hh (σP P) (v, y)) + lam (qN hd hd0 hh (σP P) (v, y)) = 0 :=
    fun v => by simpa [aux, TwoScale.auxField, Pf, Qf] using hB 1 v
  set b := bfull y.1 with hb
  set M : Matrix (Fin (dt d 0)) (Fin (dt d 0)) ℝ :=
    Matrix.of fun i j => B (Pi.single j 1) (Pi.single i 1) with hM
  set β : Fin (dt d 0) → ℝ := fun i => if hw : wb then lam (Pi.single ⟨i, hw⟩ 1, 0) else 0
    with hβ
  set G : Fin (dt d 0) → (Fin (dt d 0) → ℝ) → ℝ := fun i A => Gi hd (σP P) y.2 (tin A) i with hG'
  set R : (Fin (dt d 0) → ℝ) → ℝ :=
    fun A => lam (0, ((layered (dt d) wb).family (σP P) ∅).field y.2 (tin A) (outT hd hh))
    with hR
  have hid : Reading.Ident P b β M G R := by
    intro z
    have := h1 z
    rw [gN_eq hd hd0 hh hσ, qN_eq hd hd0 hh hσ, lam_split, bilin_eq] at this
    have hs := sum_FB (fun r => lam (Pi.single r 1, 0)) (fun i => deriv (σP P) (z i + bfull y.1 i)
      * Gi hd (σP P) y.2 (tin fun j => σP P (z j + bfull y.1 j)) i)
    rw [hs] at this
    rw [← this]
    simp only [Polynomial.deriv, hG', hR, hM, hβ, hb]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, add_mul, mul_assoc, mul_assoc]
    rfl
  have hsymm : ∀ i k, M i k = M k i := fun i k => by simp [hM, hBs]
  have hnot' : ∀ i, M i i ≠ 0 → P ≠ C P.leadingCoeff * (X - C (b i - β i / M i i)) ^ P.natDegree
      + C (P.eval (b i - β i / M i i)) := fun i _ => hnot _ (by
        by_cases hw : wb
        · exact Or.inl hw
        · right
          simp [hb, hβ, bfull, hw])
  obtain ⟨-, hβ0, hR0⟩ := Reading.reading rfl hn2
    (fun k => sepPoly_Gi hd P y.2 k) (sepPoly_R hd hh P y.2 (lam.comp (ContinuousLinearMap.inr ℝ _ _))) hid hsymm hG.1 hG.2 hnot'
  refine ⟨fun r => ?_, hR0⟩
  have := congrFun hβ0 r.1
  simpa [hβ, r.2] using this

end reading

end PolyRead

end ConservationLaws
