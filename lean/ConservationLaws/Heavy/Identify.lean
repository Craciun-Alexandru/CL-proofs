/-
**Identification of the class-C network with the model without column** (blueprint `polynomial-heavy`
§5.1, last line: "The network `(1, d_1, d_2, …, 1)` of class C is `M_h(d_1, 0)`").

Network: `layered D False` with widths `D = (1, d₁, d₂, …, 1)` of depth `h + 2 ≥ 3`
(`D : Fin (h + 1 + 2) → ℕ`, `0 < h`), activation `σ = a z^n + c`. Its parameters are, through
the bijection `gD` of index sets,

* the first weights `w_i` (`iv i`), the second weights `W_{i,a}` (`iW i a`),
* the parameters `y` of the tail `layered (dt (dt D)) False` (`iq y`).

With `F = tailPoly (Pn a c n)` the polynomial of the tail (`F(Z; y) = H(σ(Z); y)`), the output at
the input `x` is `F(Z; y)` with `Z_a = Σ_i W_{i,a} (c + w_i^n t)`, `t = a x^n` (`pre_eq_eval`),
i.e. the output of `noColCore n c F` at `t = a x^n`. Hence (`coordEquiv_field`,
`lieDim_restrict_infinite`, since `x ↦ a x^n` takes infinitely many values) the Lie rank of the
network at `θ` is the `lieDim` of the coefficient fields of the model at the coordinates of `θ`
(`lieRank_eq_lieDim_model`), and `FR` of the model gives full rank of the network
(`exists_fullRank_of_FR`).
-/
import ConservationLaws.Heavy.IdentifyGen
import ConservationLaws.Heavy.AddNeuronNoCol
import ConservationLaws.Heavy.TailPoly
import ConservationLaws.Poly.Step

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Identify

open MvPolynomial PolySplit PolyNet PolyRead PolyStep Graph Finset Model Module
open scoped Classical ContDiff

variable {h : ℕ} {D : Fin (h + 1 + 2) → ℕ}

/-- The parameter index of the model for the network `D`. -/
abbrev JD (D : Fin (h + 1 + 2) → ℕ) : Type := Idx (dt D 0) (dt (dt D) 0) (TY (dt D) False)

variable (hD : ∀ ℓ, 0 < D ℓ) (hD0 : D 0 = 1)

/-- The index map from the model indices to the network indices. -/
def gD : JD D → (layered D False).Index
  | Sum.inl i => Sum.inl ⟨(inp hD0, ι D ⟨0, i⟩), rfl⟩
  | Sum.inr (Sum.inl (i, a)) => Sum.inl ⟨(ι D ⟨0, i⟩, ι D (ι (dt D) ⟨0, a⟩)), rfl⟩
  | Sum.inr (Sum.inr (Sum.inl e)) =>
      Sum.inl ⟨(ι D (ι (dt D) e.1.1), ι D (ι (dt D) e.1.2)),
        (hadj (d := D) (wb := False) _ _).1 ((hadj (d := dt D) (wb := False) _ _).1 e.2)⟩
  | Sum.inr (Sum.inr (Sum.inr b)) => b.2.1.elim

theorem ι_val (v : LayeredVertex (dt D)) : (ι D v).1.val = v.1.val + 1 := by simp [ι]

theorem gD_injective : Function.Injective (gD (D := D) hD0) := by
  intro j j' hjj
  rcases j with i | ⟨i, a⟩ | e | b <;> rcases j' with i' | ⟨i', a'⟩ | e' | b' <;>
    try exact b.2.1.elim
  all_goals try exact b'.2.1.elim
  all_goals simp only [gD, Sum.inl.injEq] at hjj
  all_goals replace hjj := congrArg Subtype.val hjj
  all_goals simp only [Prod.mk.injEq] at hjj
  · have := ι_injective hjj.2
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
    rw [this]
  · have := congrArg (fun v : LayeredVertex D => v.1.val) hjj.1
    simp [inp, ι] at this
  · have := congrArg (fun v : LayeredVertex D => v.1.val) hjj.1
    simp [inp, ι] at this
  · have := congrArg (fun v : LayeredVertex D => v.1.val) hjj.1
    simp [inp, ι] at this
  · have h1 := ι_injective hjj.1
    have h2 := ι_injective (ι_injective hjj.2)
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1 h2
    rw [h1, h2]
  · have := congrArg (fun v : LayeredVertex D => v.1.val) hjj.1
    simp [ι] at this
  · have := congrArg (fun v : LayeredVertex D => v.1.val) hjj.1
    simp [inp, ι] at this
  · have := congrArg (fun v : LayeredVertex D => v.1.val) hjj.1
    simp [ι] at this
  · have h1 := ι_injective (ι_injective hjj.1)
    have h2 := ι_injective (ι_injective hjj.2)
    have : e = e' := Subtype.ext (Prod.ext h1 h2)
    rw [this]

theorem gD_surjective : Function.Surjective (gD (D := D) hD0) := by
  rintro (⟨⟨u, v⟩, huv⟩ | b)
  · have huv' : u.1.val + 1 = v.1.val := huv
    by_cases hu0 : u.1 = 0
    · have hv : v.1 = (0 : Fin (h + 1 + 1)).succ := Fin.ext (by
        rw [Fin.val_succ]; rw [hu0] at huv'; simpa using huv'.symm)
      obtain ⟨i, rfl⟩ := eq_ι0 hv
      obtain rfl := eq_inp hD0 hu0
      exact ⟨Sum.inl i, rfl⟩
    · obtain ⟨u', rfl⟩ := mem_range_ι.mpr hu0
      have hv0 : v.1 ≠ 0 := fun e => by rw [e] at huv'; simp at huv'
      obtain ⟨v', rfl⟩ := mem_range_ι.mpr hv0
      have hadj' : (layered (dt D) False).adj u' v' := (hadj _ _).2 huv
      have hadj'' : u'.1.val + 1 = v'.1.val := hadj'
      by_cases hu0' : u'.1 = 0
      · obtain ⟨ℓ, i⟩ := u'
        simp only at hu0'
        subst hu0'
        have hv : v'.1 = (0 : Fin (h + 1)).succ := Fin.ext (by
          rw [Fin.val_succ]; simpa using hadj''.symm)
        obtain ⟨a, rfl⟩ := eq_ι0 (d := dt D) hv
        exact ⟨Sum.inr (Sum.inl (i, a)), rfl⟩
      · obtain ⟨u'', rfl⟩ := mem_range_ι.mpr hu0'
        have hv0' : v'.1 ≠ 0 := fun e => by rw [e] at hadj''; simp at hadj''
        obtain ⟨v'', rfl⟩ := mem_range_ι.mpr hv0'
        exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(u'', v''), (hadj _ _).2 hadj'⟩)), rfl⟩
  · exact b.2.1.elim

theorem gD_bijective : Function.Bijective (gD (D := D) hD0) :=
  ⟨gD_injective hD0, gD_surjective hD0⟩

/-- **The coordinates of the network**: `θ ↦ (w, W, y)`. -/
noncomputable def πD : (layered D False).Param ≃L[ℝ] (JD D → ℝ) :=
  coordEquiv (gD hD0) (gD_bijective hD0)

theorem πD_iv (θ : (layered D False).Param) (i : Fin (dt D 0)) :
    πD hD0 θ (iv i) = wt hD0 θ i := by
  simp only [πD, coordEquiv_apply, gD, iv, wt, weight]
  split_ifs with hc
  · rfl
  · exact absurd rfl hc

theorem πD_iW (θ : (layered D False).Param) (i : Fin (dt D 0)) (a : Fin (dt (dt D) 0)) :
    πD hD0 θ (iW i a) = weight (tP θ) ⟨0, i⟩ (ι (dt D) ⟨0, a⟩) := by
  rw [weight_tP]
  simp only [πD, coordEquiv_apply, gD, iW, weight]
  split_ifs with hc
  · rfl
  · exact absurd rfl hc

theorem πD_iq (θ : (layered D False).Param) (y : TY (dt D) False) :
    πD hD0 θ (iq y) = tP (tP θ) y := by
  rcases y with e | b
  · have e1 : tP (tP θ) (Sum.inl e) = weight (tP (tP θ)) e.1.1 e.1.2 := by
      simp [weight, e.2]
    rw [e1, weight_tP, weight_tP]
    simp only [πD, coordEquiv_apply, gD, iq, weight]
    split_ifs with hc
    · rfl
    · exact absurd ((hadj _ _).1 ((hadj _ _).1 e.2)) hc
  · exact b.2.1.elim

include hD in
/-- The first layer of the tail `layered (dt D)` at the input `A`. -/
theorem pre_tail_one (σ : ℝ → ℝ) (ϑ : (layered (dt D) False).Param) (A : Fin (dt D 0) → ℝ)
    (j : Fin (dt (dt D) 0)) :
    (layered (dt D) False).pre σ ϑ (tin A) (ι (dt D) ⟨0, j⟩) =
      ∑ i, weight ϑ ⟨0, i⟩ (ι (dt D) ⟨0, j⟩) * A i := by
  have h1 : (0 : Fin (h + 1 + 1)).val + 1 = (Fin.succ (0 : Fin (h + 1))).val := by simp
  show (layered (dt D) False).pre σ ϑ (tin A) ⟨Fin.succ (0 : Fin (h + 1)), j⟩ = _
  rw [layered.pre_eq_layer σ ϑ _ h1 j, bias_of_not_biased ϑ fun hb => hb.1, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hD) _).mpr rfl), tin_apply]
  rfl

variable (a c : ℝ) (n : ℕ)

/-- The tail polynomial `F(Z; y) = H(σ(Z); y)` of the network `D`, `σ = a z^n + c`. -/
noncomputable def FD : MvPolynomial (Fin (dt (dt D) 0) ⊕ TY (dt D) False) ℝ :=
  tailPoly (wb := False) (dt_pos hD) (PolyThin.Pn a c n)

/-- The model without column of the network `D`. -/
noncomputable def coreD : Core (dt D 0) (dt (dt D) 0) (TY (dt D) False) :=
  noColCore n c (FD hD a c n)

variable (hh : 0 < h)
include hh

/-- **The output of the network is the output of the model** at `t = a x^n`. -/
theorem pre_eq_eval (θ : (layered D False).Param) (x : ℝ) :
    (layered D False).pre (σP (PolyThin.Pn a c n)) θ (xs x) (ι D (oT hD)) =
      eval (πD hD0 θ) (((coreD hD a c n).subst (FD hD a c n)).eval (C (a * x ^ n))) := by
  set P := PolyThin.Pn a c n
  set t := a * x ^ n
  have hS := eval_ncS (m := dt D 0) n c (FD hD a c n) t (πD hD0 θ)
  rw [Core.subst_eval, eval_aeval_eq]
  erw [hS]
  rw [pre_ι hD _ θ (xs x) (v := oT hD) (by simp [oT])]
  rw [show oT hD = ι (dt D) (oT (dt_pos hD)) from rfl,
    pre_ι (dt_pos hD) _ (tP θ) _ (v := oT (dt_pos hD)) (by simp [oT]; omega)]
  have hA : Aof (σP P) (tP θ) (tin (Aof (σP P) θ (xs x))) =
      fun j => P.eval (ncZ n c t (πD hD0 θ) j) := by
    funext j
    rw [Aof, layered.act_layer_pos (dt_pos hD) _ _ _ _ (by simp [ι]), pre_tail_one hD,
      Aof_xs hD hD0]
    show P.eval _ = P.eval _
    congr 1
    simp only [ncZ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [πD_iW, πD_iv, bt, bias_of_not_biased θ fun hb => hb.1, add_zero]
    simp only [P, PolyThin.Pn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, t]
    ring
  rw [hA, ← tailPoly_eval]
  refine congrArg (fun z => eval z _) (funext fun b => ?_)
  rcases b with j | y
  · rfl
  · simp only [zy, Sum.elim_inr]
    rw [πD_iq]

variable {a} {n}

/-- **The Lie rank of the network is the `lieDim` of the coefficient fields of the model**
(blueprint `polynomial-heavy` §5.1), at the coordinates `πD θ` (`a ≠ 0`, `n ≠ 0`). -/
theorem lieRank_eq_lieDim_model (ha : a ≠ 0) (hn : n ≠ 0) (hDl : D (Fin.last (h + 1 + 1)) = 1)
    (θ : (layered D False).Param) :
    ((layered D False).family (σP (PolyThin.Pn a c n)) ∅).lieRank θ =
      lieDim (fun j : ℕ => polyEval ((coreD hD a c n).field j)) (πD hD0 θ) := by
  have hh' : 0 < h + 1 := by omega
  obtain ⟨τ, hτ⟩ : ∃ τ : ((layered D False).Input → ℝ) × (layered D False).Output → ℝ,
      τ = fun k => a * (k.1 (inpI hD hD0)) ^ n := ⟨_, rfl⟩
  have hrel : ∀ k p, πD hD0 (((layered D False).family (σP (PolyThin.Pn a c n)) ∅).gens k p) =
      polyEval (atField ((coreD hD a c n).subst (FD hD a c n)) (τ k)) (πD hD0 p + 0) := by
    rintro ⟨x, o⟩ p
    have ho := outF_eq hD hh' hDl o
    subst ho
    rw [add_zero, hτ]
    show πD hD0 (((layered D False).family (σP (PolyThin.Pn a c n)) ∅).field p x
      (outF hD hh')) = _
    conv_lhs => rw [x_eq hD hD0 x]
    exact coordEquiv_field (gD hD0) (gD_bijective hD0) (σP (PolyThin.Pn a c n)) _ _
      (((coreD hD a c n).subst (FD hD a c n)).eval (C (a * (x (inpI hD hD0)) ^ n)))
      (fun θ' => pre_eq_eval hD hD0 a c n hh θ' _) p
  have e1 := lieDim_eq_of_equiv (πD hD0) 0
    (B := ((layered D False).family (σP (PolyThin.Pn a c n)) ∅).gens)
    (B' := fun k => polyEval (atField ((coreD hD a c n).subst (FD hD a c n)) (τ k)))
    (fun k => (layered D False).contDiff_field (analyticOnNhd_poly (PolyThin.Pn a c n)) k.1 k.2)
    (fun k => contDiff_polyEval _) hrel θ
  rw [add_zero] at e1
  rw [Family.lieRank_eq, ← e1]
  have hS : (Set.range τ).Infinite := by
    refine (PolyThin.range_Pn_infinite (c := 0) ha hn).mono ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨(xs s, outF hD hh'), ?_⟩
    simp [hτ, xs]
  exact lieDim_restrict_infinite _ τ hS _

include hD0 in
/-- **`FR` of the model gives full rank of the network** (blueprint `polynomial-heavy` §5.1): if the
model without column of the network `D` (depth `≥ 3`, `σ = a z^n + c`, `a ≠ 0`, `n ≠ 0`) has
`FR`, the network has full Lie rank at some parameter. -/
theorem exists_fullRank_of_FR (ha : a ≠ 0) (hn : n ≠ 0) (hDl : D (Fin.last (h + 1 + 1)) = 1)
    (hFR : (coreD hD a c n).FR) :
    ∃ θ : (layered D False).Param,
      ((layered D False).family (fun z => a * z ^ n + c) ∅).lieRank θ =
        finrank ℝ (layered D False).Param := by
  obtain ⟨x, hx⟩ := hFR
  refine ⟨(πD hD0).symm x, ?_⟩
  rw [← PolyThin.σP_Pn, lieRank_eq_lieDim_model hD hD0 c hh ha hn hDl,
    ContinuousLinearEquiv.apply_symm_apply, hx, finrank_euclideanSpace]
  exact Fintype.card_congr (Equiv.ofBijective _ (gD_bijective hD0))

end Identify

end Heavy

end ConservationLaws
