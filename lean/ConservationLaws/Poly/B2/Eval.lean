/-
WP-B1 of the blueprint `polynomial-b2` (§9, `PolyFieldEval`): the words of the polynomial
frozen system evaluate to elements of the Lie algebra of the smooth frozen system
`TwoScale.auxField (Pf g) (Qf q) y`.

Setting: `Y` a normed space with coordinates `ey : Y ≃L[ℝ] (ι → ℝ)`; smooth maps
`gf : (Fin n → ℝ) × Y → (Fin n → ℝ)`, `qf : (Fin n → ℝ) × Y → Y` represented by polynomials
`g : Fin n → ℝ[v, y]`, `q : ι → ℝ[v, y]` (`Rep`). A polynomial field `W = (f, g)` gives at the
slow point `y` the smooth field `evW W y (v, η) = (f(v, y), ey⁻¹ g(v, y))` (independent of `η`).

* `scale_eval`: `p(t v, y) = Σ_{k ≤ D} t^k (hc_k p)(v, y)` (homogeneous components in `v`).
* `lieBracket_evW`: Mathlib's Lie bracket of evaluated fields is the evaluation of `bracket`.
* `Rep.lieSpan_evW`: for every word `W`, `evW W y ∈ Lie{A^y_t}`; hence
  `Rep.evW_mem_lieEval`: `evW W y (v, 0) ∈ ev_{(v, 0)} Lie{A^y}`.
-/
import ConservationLaws.Poly.B2.FastWords
import ConservationLaws.Poly.Frame
import ConservationLaws.ForMathlib.PolyFieldEval

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset PolyFrame
open scoped ContDiff

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The coordinates `(v, y)` of a point. -/
def vy (v : Fin n → ℝ) (yc : ι → ℝ) : Fin n ⊕ ι → ℝ := Sum.elim v yc

/-! ### Homogeneous components and scaling -/

theorem weight_vwt (d : Fin n ⊕ ι →₀ ℕ) : Finsupp.weight vwt d = ∑ i, (d (Sum.inl i) : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [vwt]

theorem weight_vwt_le (d : Fin n ⊕ ι →₀ ℕ) :
    Finsupp.weight vwt d ≤ ((d.sum fun _ e => e : ℕ) : ℤ) := by
  rw [weight_vwt, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  push_cast
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem weight_vwt_nonneg (d : Fin n ⊕ ι →₀ ℕ) : 0 ≤ Finsupp.weight vwt d := by
  rw [weight_vwt]; positivity

theorem hc_eq_zero_of_lt {p : A n ι} {k : ℤ} (h : (p.totalDegree : ℤ) < k ∨ k < 0) :
    hc k p = 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hd
  · by_contra hc0
    have h1 := le_totalDegree (mem_support_iff.mpr hc0)
    have h2 := weight_vwt_le d
    have h3 := weight_vwt_nonneg d
    omega
  · rfl

theorem eval_scale_of_hom {p : A n ι} {k : ℕ} (hp : IsWeightedHomogeneous vwt p k) (t : ℝ)
    (v : Fin n → ℝ) (yc : ι → ℝ) : eval (vy (t • v) yc) p = t ^ k * eval (vy v yc) p := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hp (mem_support_iff.mp hd)
  rw [weight_vwt] at hw
  have hk : ∑ i, d (Sum.inl i) = k := by exact_mod_cast hw
  simp only [Fintype.prod_sum_type, vy, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

theorem sum_hc {p : A n ι} {D : ℕ} (hD : p.totalDegree ≤ D) :
    ∑ k ∈ range (D + 1), hc (k : ℤ) p = p := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_weightedHomogeneousComponent]
  by_cases hc0 : p.coeff d = 0
  · simp [hc0]
  · have h1 := le_totalDegree (mem_support_iff.mpr hc0)
    have h2 := weight_vwt_le d
    have h3 := weight_vwt_nonneg d
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Finsupp.weight vwt d = m := ⟨(Finsupp.weight vwt d).toNat, by omega⟩
    rw [Finset.sum_eq_single m]
    · simp [hm]
    · intro b _ hb
      rw [if_neg]
      intro e
      apply hb
      exact_mod_cast e.symm.trans hm
    · intro hm'; exfalso; apply hm'; rw [mem_range]; omega

/-- **Scaling in `v`**: `p(t v, y) = Σ_{k ≤ D} t^k (hc_k p)(v, y)`. -/
theorem scale_eval {p : A n ι} {D : ℕ} (hD : p.totalDegree ≤ D) (t : ℝ) (v : Fin n → ℝ)
    (yc : ι → ℝ) :
    eval (vy (t • v) yc) p = ∑ k ∈ range (D + 1), t ^ k * eval (vy v yc) (hc (k : ℤ) p) := by
  conv_lhs => rw [← sum_hc hD]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ =>
    eval_scale_of_hom (weightedHomogeneousComponent_isWeightedHomogeneous _ _) t v yc

/-! ### Evaluated fields -/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ey : Y ≃L[ℝ] (ι → ℝ))

/-- The smooth field of a polynomial field at the slow point `y`. -/
noncomputable def evW (W : PField n ι) (y : Y) (p : (Fin n → ℝ) × Y) : (Fin n → ℝ) × Y :=
  (fun i => eval (vy p.1 (ey y)) (W.1 i), ey.symm fun j => eval (vy p.1 (ey y)) (W.2 j))

/-- The derivative of `p ↦ r(p.1, y)`. -/
theorem hasFDerivAt_evalv (r : A n ι) (y : Y) (p : (Fin n → ℝ) × Y) :
    HasFDerivAt (fun p : (Fin n → ℝ) × Y => eval (vy p.1 (ey y)) r)
      (∑ j : Fin n, eval (vy p.1 (ey y)) (pderiv (Sum.inl j) r) •
        (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) Y)) p := by
  set L : (Fin n → ℝ) × Y →L[ℝ] (Fin n ⊕ ι → ℝ) :=
    ContinuousLinearMap.pi fun x => Sum.elim (fun i => (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) Y)) (fun _ => 0) x with hL
  have hc : (fun p : (Fin n → ℝ) × Y => vy p.1 (ey y)) = fun p => L p + vy 0 (ey y) := by
    funext p; funext x; rcases x with i | j <;> simp [hL, vy]
  have h1 : HasFDerivAt (fun p : (Fin n → ℝ) × Y => vy p.1 (ey y)) L p := by
    rw [hc]; exact (L.hasFDerivAt).add_const _
  have h2 := (MvPolynomial.hasFDerivAt_eval r (vy p.1 (ey y))).comp p h1
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  simp [hL, MvPolynomial.evalFDeriv_apply, Fintype.sum_sum_type, mul_comm]

theorem fderiv_evW_apply (W : PField n ι) (y : Y) (p a : (Fin n → ℝ) × Y) :
    fderiv ℝ (evW ey W y) p a = (fun i => eval (vy p.1 (ey y)) (dv (fun j => C (a.1 j)) (W.1 i)),
      ey.symm fun l => eval (vy p.1 (ey y)) (dv (fun j => C (a.1 j)) (W.2 l))) := by
  have hf : HasFDerivAt (fun p : (Fin n → ℝ) × Y => fun i => eval (vy p.1 (ey y)) (W.1 i))
      (ContinuousLinearMap.pi fun i => ∑ j : Fin n, eval (vy p.1 (ey y))
        (pderiv (Sum.inl j) (W.1 i)) • (ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) Y)) p :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_evalv ey (W.1 i) y p
  have hg : HasFDerivAt (fun p : (Fin n → ℝ) × Y => fun l => eval (vy p.1 (ey y)) (W.2 l))
      (ContinuousLinearMap.pi fun l => ∑ j : Fin n, eval (vy p.1 (ey y))
        (pderiv (Sum.inl j) (W.2 l)) • (ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.fst ℝ (Fin n → ℝ) Y)) p :=
    hasFDerivAt_pi.2 fun l => hasFDerivAt_evalv ey (W.2 l) y p
  have h : HasFDerivAt (evW ey W y) _ p :=
    hf.prodMk ((ey.symm : (ι → ℝ) →L[ℝ] Y).hasFDerivAt.comp p hg)
  rw [h.fderiv]
  ext i
  · simp [dv, mul_comm]
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    refine congrArg ey.symm (funext fun l => ?_)
    simp [dv, mul_comm]

theorem eval_dv (f : Fin n → A n ι) (r : A n ι) (x : Fin n ⊕ ι → ℝ) :
    eval x (dv f r) = eval x (dv (fun j => C (eval x (f j))) r) := by
  simp [dv]

/-- **The bracket of evaluated fields** is the evaluation of the polynomial bracket. -/
theorem lieBracket_evW (W₁ W₂ : PField n ι) (y : Y) :
    VectorField.lieBracket ℝ (evW ey W₁ y) (evW ey W₂ y) = evW ey (bracket W₁ W₂) y := by
  funext p
  rw [VectorField.lieBracket, fderiv_evW_apply, fderiv_evW_apply]
  simp only [evW, bracket, map_sub, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Pi.sub_apply]
    rw [eval_dv W₁.1, eval_dv W₂.1]
  · simp only
    rw [← map_sub]
    congr 1
    funext l
    simp only [Pi.sub_apply]
    rw [eval_dv W₁.1, eval_dv W₂.1]

/-! ### Polynomial representation of a frozen system -/

/-- `g, q` represent the smooth maps `gf, qf` in the coordinates `(v, ey y)`. -/
structure Rep (gf : (Fin n → ℝ) × Y → (Fin n → ℝ)) (qf : (Fin n → ℝ) × Y → Y)
    (g : Fin n → A n ι) (q : ι → A n ι) : Prop where
  fast : ∀ v y i, gf (v, y) i = eval (vy v (ey y)) (g i)
  slow : ∀ v y j, ey (qf (v, y)) j = eval (vy v (ey y)) (q j)

variable {ey} {gf : (Fin n → ℝ) × Y → (Fin n → ℝ)} {qf : (Fin n → ℝ) × Y → Y}
  {g : Fin n → A n ι} {q : ι → A n ι}

/-- A common degree bound. -/
theorem exists_degree_bound (g : Fin n → A n ι) (q : ι → A n ι) :
    ∃ D : ℕ, (∀ i, (g i).totalDegree ≤ D) ∧ ∀ j, (q j).totalDegree ≤ D :=
  ⟨∑ i, (g i).totalDegree + ∑ j, (q j).totalDegree,
    fun i => le_add_right (Finset.single_le_sum (f := fun i => (g i).totalDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ i)),
    fun j => le_add_left (Finset.single_le_sum (f := fun j => (q j).totalDegree)
      (fun _ _ => Nat.zero_le _) (mem_univ j))⟩

/-- The frozen fields are the sums of their coefficient fields:
`A^y_t(v, η) = Σ_{k ≤ D + 1} t^k (gen k)(v, y)`. -/
theorem Rep.aux_eq (hR : Rep ey gf qf g q) {D : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (hq : ∀ j, (q j).totalDegree ≤ D) (y : Y) (t : ℝ) (p : (Fin n → ℝ) × Y) :
    TwoScale.auxField (Pf gf) (Qf qf) y t p
      = ∑ k : Fin (D + 2), t ^ (k : ℕ) • evW ey (gen g q k) y p := by
  simp only [TwoScale.auxField, Pf, Qf]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evW,
      gen]
    rw [hR.fast, scale_eval (hg i), Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun k => t ^ k * eval (vy p.1 (ey y)) (hc ((k : ℤ) - 1) (g i))) (D + 2),
      Finset.sum_range_succ' _ (D + 1)]
    have h0 : hc (((0 : ℕ) : ℤ) - 1) (g i) = 0 := hc_eq_zero_of_lt (Or.inr (by norm_num))
    rw [h0, map_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [add_sub_cancel_right]
    ring
  · apply ey.injective
    funext j
    simp only [Prod.snd_sum, Prod.smul_snd, map_sum, map_smul, evW,
      ContinuousLinearEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
    rw [hR.slow, scale_eval (hq j), Fin.sum_univ_eq_sum_range
      (fun k => t ^ k * eval (vy p.1 (ey y)) (hc (k : ℤ) (q j))) (D + 2),
      Finset.sum_range_succ _ (D + 1)]
    have h0 : hc (((D + 1 : ℕ) : ℤ)) (q j) = 0 :=
      hc_eq_zero_of_lt (Or.inl (by have := hq j; omega))
    rw [h0, map_zero, mul_zero, add_zero]

/-- The coefficient fields are in the Lie algebra of the frozen system. -/
theorem Rep.lieSpan_gen (hR : Rep ey gf qf g q) (y : Y) (k : ℕ) :
    LieSpan (TwoScale.auxField (Pf gf) (Qf qf) y) (evW ey (gen g q k) y) := by
  obtain ⟨D, hg, hq⟩ := exists_degree_bound g q
  by_cases hk : k < D + 2
  · have h := lieSpan_coeffField (B := TwoScale.auxField (Pf gf) (Qf qf) y)
      (fun t => LieSpan.gen t) (D + 1) ⟨k, hk⟩
    convert h using 1
    funext p
    rw [coeffField_apply_eq (c := fun k : Fin (D + 2) => evW ey (gen g q k) y p)
      (fun t => hR.aux_eq hg hq y t p)]
  · have h0 : evW ey (gen g q k) y = (0 : ℝ) • TwoScale.auxField (Pf gf) (Qf qf) y 0 := by
      funext p
      simp only [zero_smul, Pi.zero_apply]
      simp only [evW, gen]
      rw [show (fun i => eval (vy p.1 (ey y)) (hc ((k : ℤ) - 1) (g i))) = 0 from funext fun i => by
          rw [hc_eq_zero_of_lt (Or.inl (by have := hg i; omega)), map_zero]; rfl,
        show (fun j => eval (vy p.1 (ey y)) (hc (k : ℤ) (q j))) = 0 from funext fun j => by
          rw [hc_eq_zero_of_lt (Or.inl (by have := hq j; omega)), map_zero]; rfl, map_zero]
      rfl
    rw [h0]
    exact (LieSpan.gen 0).smul 0

/-- **Every polynomial word evaluates to a field of the Lie algebra of the frozen system.** -/
theorem Rep.lieSpan_evW (hR : Rep ey gf qf g q) (y : Y) {W : PField n ι} (hW : IsWord g q W) :
    LieSpan (TwoScale.auxField (Pf gf) (Qf qf) y) (evW ey W y) := by
  induction hW with
  | gen k => exact hR.lieSpan_gen y k
  | bracket _ _ ih₁ ih₂ =>
    rw [← lieBracket_evW]
    exact ih₁.bracket ih₂

theorem Rep.evW_mem_lieEval (hR : Rep ey gf qf g q) (y : Y) {W : PField n ι}
    (hW : IsWord g q W) (v : Fin n → ℝ) :
    evW ey W y (v, 0) ∈ lieEval (TwoScale.auxField (Pf gf) (Qf qf) y) (v, 0) :=
  (hR.lieSpan_evW y hW).mem_lieEval _

end PolyB2

end ConservationLaws
