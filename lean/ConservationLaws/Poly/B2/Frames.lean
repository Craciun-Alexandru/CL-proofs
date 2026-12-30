/-
WP-B2/B3 of the blueprint `polynomial-b2` (§2.2 "The frames", §2.3, §2.4): the normalized
determinants of the three diagonal frames are, up to nonzero constants, the explicit
polynomials `D1`, `D2` of `Poly/B2/Coprime.lean`, and `v_i ∤ D3` for `r = 2`. With this, the
hypotheses `MinorHyp`, `HomFacHyp`, `CopFrsHyp`, `CopFrameHyp` of Lemmas LOC and PERS hold:

* `minorHyp_holds` (Lemma MINOR, from `Matrix.det_mul_mem_span_minors`);
* `homFacHyp_holds` (Lemma HOMFAC, from `MvPolynomial.IsWeightedHomogeneous.of_dvd`);
* `copFrsHyp_holds` (COP(b), from `Cop.cop_fpow`);
* `nDet_frame1`, `nDet_frame2` (Vandermonde), `not_X_dvd_nDet_frame3`, and
  `copFrameHyp_holds` (COP(a), from `Cop.cop_D1_D2` and `Cop.cop_D1_of_not_X_dvd`).
-/
import ConservationLaws.Poly.B2.LocChain
import ConservationLaws.Poly.B2.Coprime
import ConservationLaws.ForMathlib.CauchyBinetIdeal
import Mathlib.LinearAlgebra.Vandermonde

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ}

/-- Lemma MINOR holds. -/
theorem minorHyp_holds (n : ℕ) : MinorHyp n := fun _ S B => Matrix.det_mul_mem_span_minors S B

/-! ### HOMFAC for the `ℤ`-valued `v`-weight -/

/-- The `v`-weight with values in `ℕ`. -/
def vwtN {ι : Type} : Fin n ⊕ ι → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

theorem weight_vwt_eq {ι : Type} (m : Fin n ⊕ ι →₀ ℕ) :
    Finsupp.weight vwt m = ((Finsupp.weight vwtN m : ℕ) : ℤ) := by
  have h : (vwt : Fin n ⊕ ι → ℤ) = fun x => ((vwtN x : ℕ) : ℤ) := by
    funext x; cases x <;> rfl
  rw [h, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  push_cast
  rfl

/-- Lemma HOMFAC holds (for `ℝ[v, y]` with the `v`-grading). -/
theorem homFacHyp_holds (n : ℕ) (ι : Type) : HomFacHyp n ι := by
  intro p q e hp hp0 hq
  obtain ⟨m, hm⟩ := ne_zero_iff.mp hp0
  have he := hp hm
  rw [weight_vwt_eq] at he
  obtain ⟨e', he'⟩ := IsWeightedHomogeneous.of_dvd (w := vwtN) (e := Finsupp.weight vwtN m)
    (fun d hd => by
      have := hp hd
      rw [weight_vwt_eq, ← he] at this
      exact_mod_cast this) hp0 hq
  exact ⟨e', fun d hd => by rw [weight_vwt_eq, he' hd]⟩

/-! ### The chain weights -/

theorem ast_injective : Function.Injective (ast (n := n)) := fun i j h => by
  simp only [ast, add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

theorem ast_pos (i : Fin n) : 0 < ast i := by unfold ast; positivity

/-- COP(b) holds. -/
theorem copFrsHyp_holds (hn : 2 ≤ n) : CopFrsHyp n := fun _ _ hr hrs π hπ =>
  Cop.cop_fpow ast_injective ast_pos hn (by omega) hrs π hπ

/-! ### Normalized frames and Vandermonde determinants -/

theorem nrm_diag {a p : ℕ} (hap : a ≤ p) (α : Fin n → ℝ) (i : Fin n) :
    nrm a (diag α p) i = C (α i) * X i ^ (p - a) :=
  nrm_eq_of (by rw [diag, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hap])

theorem det_struct {R : Type*} [CommRing R] {k : ℕ} (c u x : Fin k → R) :
    (Matrix.of fun i b : Fin k => c b * u i * x i ^ (b : ℕ)).det
      = (∏ b, c b) * (∏ i, u i) * ∏ i, ∏ j ∈ Ioi i, (x j - x i) := by
  have h : (Matrix.of fun i b : Fin k => c b * u i * x i ^ (b : ℕ))
      = Matrix.of fun i b => (fun b => c b) b *
          (Matrix.of fun i b => (fun i => u i) i * Matrix.vandermonde x i b) i b := by
    refine Matrix.ext fun i b => ?_
    simp only [Matrix.of_apply, Matrix.vandermonde_apply]
    ring
  rw [h, Matrix.det_mul_row, Matrix.det_mul_column, Matrix.det_vandermonde]
  ring

theorem prod_pairs {R : Type*} [CommMonoid R] (f : Fin n → Fin n → R) :
    ∏ q ∈ Cop.pairs n, f q.1 q.2 = ∏ i, ∏ j ∈ Ioi i, f i j := by
  rw [Cop.pairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem prod_bin (p : ℕ) :
    ∏ q ∈ Cop.pairs n, Cop.bin ast p q
      = ∏ i, ∏ j ∈ Ioi i, (C (ast j) * X j ^ p - C (ast i) * X i ^ p) :=
  prod_pairs (fun i j => C (ast j) * X j ^ p - C (ast i) * X i ^ p)

/-- The normalized determinant of F1 is a constant times `D1`. -/
theorem nDet_frame1 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    nDet (r - 1) (frame1 n r s) = C (∏ b : Fin n, adCoeff (r - 1) (s - 1) b) * Cop.D1 ast r s := by
  have hM : (Matrix.of fun i b => nrm (r - 1) (frame1 n r s b) i)
      = Matrix.of fun i b : Fin n => C (adCoeff (r - 1) (s - 1) b) * (C (ast i) * X i ^ (s - r))
          * (C (ast i) * X i ^ (r - 2)) ^ (b : ℕ) := by
    refine Matrix.ext fun i b => ?_
    simp only [Matrix.of_apply, frame1, frU]
    rw [iter_fbr_diag _ _ (by omega : 1 ≤ r - 1), nrm_diag (by omega)]
    have e : s - 1 + (b : ℕ) * (r - 1 - 1) - (r - 1) = (s - r) + (r - 2) * b := by
      have : r - 1 - 1 = r - 2 := by omega
      rw [this, mul_comm]
      generalize (r - 2) * (b : ℕ) = t
      omega
    rw [e, pow_add, pow_mul]
    simp only [map_mul, map_pow]
    ring
  rw [nDet, hM, det_struct, Cop.D1, prod_bin, map_prod]
  ring

/-- The normalized determinant of F2 is a constant times `D2`. -/
theorem nDet_frame2 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    nDet (r - 1) (frame2 n r s)
      = C ((∏ b : Fin n, adCoeff (s - 1) (r - 1) b) * ∏ i : Fin n, ast i) * Cop.D2 ast s := by
  have hM : (Matrix.of fun i b => nrm (r - 1) (frame2 n r s b) i)
      = Matrix.of fun i b : Fin n => C (adCoeff (s - 1) (r - 1) b) * C (ast i)
          * (C (ast i) * X i ^ (s - 2)) ^ (b : ℕ) := by
    refine Matrix.ext fun i b => ?_
    simp only [Matrix.of_apply, frame2, frU]
    rw [iter_fbr_diag _ _ (by omega : 1 ≤ s - 1), nrm_diag (by omega)]
    have e : r - 1 + (b : ℕ) * (s - 1 - 1) - (r - 1) = (s - 2) * b := by
      have : s - 1 - 1 = s - 2 := by omega
      rw [this, mul_comm]
      omega
    rw [e, pow_mul]
    simp only [map_mul, map_pow]
    ring
  rw [nDet, hM, det_struct, Cop.D2, prod_bin]
  simp only [map_mul, map_prod]

theorem prod_adCoeff_ne_zero₁ {r s : ℕ} (hr : 2 ≤ r) (hrs : r < s) :
    ∏ b : Fin n, adCoeff (r - 1) (s - 1) b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => Finset.prod_ne_zero_iff.mpr fun l _ =>
    sub_ne_zero.mpr fun h => by
      have h' := Nat.cast_injective h
      generalize l * (r - 1 - 1) = t at h'
      omega

theorem prod_adCoeff_ne_zero₂ {r s : ℕ} (hr : 2 < r) (hrs : r < s) :
    ∏ b : Fin n, adCoeff (s - 1) (r - 1) b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => Finset.prod_ne_zero_iff.mpr fun l _ =>
    sub_ne_zero.mpr fun h => by
      have h' := Nat.cast_injective h
      rcases l with _ | l
      · omega
      · have : s - 1 - 1 ≤ (l + 1) * (s - 1 - 1) := Nat.le_mul_of_pos_left _ (by omega)
        generalize (l + 1) * (s - 1 - 1) = t at h' this
        omega

theorem dvd_of_dvd_C_mul {π D : MvPolynomial (Fin n) ℝ} {κ : ℝ} (hκ : κ ≠ 0)
    (h : π ∣ C κ * D) : π ∣ D :=
  ((isUnit_iff_ne_zero.mpr hκ).map (C : ℝ →+* MvPolynomial (Fin n) ℝ)).dvd_mul_left.mp h

/-! ### `v_i ∤ D3` for `r = 2` -/

/-- The substitution `v_i ↦ 0`. -/
noncomputable def killX (i : Fin n) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval fun j => if j = i then 0 else X j

theorem killX_X_pow (i k : Fin n) {p : ℕ} (hp : 0 < p) :
    killX i (X k ^ p) = if k = i then 0 else X k ^ p := by
  simp only [killX, map_pow, aeval_X]
  split_ifs <;> simp [zero_pow hp.ne']

theorem nrm_frame3 {s : ℕ} (hs : 2 < s) (b : Fin n) (i : Fin n) :
    nrm 1 (frame3 n 2 s b) i
      = if (b : ℕ) = 0 then C (ast i)
        else C ((s - 2 : ℝ) ^ ((b : ℕ) - 1)) * (C (ast i) * X i ^ (s - 2))
          * C (ast i) ^ ((b : ℕ) - 1) := by
  simp only [frame3, frU]
  split_ifs with hb
  · rw [nrm_diag le_rfl]; simp
  · rw [iter_fbr_diag _ _ le_rfl, nrm_diag (by omega)]
    have e : s - 1 + ((b : ℕ) - 1) * (2 - 1 - 1) - 1 = s - 2 := by simp; omega
    have hc : adCoeff (2 - 1) (s - 1) ((b : ℕ) - 1) = (s - 2 : ℝ) ^ ((b : ℕ) - 1) := by
      rw [adCoeff, Finset.prod_congr rfl fun l _ => (?_ : _ = (s - 2 : ℝ)), prod_const, card_range]
      simp only [Nat.reduceSub, Nat.sub_self, mul_zero, add_zero, Nat.cast_one]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e, hc]
    simp only [map_mul, map_pow]
    ring

theorem killX_C (i : Fin n) (c : ℝ) : killX i (C c) = C c := by simp [killX]

/-- `v_i ∤ D3` (blueprint §2.2): for `r = 2`, no variable divides the normalized determinant of
F3, because setting `v_i = 0` leaves `a_i` times a nonzero Vandermonde-type minor. -/
theorem not_X_dvd_nDet_frame3 {s : ℕ} (hs : 2 < s) (i : Fin n) :
    ¬ X i ∣ nDet 1 (frame3 n 2 s) := by
  intro hdvd
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  have hs2 : 0 < s - 2 := by omega
  have h0 := map_dvd (killX i) hdvd
  rw [killX, aeval_X, if_pos rfl, zero_dvd_iff, ← killX, nDet, AlgHom.map_det,
    Matrix.det_succ_row _ i, Fin.sum_univ_succ] at h0
  have hsub : ((killX i).mapMatrix (Matrix.of fun k b => nrm 1 (frame3 (m + 1) 2 s b) k)).submatrix
      i.succAbove (Fin.succAbove 0) = Matrix.of fun k b : Fin m =>
        C ((s - 2 : ℝ) ^ (b : ℕ)) * (C (ast (i.succAbove k)) * X (i.succAbove k) ^ (s - 2))
          * C (ast (i.succAbove k)) ^ (b : ℕ) := by
    refine Matrix.ext fun k b => ?_
    simp only [Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Fin.succAbove_zero]
    rw [nrm_frame3 hs]
    simp only [Fin.val_succ, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, map_mul, map_pow,
      killX_C, killX_X_pow i _ hs2, if_neg (Fin.succAbove_ne i k)]
  rw [hsub, det_struct] at h0
  have hrow : ∀ b : Fin m, killX i (nrm 1 (frame3 (m + 1) 2 s b.succ) i) = 0 := fun b => by
    rw [nrm_frame3 hs]
    simp only [Fin.val_succ, Nat.add_one_ne_zero, if_false, map_mul, map_pow, killX_C,
      killX_X_pow i i hs2]
    simp
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hrow, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero] at h0
  rw [nrm_frame3 hs, if_pos (by simp), killX_C] at h0
  have hs' : (s : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < s := by exact_mod_cast hs
    linarith
  refine absurd h0 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (C_ne_zero.mpr (ast_pos i).ne')) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
  · exact Finset.prod_ne_zero_iff.mpr fun b _ => C_ne_zero.mpr (pow_ne_zero _ hs')
  · exact Finset.prod_ne_zero_iff.mpr fun k _ =>
      mul_ne_zero (C_ne_zero.mpr (ast_pos _).ne') (pow_ne_zero _ (X_ne_zero _))
  · refine Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := ast_injective (C_injective _ _ h)
    exact (ne_of_gt (Finset.mem_Ioi.mp hj)) (Fin.succAbove_right_injective h1)

/-- COP(a) together with `v_i ∤ D3` holds for the three frames. -/
theorem copFrameHyp_holds (n : ℕ) : CopFrameHyp n := by
  intro r s hr hrs π hπ ⟨h1, h2, h3⟩
  rw [nDet_frame1 hr hrs.le] at h1
  have h1' := dvd_of_dvd_C_mul (prod_adCoeff_ne_zero₁ hr hrs) h1
  rcases Nat.lt_or_ge 2 r with hr2 | hr2
  · rw [nDet_frame2 hr hrs.le] at h2
    have h2' := dvd_of_dvd_C_mul (mul_ne_zero (prod_adCoeff_ne_zero₂ hr2 hrs)
      (Finset.prod_ne_zero_iff.mpr fun i _ => (ast_pos i).ne')) h2
    exact Cop.cop_D1_D2 ast_injective ast_pos hr2 hrs π hπ ⟨h1', h2'⟩
  · obtain rfl : r = 2 := by omega
    exact Cop.cop_D1_of_not_X_dvd ast_injective ast_pos (not_X_dvd_nDet_frame3 hrs) π hπ ⟨h1', h3⟩

section Net

open PolyChain PolySplit PolyFrame PolyNet PolyRead AnalyticStatement
open scoped Classical

attribute [-instance] instDecidableFalse

variable {h : ℕ} {d : Fin (h + 2) → ℕ}
variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

/-- **Lemma PERS and Corollary B2-F for the network** (blueprint §2.5), without hypotheses:
for `d_1 ≥ 2` and every polynomial representation `(g, q)` of the frozen system, with
`a = r − 1`: `v_i^a ∣ g_i`; some `d_1`-tuple of fast words has nonzero normalized determinant
(already at the chain point); and no polynomial of positive `v`-degree divides the normalized
determinants of all `d_1`-tuples of fast words. -/
theorem pers_net (hP : TwoPowers P) (hP1 : (Polynomial.derivative P).eval 0 = 0)
    (hn : 2 ≤ dt d 0)
    {g : Fin (dt d 0) → A (dt d 0) (ιY d False)} {q : ιY d False → A (dt d 0) (ιY d False)}
    (hR : Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q) :
    ∃ a : ℕ, (∀ i, X (Sum.inl i) ^ a ∣ g i) ∧
      (∃ W : Fin (dt d 0) → PField (dt d 0) (ιY d False), (∀ b, IsWord g q (W b)) ∧
        specY (eyL (ystar (d := d))) (normDet a W) ≠ 0) ∧
      ∀ Fc : A (dt d 0) (ιY d False), (∃ m ∈ Fc.support, ∃ i, m (Sum.inl i) ≠ 0) →
        ∃ W : Fin (dt d 0) → PField (dt d 0) (ιY d False), (∀ b, IsWord g q (W b)) ∧
          ¬ Fc ∣ normDet a W :=
  pers_chain hd hd0 hh P hP hP1 (minorHyp_holds _) (copFrsHyp_holds hn) (copFrameHyp_holds _)
    (homFacHyp_holds _ _) hR

end Net

end PolyB2

end ConservationLaws
