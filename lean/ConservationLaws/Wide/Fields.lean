/-
Proposition `prop:wide`: the fields `X = ∇A`, `Y = ∇B` on `ℝ^{2m}`, and the rank of the Lie
algebra they generate.

The parameter is `θ = (w_1, a_1, …, w_m, a_m)`, `A = ∑_k a_k w_k²`, `B = ∑_k a_k w_k`. Both fields
act on every plane `(w_k, a_k)` by the same polynomial field of the plane (`diag`), and brackets
of such fields are computed in the plane (`lieBracket_diag`). In the plane, with `0 = w`, `1 = a`:

* `X = (2aw, w²)`, `Y = (a, w)`, and `Z = [X, Y] = (-(w² + 2a²), 0)` (`Zp_eq`); the bracket is
  `[V, W] = DW · V - DV · W`;
* `P_0 = X`, `P_{j+1} = [Z, P_j]` (`Pseq`), `Q_j = [P_j, Y]` (`Qseq`);
* along the line `a = 0` (`res`): `P_j = (0, A_j w^{j+2})`, `∂_a P_j = (G_j w^{j+1}, 0)`
  (`res_Pseq`), and `Q_j = ((A_j - G_j) w^{j+2}, 0)` (`res_Qseq`), with `A_0 = 1`,
  `A_{j+1} = -(j+2) A_j`, `G_0 = 2`, `G_{j+1} = (1-j) G_j + 4 A_j`. Since `Z` has no
  `a`-component, the values of `[Z, P_j]` and of its `a`-derivative on the line `a = 0` only
  involve the values of `P_j` and of `∂_a P_j` on this line and their `w`-derivatives;
* `A_j ≠ 0` (`coefA_ne_zero`) and `A_j - G_j ≠ 0` (`coefA_sub_coefG_ne_zero`): `G_j = -(4/3) A_j`
  for `j ≥ 2` (`coefG_eq`), and `A_0 - G_0 = -1`, `A_1 - G_1 = -8`.

At a point with `a = 0` and distinct nonzero `w_k` the values of `P_0, …, P_{m-1}` and
`Q_0, …, Q_{m-1}` are linearly independent (Vandermonde, `linearIndependent_values`), so that every
Lie algebra of fields containing `X` and `Y` has full rank `2m` there (`lieDim_eq_of_mem`,
`lieDim_fieldXY`).
-/
import ConservationLaws.ForMathlib.PolyFieldEval
import ConservationLaws.FieldLemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Wide

open MvPolynomial VectorField Module
open scoped ContDiff

/-! ### The two-dimensional fields -/

/-- `X = ∇A` for one neuron, `A = a w²`, in the coordinates `(w, a)` (`0 = w`, `1 = a`). -/
noncomputable def Xp : Fin 2 → MvPolynomial (Fin 2) ℝ := ![2 * X 1 * X 0, X 0 ^ 2]

/-- `Y = ∇B` for one neuron, `B = a w`. -/
noncomputable def Yp : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 1, X 0]

@[simp] theorem pderiv_two (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
  rw [show (2 : MvPolynomial (Fin 2) ℝ) = C 2 from (map_ofNat C 2).symm, pderiv_C]

/-- `Z = [X, Y]`. -/
noncomputable def Zp : Fin 2 → MvPolynomial (Fin 2) ℝ := polyBracket Xp Yp

theorem Zp_eq : Zp = ![-(X 0 ^ 2 + 2 * X 1 ^ 2), 0] := by
  funext i
  fin_cases i <;>
  simp [Zp, polyBracket, polyDeriv_apply, Xp, Yp, pderiv_X, Pi.single_apply] <;> ring

/-- `P_0 = X`, `P_{j+1} = [Z, P_j]`. -/
noncomputable def Pseq : ℕ → Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => Xp
  | j + 1 => polyBracket Zp (Pseq j)

/-- `Q_j = [P_j, Y]`. -/
noncomputable def Qseq (j : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ := polyBracket (Pseq j) Yp

theorem Pseq_succ_zero (j : ℕ) :
    Pseq (j + 1) 0 = -(X 0 ^ 2 + 2 * X 1 ^ 2) * pderiv 0 (Pseq j 0)
      + 2 * X 0 * Pseq j 0 + 4 * X 1 * Pseq j 1 := by
  simp only [Pseq, polyBracket, polyDeriv_apply, Fin.sum_univ_two, Zp_eq]
  simp [pderiv_X]
  ring

theorem Pseq_succ_one (j : ℕ) :
    Pseq (j + 1) 1 = -(X 0 ^ 2 + 2 * X 1 ^ 2) * pderiv 0 (Pseq j 1) := by
  simp only [Pseq, polyBracket, polyDeriv_apply, Fin.sum_univ_two, Zp_eq]
  simp

theorem Qseq_zero (j : ℕ) : Qseq j 0 = Pseq j 1 - (X 1 * pderiv 0 (Pseq j 0)
    + X 0 * pderiv 1 (Pseq j 0)) := by
  simp [Qseq, polyBracket, polyDeriv_apply, Fin.sum_univ_two, Yp, pderiv_X, Pi.single_apply]

theorem Qseq_one (j : ℕ) : Qseq j 1 = Pseq j 0 - (X 1 * pderiv 0 (Pseq j 1)
    + X 0 * pderiv 1 (Pseq j 1)) := by
  simp [Qseq, polyBracket, polyDeriv_apply, Fin.sum_univ_two, Yp, pderiv_X, Pi.single_apply]

/-! ### Restriction to `a = 0` -/

/-- The restriction of a polynomial in `(w, a)` to the line `a = 0`, a polynomial in `w`. -/
noncomputable def res : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  aeval ![Polynomial.X, 0]

@[simp] theorem res_X0 : res (X 0) = Polynomial.X := by simp [res]

@[simp] theorem res_X1 : res (X 1) = 0 := by simp [res]

/-- Along `a = 0`, the derivative in `w` commutes with the restriction. -/
theorem res_pderiv_zero (f : MvPolynomial (Fin 2) ℝ) :
    res (pderiv 0 f) = Polynomial.derivative (res f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [res]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, Polynomial.derivative_mul]
    fin_cases n <;> simp [pderiv_X]

theorem eval_eq_res (f : MvPolynomial (Fin 2) ℝ) {x : Fin 2 → ℝ} (hx : x 1 = 0) :
    eval x f = (res f).eval (x 0) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [res]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, Polynomial.eval_mul]
    fin_cases n <;> simp [hx]

/-! ### The coefficients -/

/-- `A_0 = 1`, `A_{j+1} = -(j+2) A_j`. -/
noncomputable def coefA : ℕ → ℝ
  | 0 => 1
  | j + 1 => -((j : ℝ) + 2) * coefA j

/-- `G_0 = 2`, `G_{j+1} = (1-j) G_j + 4 A_j`. -/
noncomputable def coefG : ℕ → ℝ
  | 0 => 2
  | j + 1 => (1 - (j : ℝ)) * coefG j + 4 * coefA j

theorem coefA_succ (j : ℕ) : coefA (j + 1) = -((j : ℝ) + 2) * coefA j := rfl

theorem coefG_succ (j : ℕ) : coefG (j + 1) = (1 - (j : ℝ)) * coefG j + 4 * coefA j := rfl

theorem coefA_ne_zero (j : ℕ) : coefA j ≠ 0 := by
  induction j with
  | zero => simp [coefA]
  | succ j ih =>
    simp only [coefA]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) ih

/-- `G_j = -(4/3) A_j` for `j ≥ 2`. -/
theorem coefG_eq (j : ℕ) : coefG (j + 2) = -(4 / 3) * coefA (j + 2) := by
  induction j with
  | zero => simp [coefG, coefA]; norm_num
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, coefG_succ (j + 2), ih, coefA_succ (j + 2)]
    push_cast
    ring

theorem coefA_sub_coefG_ne_zero (j : ℕ) : coefA j - coefG j ≠ 0 := by
  match j with
  | 0 => simp [coefA, coefG]; norm_num
  | 1 => simp [coefA, coefG]; norm_num
  | j + 2 =>
    rw [coefG_eq]
    have := coefA_ne_zero (j + 2)
    intro h
    apply this
    linarith

/-! ### The induction along `a = 0` -/

open Polynomial in
/-- **The invariant along `a = 0`**: `P_j = A_j w^{j+2} ∂_a` on the line `a = 0`, and the
`a`-derivatives of the components of `P_j` on this line are `G_j w^{j+1}` and `0`. -/
theorem res_Pseq (j : ℕ) :
    res (Pseq j 0) = 0 ∧ res (Pseq j 1) = Polynomial.C (coefA j) * Polynomial.X ^ (j + 2) ∧
      res (pderiv 1 (Pseq j 0)) = Polynomial.C (coefG j) * Polynomial.X ^ (j + 1) ∧
      res (pderiv 1 (Pseq j 1)) = 0 := by
  induction j with
  | zero =>
    simp [Pseq, Xp, coefA, coefG, pderiv_X]
    simp only [map_ofNat]; ring
  | succ j ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have c0 : res (pderiv 1 (pderiv 0 (Pseq j 0))) = derivative (Polynomial.C (coefG j) * Polynomial.X ^ (j + 1)) := by
      rw [pderiv_comm, res_pderiv_zero, h2]
    have c1 : res (pderiv 1 (pderiv 0 (Pseq j 1))) = 0 := by
      rw [pderiv_comm, res_pderiv_zero, h3, derivative_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Pseq_succ_zero]
      simp [res_pderiv_zero, h0, h1]
    · rw [Pseq_succ_one]
      simp [res_pderiv_zero, h1, coefA]
      simp only [map_ofNat]; ring
    · rw [Pseq_succ_zero]
      simp [pderiv_X, c0, h1, h2, coefG]
      simp only [map_ofNat]; ring
    · rw [Pseq_succ_one]
      simp [pderiv_X, c1, h1, res_pderiv_zero]

open Polynomial in
/-- `[P_j, Y] = (A_j - G_j) w^{j+2} ∂_w` on the line `a = 0`. -/
theorem res_Qseq (j : ℕ) :
    res (Qseq j 0) = Polynomial.C (coefA j - coefG j) * Polynomial.X ^ (j + 2) ∧
      res (Qseq j 1) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := res_Pseq j
  refine ⟨?_, ?_⟩
  · rw [Qseq_zero]
    simp [res_pderiv_zero, h0, h1, h2]
    ring
  · rw [Qseq_one]
    simp [res_pderiv_zero, h0, h1, h3]

theorem eval_Pseq (j : ℕ) {x : Fin 2 → ℝ} (hx : x 1 = 0) :
    polyEval (Pseq j) x = ![0, coefA j * x 0 ^ (j + 2)] := by
  obtain ⟨h0, h1, -, -⟩ := res_Pseq j
  funext i
  fin_cases i <;> simp [eval_eq_res _ hx, h0, h1]

theorem eval_Qseq (j : ℕ) {x : Fin 2 → ℝ} (hx : x 1 = 0) :
    polyEval (Qseq j) x = ![(coefA j - coefG j) * x 0 ^ (j + 2), 0] := by
  obtain ⟨h0, h1⟩ := res_Qseq j
  funext i
  fin_cases i <;> simp [eval_eq_res _ hx, h0, h1]

/-! ### `m` neurons: diagonal fields -/

variable {m : ℕ}

/-- The parameter space `ℝ^{2m}`, as `m` copies of the plane `(w_k, a_k)`. -/
abbrev Space (m : ℕ) : Type := Fin m → Fin 2 → ℝ

/-- The field on `ℝ^{2m}` acting by `v` on every plane `(w_k, a_k)`. -/
def diag (v : (Fin 2 → ℝ) → Fin 2 → ℝ) : Space m → Space m := fun θ k => v (θ k)

theorem contDiff_diag {v : (Fin 2 → ℝ) → Fin 2 → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (diag (m := m) v) :=
  contDiff_pi.2 fun k => hv.comp (contDiff_apply ℝ _ k)

theorem lieBracket_diag {v w : (Fin 2 → ℝ) → Fin 2 → ℝ} (hv : Differentiable ℝ v)
    (hw : Differentiable ℝ w) :
    lieBracket ℝ (diag (m := m) v) (diag w) = diag (lieBracket ℝ v w) := by
  have hd : ∀ {u : (Fin 2 → ℝ) → Fin 2 → ℝ}, Differentiable ℝ u →
      Differentiable ℝ (diag (m := m) u) := fun hu =>
    differentiable_pi.2 fun k => hu.comp (differentiable_apply k)
  funext θ k
  have := lieBracket_related (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin 2 → ℝ) k)
    0 (hd hv) (hd hw) hv hw (fun p => by simp [diag]) (fun p => by simp [diag]) θ
  simpa [diag] using this

/-- The fields `X = ∇A`, `Y = ∇B` on `ℝ^{2m}`, `A = ∑ a_k w_k²`, `B = ∑ a_k w_k`. -/
noncomputable def fieldX : Space m → Space m := diag (polyEval Xp)

noncomputable def fieldY : Space m → Space m := diag (polyEval Yp)

theorem contDiff_polyEval' (P : Fin 2 → MvPolynomial (Fin 2) ℝ) : ContDiff ℝ ∞ (polyEval P) :=
  contDiff_polyEval P

/-- `P_j` on `ℝ^{2m}`. -/
noncomputable def fieldP (j : ℕ) : Space m → Space m := diag (polyEval (Pseq j))

/-- `[P_j, Y]` on `ℝ^{2m}`. -/
noncomputable def fieldQ (j : ℕ) : Space m → Space m := diag (polyEval (Qseq j))

theorem fieldP_zero : fieldP (m := m) 0 = fieldX := rfl

theorem fieldP_succ (j : ℕ) :
    fieldP (m := m) (j + 1) = lieBracket ℝ (lieBracket ℝ fieldX fieldY) (fieldP j) := by
  have d := fun P : Fin 2 → MvPolynomial (Fin 2) ℝ =>
    (contDiff_polyEval (n := ∞) P).differentiable (by simp)
  simp only [fieldX, fieldY, fieldP]
  rw [lieBracket_diag (d _) (d _), lieBracket_polyEval, lieBracket_diag (d _) (d _),
    lieBracket_polyEval]
  rfl

theorem fieldQ_eq (j : ℕ) : fieldQ (m := m) j = lieBracket ℝ (fieldP j) fieldY := by
  have d := fun P : Fin 2 → MvPolynomial (Fin 2) ℝ =>
    (contDiff_polyEval (n := ∞) P).differentiable (by simp)
  rw [fieldP, fieldY, lieBracket_diag (d _) (d _), lieBracket_polyEval]
  rfl

/-- `P_j` and `[P_j, Y]` lie in every Lie algebra containing `X` and `Y`. -/
theorem lieSpan_fieldP_fieldQ {I : Type*} {B : I → Space m → Space m} (hX : LieSpan B fieldX)
    (hY : LieSpan B fieldY) (j : ℕ) : LieSpan B (fieldP j) ∧ LieSpan B (fieldQ j) := by
  have hP : ∀ j, LieSpan B (fieldP j) := by
    intro j
    induction j with
    | zero => exact hX
    | succ j ih => rw [fieldP_succ]; exact (hX.bracket hY).bracket ih
  exact ⟨hP j, by rw [fieldQ_eq]; exact (hP j).bracket hY⟩

/-! ### The values at a point with `a = 0` and distinct nonzero `w_k` -/

/-- The matrix `(w_k^{j+2})_{k, j}`. -/
def powMatrix (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j => w k ^ ((j : ℕ) + 2)

theorem det_powMatrix_ne_zero {w : Fin m → ℝ} (hinj : Function.Injective w) (h0 : ∀ k, w k ≠ 0) :
    (powMatrix w).det ≠ 0 := by
  have e : powMatrix w = Matrix.diagonal (fun k => w k ^ 2) * Matrix.vandermonde w := by
    ext k j
    simp [powMatrix, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_add, mul_comm]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero 2 (h0 k))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)

theorem finrank_space : finrank ℝ (Space m) = 2 * m := by
  rw [Module.finrank_pi_fintype]; simp [mul_comm]

/-- The values `P_j(θ)`, `[P_j, Y](θ)`, `j < m`. -/
noncomputable def values (θ : Space m) : Fin m ⊕ Fin m → Space m :=
  Sum.elim (fun j => fieldP j θ) (fun j => fieldQ j θ)

theorem linearIndependent_values {θ : Space m} (ha : ∀ k, θ k 1 = 0)
    (hinj : Function.Injective fun k => θ k 0) (h0 : ∀ k, θ k 0 ≠ 0) :
    LinearIndependent ℝ (values θ) := by
  have hdet := det_powMatrix_ne_zero hinj h0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hP : ∀ j : Fin m, ∀ k, fieldP (m := m) j θ k = ![0, coefA j * θ k 0 ^ ((j : ℕ) + 2)] :=
    fun j k => eval_Pseq j (ha k)
  have hQ : ∀ j : Fin m, ∀ k, fieldQ (m := m) j θ k
      = ![(coefA j - coefG j) * θ k 0 ^ ((j : ℕ) + 2), 0] :=
    fun j k => eval_Qseq j (ha k)
  have h1 : (powMatrix fun k => θ k 0).mulVec (fun j => c (Sum.inl j) * coefA j) = 0 := by
    funext k
    have := congrFun (congrFun hc k) 1
    simp only [Fintype.sum_sum_type, values, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
      Pi.smul_apply, hP, hQ, smul_eq_mul] at this
    simpa [Matrix.mulVec, dotProduct, powMatrix, mul_comm, mul_assoc, mul_left_comm] using this
  have h2 : (powMatrix fun k => θ k 0).mulVec
      (fun j => c (Sum.inr j) * (coefA j - coefG j)) = 0 := by
    funext k
    have := congrFun (congrFun hc k) 0
    simp only [Fintype.sum_sum_type, values, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
      Pi.smul_apply, hP, hQ, smul_eq_mul] at this
    simpa [Matrix.mulVec, dotProduct, powMatrix, mul_comm, mul_assoc, mul_left_comm] using this
  have e1 := Matrix.eq_zero_of_mulVec_eq_zero hdet h1
  have e2 := Matrix.eq_zero_of_mulVec_eq_zero hdet h2
  rintro (j | j)
  · exact (mul_eq_zero.mp (congrFun e1 j)).resolve_right (coefA_ne_zero j)
  · exact (mul_eq_zero.mp (congrFun e2 j)).resolve_right (coefA_sub_coefG_ne_zero j)

/-- **Proposition `prop:wide`, the fields `X`, `Y`**: if a Lie algebra of fields on `ℝ^{2m}`
contains `X = ∇A` and `Y = ∇B`, then its evaluation at a point with `a = 0` and distinct nonzero
`w_1, …, w_m` is all of `ℝ^{2m}`. -/
theorem lieDim_eq_of_mem {I : Type*} {B : I → Space m → Space m} (hX : LieSpan B fieldX)
    (hY : LieSpan B fieldY) {θ : Space m} (ha : ∀ k, θ k 1 = 0)
    (hinj : Function.Injective fun k => θ k 0) (h0 : ∀ k, θ k 0 ≠ 0) :
    lieDim B θ = finrank ℝ (Space m) := by
  refine le_antisymm (Submodule.finrank_le _) ?_
  have hZ : ∀ s : Fin m ⊕ Fin m, LieSpan B (Sum.elim (fun j : Fin m => fieldP (j : ℕ))
      (fun j : Fin m => fieldQ (j : ℕ)) s) := by
    rintro (j | j)
    · exact (lieSpan_fieldP_fieldQ hX hY j).1
    · exact (lieSpan_fieldP_fieldQ hX hY j).2
  have h := finrank_span_le_lieDim hZ θ
  have hv : (fun s => Sum.elim (fun j : Fin m => fieldP (m := m) (j : ℕ))
      (fun j : Fin m => fieldQ (j : ℕ)) s θ) = values θ := by
    funext s; rcases s with j | j <;> rfl
  rw [hv, finrank_span_eq_card (linearIndependent_values ha hinj h0)] at h
  rw [finrank_space, two_mul]; simpa using h

/-- **Proposition `prop:wide`, the fields `X`, `Y`**: the Lie algebra generated by `X` and `Y`
has full rank `2m` at every point with `a = 0` and distinct nonzero `w_1, …, w_m`. -/
theorem lieDim_fieldXY {θ : Space m} (ha : ∀ k, θ k 1 = 0)
    (hinj : Function.Injective fun k => θ k 0) (h0 : ∀ k, θ k 0 ≠ 0) :
    lieDim ![fieldX (m := m), fieldY] θ = 2 * m := by
  rw [lieDim_eq_of_mem (LieSpan.gen (B := ![fieldX, fieldY]) 0)
    (LieSpan.gen (B := ![fieldX, fieldY]) 1) ha hinj h0, finrank_space]

end Wide

end ConservationLaws
