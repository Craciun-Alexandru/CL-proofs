/-
`FR_h(1, 0)`, preparation (blueprint `polynomial-heavy` §6.1): the model without column with one neuron,
`Z = W (c + v^n t)`, `f = F(Z; y)`.

With `A := c + v^n t` and `G(A; W, y) := F(W A; y)` (`scalePoly F`, a polynomial in `A` over
`ℝ[W, y]`):
* the `(W, y)`-components of `X_t` are `∇_{(W,y)} G(A)` (`coefField G k` are its coefficients);
* the `v`-component is `n v^{n−1} t G'(A) = (n/v)(A − c) G'(A)` (`PpolyN = (A − c) G'(A)`).
`coordN` is the coordinate change `x ↦ ((W, y), v)`, and `coordN_ncGrad` is `X_t` in these
coordinates.
-/
import ConservationLaws.Heavy.OneNeuronChain
import ConservationLaws.Heavy.AddNeuronNoCol
import Mathlib.Algebra.Polynomial.Derivation

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset Model

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "Θ" => Fin d₂ ⊕ Y
local notation "IxN" => Idx 1 d₂ Y

/-- The substitution `Z_a ↦ W_a A`, `y ↦ y`, into polynomials in `A`. -/
def scaleS : Θ → Polynomial (MvPolynomial Θ ℝ) :=
  Sum.elim (fun a => Polynomial.C (X (Sum.inl a)) * Polynomial.X) fun l => Polynomial.C (X (Sum.inr l))

/-- `G(A; W, y) = F(W A; y)` as a polynomial in `A`. -/
def scalePoly (G : MvPolynomial Θ ℝ) : Polynomial (MvPolynomial Θ ℝ) := aeval scaleS G

/-- The point `(W A; y)`. -/
def zA (A : ℝ) (b : Θ → ℝ) : Θ → ℝ := Sum.elim (fun a => b (Sum.inl a) * A) fun l => b (Sum.inr l)

theorem scalePoly_eval (A : ℝ) (G : MvPolynomial Θ ℝ) :
    (scalePoly G).eval (C A) =
      aeval (Sum.elim (fun a => X (Sum.inl a) * C A) fun l => X (Sum.inr l)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [scalePoly, Polynomial.eval_C, algebraMap_eq]
  | add p q hp hq => simp only [scalePoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p j hp =>
    simp only [scalePoly, map_mul, aeval_X, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases j <;> simp [scaleS]

theorem eval_scalePoly_eval (A : ℝ) (b : Θ → ℝ) (G : MvPolynomial Θ ℝ) :
    eval b ((scalePoly G).eval (C A)) = eval (zA A b) G := by
  rw [scalePoly_eval, eval_aeval_eq, zA]
  congr 2
  funext i
  rcases i with a | l <;> simp

/-- The `(W, y)`-gradient of `G(A)`: `∂_{W_a} G(A) = A (∂_a F)(W A; y)`, `∂_y G(A) = (∂_y F)(W A; y)`. -/
theorem eval_pderiv_scalePoly_eval (F : MvPolynomial Θ ℝ) (A : ℝ) (b : Θ → ℝ) (i : Θ) :
    eval b (pderiv i ((scalePoly F).eval (C A))) =
      (match i with
        | Sum.inl _ => A
        | Sum.inr _ => 1) * eval (zA A b) (pderiv i F) := by
  rw [scalePoly_eval, pderiv_aeval, map_sum]
  simp only [map_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hz : ∀ P : MvPolynomial Θ ℝ,
      eval b (aeval (Sum.elim (fun a => X (Sum.inl a) * C A) fun l => X (Sum.inr l)) P) =
        eval (zA A b) P := fun P => by
    rw [eval_aeval_eq, zA]
    congr 2
    funext j
    rcases j with a | l <;> simp
  simp only [hz]
  rcases i with a | l
  · simp only [Derivation.leibniz, pderiv_X, pderiv_C, smul_eq_mul, mul_zero, zero_add,
      Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ite_false, sum_const_zero, add_zero,
      mul_ite, mul_one, apply_ite (eval b), eval_C, map_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  · simp [Pi.single_apply]

/-- `(A − c) G'(A)`. -/
def PpolyN (F : MvPolynomial Θ ℝ) (c : ℝ) : Polynomial (MvPolynomial Θ ℝ) :=
  (Polynomial.X - Polynomial.C (C c)) * Polynomial.derivative (scalePoly F)

/-- `G'(A) = Σ_a W_a (∂_a F)(W A; y)`. -/
theorem eval_derivative_scalePoly_eval (F : MvPolynomial Θ ℝ) (A : ℝ) (b : Θ → ℝ) :
    eval b ((Polynomial.derivative (scalePoly F)).eval (C A)) =
      ∑ a : Fin d₂, b (Sum.inl a) * eval (zA A b) (pderiv (Sum.inl a) F) := by
  have h := Derivation.map_aeval_mvPolynomial
    ((Polynomial.derivative' (R := MvPolynomial Θ ℝ)).restrictScalars ℝ) scaleS F
  simp only [Derivation.coe_restrictScalars, Polynomial.derivative'_apply] at h
  rw [show (aeval scaleS F : Polynomial (MvPolynomial Θ ℝ)) = scalePoly F from rfl] at h
  rw [h, Polynomial.eval_finsetSum, map_sum, Fintype.sum_sum_type]
  simp only [scaleS, Sum.elim_inl, Sum.elim_inr, Polynomial.derivative_C,
    Polynomial.derivative_mul, Polynomial.derivative_X, zero_mul, zero_add, mul_one, mul_zero,
    Polynomial.eval_zero, map_zero, sum_const_zero, add_zero, Polynomial.eval_mul,
    Polynomial.eval_C, map_mul, eval_X]
  refine sum_congr rfl fun a _ => ?_
  change eval b ((scalePoly (pderiv (Sum.inl a) F)).eval (C A)) * b (Sum.inl a) = _
  rw [eval_scalePoly_eval, mul_comm]

theorem eval_PpolyN_eval (F : MvPolynomial Θ ℝ) (c A : ℝ) (b : Θ → ℝ) :
    eval b ((PpolyN F c).eval (C A)) =
      (A - c) * ∑ a : Fin d₂, b (Sum.inl a) * eval (zA A b) (pderiv (Sum.inl a) F) := by
  rw [PpolyN, Polynomial.eval_mul, map_mul, eval_derivative_scalePoly_eval]
  simp

/-- The degree bound. -/
def NbN (F : MvPolynomial Θ ℝ) : ℕ := (scalePoly F).natDegree + 1

theorem natDegree_scalePoly_lt (F : MvPolynomial Θ ℝ) :
    (scalePoly F).natDegree < NbN F + 1 := by
  simp only [NbN]; omega

theorem natDegree_PpolyN_lt (F : MvPolynomial Θ ℝ) (c : ℝ) :
    (PpolyN F c).natDegree < NbN F + 1 := by
  have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C (C c))
    (q := Polynomial.derivative (scalePoly F))
  have h2 : (Polynomial.X - Polynomial.C (C c) : Polynomial (MvPolynomial Θ ℝ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have h3 := Polynomial.natDegree_derivative_le (scalePoly F)
  simp only [PpolyN, NbN]
  omega

/-- The coefficients of `(A − c) G'(A)`. -/
def PcoefN (F : MvPolynomial Θ ℝ) (c : ℝ) (k : ℕ) : MvPolynomial Θ ℝ := (PpolyN F c).coeff k

theorem coefField_scalePoly_eq_zero (F : MvPolynomial Θ ℝ) {k : ℕ} (hk : NbN F < k) :
    coefField (scalePoly F) k = 0 := coefField_eq_zero _ (by simp only [NbN] at hk; omega)

theorem PcoefN_eq_zero (F : MvPolynomial Θ ℝ) (c : ℝ) {k : ℕ} (hk : NbN F < k) :
    PcoefN F c k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_PpolyN_lt F c) hk)

/-- `PcoefN (j − 1) = −c j G_j` when `G_{j−1} = 0`. -/
theorem PcoefN_pred (F : MvPolynomial Θ ℝ) (c : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (h0 : (scalePoly F).coeff (j - 1) = 0) :
    PcoefN F c (j - 1) = -(C c * ((scalePoly F).coeff j * (j : MvPolynomial Θ ℝ))) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h0 ⊢
  rw [PcoefN, PpolyN, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_derivative]
  have hX : (Polynomial.X * Polynomial.derivative (scalePoly F)).coeff i = 0 := by
    rcases i with _ | i
    · exact Polynomial.coeff_X_mul_zero _
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, h0, zero_mul]
  rw [hX, zero_sub]
  push_cast
  ring

/-! ### Coordinates `((W, y), v)` -/

/-- The coordinates `((W, y), v)`. -/
def coordNFun (x : IxN → ℝ) : (Θ → ℝ) × ℝ :=
  (Sum.elim (fun a => x (iW 0 a)) fun l => x (iq l), x (iv 0))

/-- The inverse coordinates. -/
def coordNInv (q : (Θ → ℝ) × ℝ) : IxN → ℝ
  | Sum.inl _ => q.2
  | Sum.inr (Sum.inl (_, a)) => q.1 (Sum.inl a)
  | Sum.inr (Sum.inr l) => q.1 (Sum.inr l)

/-- The coordinates as a linear equivalence. -/
def coordNLin : (IxN → ℝ) ≃ₗ[ℝ] (Θ → ℝ) × ℝ where
  toFun := coordNFun
  invFun := coordNInv
  map_add' x x' := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with a | l <;> rfl
  map_smul' r x := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with a | l <;> rfl
  left_inv x := by
    funext i
    rcases i with i | ⟨i, a⟩ | l
    · rw [show i = 0 from Subsingleton.elim _ _]; rfl
    · rw [show i = 0 from Subsingleton.elim _ _]; rfl
    · rfl
  right_inv q := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with a | l <;> rfl

/-- The coordinates as a continuous linear equivalence. -/
def coordN : (IxN → ℝ) ≃L[ℝ] (Θ → ℝ) × ℝ :=
  (coordNLin (d₂ := d₂) (Y := Y)).toContinuousLinearEquiv

theorem ncJ_coord (n : ℕ) (c : ℝ) (F : MvPolynomial Θ ℝ) (t : ℝ) (q : (Θ → ℝ) × ℝ) (b' : Θ) :
    ncJ n c F t (coordNInv q) b' = eval (zA (c + t * q.2 ^ n) q.1) (pderiv b' F) := by
  unfold ncJ
  congr 2
  funext i
  rcases i with a | l
  · simp only [Sum.elim_inl, ncZ, Fin.sum_univ_one, zA]
    show q.1 (Sum.inl a) * (c + q.2 ^ n * t) = q.1 (Sum.inl a) * (c + t * q.2 ^ n)
    ring
  · rfl

/-- **`X_t` in the coordinates `((W, y), v)`**: `(∇_{(W,y)} G(A), (n/v)(A − c) G'(A))`,
`A = c + t v^n`. -/
theorem coordN_ncGrad (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (F : MvPolynomial Θ ℝ) (t : ℝ)
    (q : (Θ → ℝ) × ℝ) (hv : q.2 ≠ 0) :
    coordN (ncGrad n c F t (coordN.symm q)) =
      (polyEval (atField (scalePoly F) (c + t * q.2 ^ n)) q.1,
        (n / q.2) * eval q.1 ((PpolyN F c).eval (C (c + t * q.2 ^ n)))) := by
  rw [show coordN.symm q = coordNInv q from rfl, show ∀ z, coordN z = coordNFun z from fun _ => rfl]
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases i with a | l
    · simp only [coordNFun, Sum.elim_inl, polyEval, atField, eval_pderiv_scalePoly_eval]
      show ncJ n c F t (coordNInv q) (Sum.inl a) * (c + q.2 ^ n * t) = _
      rw [ncJ_coord]
      ring
    · simp only [coordNFun, Sum.elim_inr, polyEval, atField, eval_pderiv_scalePoly_eval]
      show ncJ n c F t (coordNInv q) (Sum.inr l) = _
      rw [ncJ_coord, one_mul]
  · simp only [coordNFun, eval_PpolyN_eval]
    show ∑ a, ncJ n c F t (coordNInv q) (Sum.inl a) *
      (n * q.2 ^ (n - 1) * t * q.1 (Sum.inl a)) = _
    simp only [ncJ_coord, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

end

end OneNeuron

end Heavy

end ConservationLaws
