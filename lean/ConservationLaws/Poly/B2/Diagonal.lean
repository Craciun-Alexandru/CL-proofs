/-
WP-B2 of the blueprint `polynomial-b2` (§2.2, Lemma DIAG), the part tied to the frozen
system: specialization of the slow parameters, the fast bracket over `ℝ[v]`, and the diagonal
fields with their brackets.

* `specY yc : ℝ[v, y] →ₐ ℝ[v]`: the slow variables are set to the real values `yc`.
  `specY_pderiv`: it commutes with `∂_{v_j}`; `specY_bracket_fst`: the fast part of a bracket
  specializes to the fast bracket `fbr` of the specialized fast parts.
* `diag α p = Σ_i α_i v_i^p ∂_i` and `fbr_diag` (the bracket of diagonal fields
  `[X, Y] = Σ (q − p) α_i β_i v_i^{p+q−1} ∂_i`), `adDiag` (iterated brackets).
-/
import ConservationLaws.Poly.B2.FastWords
import ConservationLaws.Poly.B2.Eval

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ} {ι : Type}

/-! ### Fast fields over `ℝ[v]` -/

/-- The bracket of fast polynomial fields on `ℝ^n`: `[f, g]_i = Σ_j (f_j ∂_j g_i − g_j ∂_j f_i)`
(Mathlib's convention). -/
noncomputable def fbr (f g : Fin n → MvPolynomial (Fin n) ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i => ∑ j, (f j * pderiv j (g i) - g j * pderiv j (f i))

/-! ### Specialization of the slow parameters -/

/-- Setting the slow variables to real values. -/
noncomputable def specY (yc : ι → ℝ) : A n ι →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (Sum.elim X fun j => C (yc j))

theorem eval_specY [Fintype ι] (yc : ι → ℝ) (v : Fin n → ℝ) (p : A n ι) :
    eval v (specY yc p) = eval (vy v yc) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specY]
  | add p q hp hq => simp [hp, hq]
  | mul_X p x hp =>
    rcases x with i | j <;> simp [specY, hp, vy] at * <;> rw [← hp]

theorem specY_pderiv (yc : ι → ℝ) (j : Fin n) (p : A n ι) :
    specY yc (pderiv (Sum.inl j) p) = pderiv j (specY yc p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [specY]
  | add p q hp hq => simp [hp, hq]
  | mul_X p x hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, map_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rcases x with i | k
    · simp [specY, pderiv_X, Pi.single_apply]
    · simp [specY]

theorem specY_dv (yc : ι → ℝ) (f : Fin n → A n ι) (p : A n ι) :
    specY yc (dv f p) = ∑ j, specY yc (f j) * pderiv j (specY yc p) := by
  simp [dv, specY_pderiv]

/-- The fast part of a bracket specializes to the fast bracket. -/
theorem specY_bracket_fst (yc : ι → ℝ) (W₁ W₂ : PField n ι) :
    (fun i => specY yc ((bracket W₁ W₂).1 i))
      = fbr (fun i => specY yc (W₁.1 i)) (fun i => specY yc (W₂.1 i)) := by
  funext i
  simp only [bracket, map_sub, specY_dv, fbr, Finset.sum_sub_distrib]

/-! ### Diagonal fields -/

/-- The diagonal field `Σ_i α_i v_i^p ∂_i`. -/
noncomputable def diag (α : Fin n → ℝ) (p : ℕ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i => C (α i) * X i ^ p

theorem X_pow_mul_pderiv_X_pow (i : Fin n) (p q : ℕ) :
    (X i ^ p * pderiv i (X i ^ q) : MvPolynomial (Fin n) ℝ) = C (q : ℝ) * X i ^ (p + q - 1) := by
  rw [Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul]
  rcases q with _ | q
  · simp
  · rw [Nat.add_sub_cancel, Nat.add_succ_sub_one, pow_add]
    push_cast
    simp only [map_add, map_one, map_natCast]
    ring

/-- **The bracket of diagonal fields** (blueprint §2.2):
`[Σ α_i v_i^p ∂_i, Σ β_i v_i^q ∂_i] = Σ (q − p) α_i β_i v_i^{p+q−1} ∂_i`. -/
theorem fbr_diag (α β : Fin n → ℝ) (p q : ℕ) :
    fbr (diag α p) (diag β q) = diag (fun i => ((q : ℝ) - p) * α i * β i) (p + q - 1) := by
  classical
  funext i
  simp only [fbr, diag]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_C_mul, pderiv_C_mul]
    have e1 : C (α i) * X i ^ p * (C (β i) * pderiv i (X i ^ q))
        = C (α i * β i) * (X i ^ p * pderiv i (X i ^ q)) := by rw [C_mul]; ring
    have e2 : C (β i) * X i ^ q * (C (α i) * pderiv i (X i ^ p))
        = C (α i * β i) * (X i ^ q * pderiv i (X i ^ p)) := by rw [C_mul]; ring
    rw [e1, e2, X_pow_mul_pderiv_X_pow, X_pow_mul_pderiv_X_pow, add_comm q p]
    simp only [map_mul, map_sub]
    ring
  · intro j _ hj
    have h0 : ∀ (c : ℝ) (m : ℕ), pderiv j (C c * X i ^ m : MvPolynomial (Fin n) ℝ) = 0 := by
      intro c m
      rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_of_ne (Ne.symm hj), smul_zero,
        smul_zero, mul_zero]
    rw [h0, h0, mul_zero, mul_zero, sub_zero]
  · intro h; exact absurd (mem_univ i) h

/-- The coefficient of `ad_X^j Y` for diagonal fields of exponents `p` and `q`. -/
noncomputable def adCoeff (p q : ℕ) (j : ℕ) : ℝ :=
  ∏ l ∈ range j, (((q + l * (p - 1) : ℕ) : ℝ) - p)

/-- **Iterated brackets of diagonal fields**: for `p ≥ 1`,
`ad_{diag α p}^j (diag β q) = diag (c_j α^j β) (q + j (p − 1))`. -/
theorem iter_fbr_diag (α β : Fin n → ℝ) {p : ℕ} (hp : 1 ≤ p) (q j : ℕ) :
    (fbr (diag α p))^[j] (diag β q)
      = diag (fun i => adCoeff p q j * α i ^ j * β i) (q + j * (p - 1)) := by
  induction j with
  | zero => simp [adCoeff]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, fbr_diag]
    congr 1
    · funext i
      simp only [adCoeff, Finset.prod_range_succ]
      ring
    · rw [Nat.succ_mul]; omega

end PolyB2

end ConservationLaws
