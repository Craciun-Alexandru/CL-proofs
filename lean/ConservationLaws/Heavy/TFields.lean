/-
Coefficient fields in `t` versus the fields at fixed values of `t`.

Blueprint `polynomial-heavy`, §1 (conventions: "an identity `ω(X_t) = R_t` is
an identity in `𝔽[t]`, i.e. coefficientwise") and §5.1 (the coefficient fields `X_t`).

For an output `P = Σ_j t^j P_j` (a polynomial in `t` with coefficients in `ℝ[θ]`) the
coefficient fields are `∇P_j` (`coefField P j`), and the field at a real value `t` is `∇P(t)`
(`atField P t`). Since `∇P(t) = Σ_j t^j ∇P_j` and, conversely, `∇P_j` is a constant linear
combination of the `∇P(t_k)` at `N + 1` distinct nodes (Vandermonde), the two families generate
the same Lie algebra: `lieDim_atField_eq` (`lieDim` of the family indexed by `t ∈ ℝ` equals
`lieDim` of the coefficient family). This lets the width induction (§6.5) work with the fields at
fixed `t`, where the chain rule applies directly.
-/
import ConservationLaws.Heavy.Model
import Mathlib.LinearAlgebra.Vandermonde

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset

variable {σ : Type*} [Fintype σ]

/-- The coefficient field `∇P_j` of `P = Σ_j t^j P_j`. -/
noncomputable def coefField (P : Polynomial (MvPolynomial σ ℝ)) (j : ℕ) :
    σ → MvPolynomial σ ℝ := fun i => pderiv i (P.coeff j)

/-- The field `∇P(t)` at a real value of `t`. -/
noncomputable def atField (P : Polynomial (MvPolynomial σ ℝ)) (t : ℝ) :
    σ → MvPolynomial σ ℝ := fun i => pderiv i (P.eval (C t))

theorem atField_eq_sum (P : Polynomial (MvPolynomial σ ℝ)) (t : ℝ) (i : σ) :
    atField P t i = ∑ j ∈ range (P.natDegree + 1), C (t ^ j) * coefField P j i := by
  rw [atField, Polynomial.eval_eq_sum_range, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← C_pow, mul_comm, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
    coefField]

theorem coefField_eq_zero (P : Polynomial (MvPolynomial σ ℝ)) {j : ℕ} (hj : P.natDegree < j) :
    coefField P j = 0 := by
  funext i
  simp [coefField, Polynomial.coeff_eq_zero_of_natDegree_lt hj]

theorem polyEval_sum_C_mul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (Q : ι → σ → MvPolynomial σ ℝ) :
    polyEval (fun i => ∑ j ∈ s, C (a j) * Q j i) = ∑ j ∈ s, a j • polyEval (Q j) := by
  funext x i
  simp [polyEval, Finset.sum_apply]

theorem lieSpan_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}
    [Nonempty I] {B : I → E → E} {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Y : ι → E → E)
    (hY : ∀ j ∈ s, LieSpan B (Y j)) : LieSpan B (∑ j ∈ s, a j • Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨k⟩ := ‹Nonempty I›
    have := (LieSpan.gen (B := B) k).smul 0
    rwa [zero_smul] at this
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((hY j (mem_insert_self j s)).smul (a j)).add
      (ih fun k hk => hY k (mem_insert_of_mem hk))

/-- **A family polynomial in `t` and its coefficients generate the same Lie algebra**:
for `A_t = Σ_{j ≤ N} t^j B_j` (and `B_j = 0` for `j > N`), `lieDim A = lieDim B`. -/
theorem lieDim_tsum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : ℕ → E → E)
    (N : ℕ) (hB : ∀ j, N < j → B j = 0) (p : E) :
    lieDim (fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j • B j) p = lieDim B p := by
  have h1 : ∀ t : ℝ, LieSpan B (∑ j ∈ range (N + 1), t ^ j • B j) := fun t =>
    lieSpan_sum _ _ _ fun j _ => LieSpan.gen j
  set V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.vandermonde fun k => (k : ℝ)
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro a b h
    have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := h
    exact Fin.ext (by exact_mod_cast h')
  have hVV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV)
  have h2 : ∀ j : ℕ, LieSpan (fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j • B j) (B j) := by
    intro j
    by_cases hj : j < N + 1
    · have hδ : ∀ j' : Fin (N + 1), ∑ k : Fin (N + 1), V⁻¹ ⟨j, hj⟩ k * (k : ℝ) ^ (j' : ℕ) =
          if j' = ⟨j, hj⟩ then 1 else 0 := by
        intro j'
        have := congrFun (congrFun hVV ⟨j, hj⟩) j'
        rw [Matrix.mul_apply] at this
        simp only [V, Matrix.vandermonde_apply] at this
        rw [this, Matrix.one_apply]
        simp [eq_comm]
      have e : B j = ∑ k : Fin (N + 1), V⁻¹ ⟨j, hj⟩ k •
          ∑ j' ∈ range (N + 1), ((k : ℝ)) ^ j' • B j' := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun j' => ∑ k : Fin (N + 1),
          (V⁻¹ ⟨j, hj⟩ k * (k : ℝ) ^ j') • B j')]
        simp only [← Finset.sum_smul, hδ]
        simp
      rw [e]
      exact lieSpan_sum _ _ _ fun k _ => LieSpan.gen (k : ℝ)
    · rw [hB j (by omega)]
      have := (LieSpan.gen (B := fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j • B j) 0).smul 0
      rwa [zero_smul] at this
  exact le_antisymm (Submodule.finrank_mono (lieEval_mono h1 p))
    (Submodule.finrank_mono (lieEval_mono h2 p))

/-- **The coefficient fields and the fields at fixed `t` have the same Lie algebra.** -/
theorem lieDim_atField_eq (P : Polynomial (MvPolynomial σ ℝ)) (x : σ → ℝ) :
    lieDim (fun t : ℝ => polyEval (atField P t)) x =
      lieDim (fun j : ℕ => polyEval (coefField P j)) x := by
  have e : (fun t : ℝ => polyEval (atField P t)) = fun t : ℝ =>
      ∑ j ∈ range (P.natDegree + 1), t ^ j • polyEval (coefField P j) := by
    funext t
    rw [← polyEval_sum_C_mul]
    exact congrArg polyEval (funext (atField_eq_sum P t))
  rw [e]
  refine lieDim_tsum_eq _ _ (fun j hj => ?_) x
  rw [coefField_eq_zero P hj]
  funext y i
  simp [polyEval]

end Heavy

end ConservationLaws
