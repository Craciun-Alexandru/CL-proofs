/-
The tail decomposition of the chain fields (blueprint `paths`, B2.1 and
B4, in logarithmic coordinates with index `0` = the last weight).

With the fields `G'_l = chainField n l` of the chain of length `n` (the tail) and
`S_k = Σ_l (M_*)_{kl} G'_l` (`Sf`, the components of `M_* T_tail`), the fields of the chain of
length `n + 1` are, with `λ = exp(m s₀)`,

    G₀ = λ · liftF S₀,     G₁ = H0f + liftF S₁,     G₂ = λ⁻¹ · liftF S₂

(`chainField_succ_zero`, `chainField_succ_one`, `chainField_succ_two`). Conversely
`G'_l = Σ_k (M⁻¹_*)_{lk} S_k` (`chainField_eq_sum_Sf`), so the tail fields and the `S_k` generate
the same Lie algebra.
-/
import ConservationLaws.Paths.LiftField

namespace ConservationLaws

namespace Paths

open Mobius VectorField
open scoped ContDiff

variable {m : ℕ} {a b c d : ℝ}

variable (m a b c d) in
/-- The fields `S_k = Σ_l (M_*)_{kl} G'_l` on the tail. -/
noncomputable def Sf (n : ℕ) (k : Fin 3) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun q i => ∑ l, pushMat a b c d k l * chainField m a b c d n l q i

theorem contDiff_Sf (n : ℕ) (k : Fin 3) : ContDiff ℝ ∞ (Sf m a b c d n k) := by
  unfold Sf
  refine contDiff_pi.mpr fun i => ContDiff.sum fun l _ => contDiff_const.mul ?_
  exact (contDiff_pi.mp (contDiff_chainField n l)) i

theorem Sf_apply_eq_push (n : ℕ) (k : Fin 3) (q : Fin n → ℝ) (i : Fin n) :
    Sf m a b c d n k q i = Real.exp (-2 * q i) * push a b c d (coef m a b c d n q i) k := by
  simp only [Sf, chainField, push_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem chainField_succ_zero (n : ℕ) :
    chainField m a b c d (n + 1) 0
      = fun s => Real.exp (m * s 0) • liftF (Sf m a b c d n 0) s := by
  funext s i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chainField, liftF, H]
  · simp only [chainField, coef_succ, Pi.smul_apply, liftF, Fin.cons_succ, smul_eq_mul,
      Sf_apply_eq_push, dil, Matrix.cons_val_zero, Fin.tail]
    ring

theorem chainField_succ_one (n : ℕ) :
    chainField m a b c d (n + 1) 1 = H0f + liftF (Sf m a b c d n 1) := by
  funext s i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chainField, liftF, H, H0f]
  · simp only [chainField, coef_succ, Pi.add_apply, liftF, H0f, Fin.cons_succ,
      Sf_apply_eq_push, dil, Matrix.cons_val_one, Fin.tail, Pi.zero_apply, zero_add,
      Matrix.cons_val_zero]

theorem chainField_succ_two (n : ℕ) :
    chainField m a b c d (n + 1) 2
      = fun s => (Real.exp (m * s 0))⁻¹ • liftF (Sf m a b c d n 2) s := by
  funext s i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chainField, liftF, H]
  · simp only [chainField, coef_succ, Pi.smul_apply, liftF, Fin.cons_succ, smul_eq_mul,
      Sf_apply_eq_push, dil, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.tail]
    ring

/-- The tail fields are combinations of the `S_k`: `G'_l = Σ_k (M⁻¹_*)_{lk} S_k`. -/
theorem chainField_eq_sum_Sf (hΔ : a * d - b * c ≠ 0) (n : ℕ) (l : Fin 3) (q : Fin n → ℝ) :
    chainField m a b c d n l q = ∑ k, pushMat d (-b) (-c) a l k • Sf m a b c d n k q := by
  funext i
  have h := congrFun (push_inv hΔ (fun l => chainField m a b c d n l q i)) l
  simp only [push_eq_sum] at h
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Sf]
  exact h.symm

/-- The entry `(M⁻¹_*)_{01} = bd/(ad - bc)`: the `∂_Y`-coefficient of `M⁻¹_* H`. -/
theorem pushMat_inv_zero_one : pushMat d (-b) (-c) a 0 1 = (a * d - b * c)⁻¹ * (b * d) := by
  simp [pushMat]
  ring

end Paths

end ConservationLaws
