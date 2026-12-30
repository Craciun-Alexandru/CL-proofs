/-
**The affine case `c = 0` of the path case without biases** (Section `an-rad`, paragraph
"Paths"; blueprint `paths`, Part C).

For `M` affine (`σ^m = a z^m + b`, `c = 0`) the moving-pole step needs no genericity beyond the
separation of the terms (`Paths.noPoleStep_of_c_eq_zero`), so the descent to paths holds
(`Paths.pathDescent_of_c_eq_zero`), and with the chain lemma in the Borel case:

* `AnalyticStatement.algRadMobiusUnbiased_affine`: `algRadMobiusUnbiased` for `c = 0`;
* `Paths.fullRank_sqrt_one_add_sq'`: every bias-free architecture with at least two weight
  layers has full Lie rank for `σ = √(1 + z²)`, unconditionally.
-/
import ConservationLaws.Paths.NetPole
import ConservationLaws.Algebraic.Mobius

namespace ConservationLaws

namespace Paths

open Set Polynomial Module
open scoped Classical

variable {σ : ℝ → ℝ} {m : ℕ} {a b δ : ℝ}

/-- **The descent to paths for `M` affine** (`c = 0`). -/
theorem pathDescent_of_c_eq_zero (hM : MobiusNormal σ m a b 0 δ) (hσ : AnalyticOnNhd ℝ σ univ)
    (hnr : ¬ AnalyticStatement.IsRat σ) (hm : 2 ≤ m) : PathDescent σ :=
  have hσc := AnalyticStatement.nonconst_of_not_isRat hnr
  pathDescent_of_multiSep hM hσ hσc (multiSep_of_noPoleStep hM hσ hσc
    (Alg.indep2_of_not_isRat hσ hnr) (noPoleStep_of_c_eq_zero hσ hσc hm))

/-- `1 + X²` is not a square in `ℝ[X]`. -/
theorem one_add_sq_not_sq (R : ℝ[X]) : R ^ 2 ≠ 1 + X ^ 2 := by
  intro h
  have h1 := congrArg (aeval Complex.I) h
  simp only [map_pow, map_add, map_one, aeval_X, Complex.I_sq] at h1
  have hR : aeval Complex.I R = 0 := by
    have : aeval Complex.I R ^ 2 = 0 := by rw [h1]; ring
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  have h2 := congrArg (fun p => aeval Complex.I (derivative p)) h
  simp only [derivative_pow, derivative_one, derivative_X,
    map_mul, map_pow, map_add, aeval_X, hR, map_natCast] at h2
  simp at h2

theorem sqrtOneAddSq_not_isRat : ¬ AnalyticStatement.IsRat sqrtOneAddSq := by
  rintro ⟨P, Q, hQ, hσ⟩
  have hfun : Q ^ 2 * (1 + X ^ 2) = P ^ 2 := by
    apply Polynomial.funext
    intro z
    have h : sqrtOneAddSq z ^ 2 = 1 + z ^ 2 := by
      rw [sqrtOneAddSq, Real.sq_sqrt (by positivity)]
    rw [hσ] at h
    have hq := hQ z
    simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X]
    field_simp at h
    linarith
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQ 0 (by simp)
  have hdvd : Q ∣ P :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨_, hfun.symm⟩
  obtain ⟨R, rfl⟩ := hdvd
  rw [mul_pow] at hfun
  exact one_add_sq_not_sq R (mul_left_cancel₀ (pow_ne_zero 2 hQ0) hfun).symm

/-- **`σ = √(1 + z²)` without biases, unconditionally** (Section `an-rad`, paragraph "Paths",
case `M` affine: `σ² = z² + 1`): every bias-free architecture `(d_0, …, d_h)` with positive
widths and at least two weight layers has full Lie rank at some parameter. -/
theorem fullRank_sqrt_one_add_sq' {h : ℕ} (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h)
    (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family sqrtOneAddSq ∅).lieRank θ = finrank ℝ (layered d False).Param :=
  fullRank_sqrt_one_add_sq (pathDescent_of_c_eq_zero mobiusNormal_sqrtOneAddSq
    analyticOnNhd_sqrtOneAddSq sqrtOneAddSq_not_isRat le_rfl) d hh hd

end Paths

namespace AnalyticStatement

/-- **The paper's path case `algRadMobiusUnbiased` for `M` affine** (`c = 0`), unconditionally. -/
theorem algRadMobiusUnbiased_affine :
    ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
      ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
        d ≠ 0 → a * d - b * c ≠ 0 → (b ≠ 0 ∨ c ≠ 0) → c = 0 →
        (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → FullRankScalar False σ := by
  intro σ hσ hnr m a b c d hm _ _ hdet hbc hc hS
  subst hc
  have hN : Paths.MobiusNormal σ m a b 0 d := Paths.MobiusNormal.of_eq (by omega) hdet hS
  exact Paths.fullRankScalar_borel hσ hN (Or.inl ⟨rfl, hbc.resolve_right (not_not.mpr rfl)⟩)
    (Paths.pathDescent_of_c_eq_zero hN hσ hnr hm)

end AnalyticStatement

end ConservationLaws
