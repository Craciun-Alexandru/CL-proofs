/-
Polynomials as functions: iterated derivatives, and power-tameness at `+∞`.

* `Polynomial.iteratedDeriv_eval`: the `i`-th derivative of `x ↦ P(x)` is `x ↦ P^{(i)}(x)`.
* `Polynomial.isPowTame_eval`: a real polynomial vanishes identically or satisfies
  `x^{-K} ≤ |P(x)| ≤ x^K` for all large `x`, for some `K`.
-/
import ConservationLaws.ForMathlib.DominantPower
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Asymptotics

namespace Polynomial

/-- The `i`-th derivative of a polynomial function is the polynomial function of the `i`-th
derivative. -/
theorem iteratedDeriv_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] (P : 𝕜[X]) (i : ℕ) :
    iteratedDeriv i (fun x => P.eval x) = fun x => (derivative^[i] P).eval x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- A real polynomial vanishes, or is bounded above and below by powers of `x` near `+∞`. -/
theorem isPowTame_eval (P : ℝ[X]) : IsPowTame atTop (fun x : ℝ => x) fun x => P.eval x := by
  by_cases hP : P = 0
  · exact Or.inl (Eventually.of_forall fun x => by simp [hP])
  refine Or.inr ⟨P.natDegree + 1, ?_⟩
  set ℓ := P.leadingCoeff
  have hℓ : 0 < |ℓ| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hP)
  have hE := (isEquivalent_atTop_lead P).isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hE, eventually_ge_atTop (max 1 (max (2 / |ℓ|) (3 * |ℓ| / 2)))] with x hx hxl
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hxl
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hx2 : 2 / |ℓ| ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxl
  have hx3 : 3 * |ℓ| / 2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxl
  set d := P.natDegree
  have hd : 1 ≤ x ^ d := one_le_pow₀ hx1
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0] at hx
  change |P.eval x - ℓ * x ^ d| ≤ 1 / 2 * (|ℓ| * x ^ d) at hx
  have hlow : |ℓ| * x ^ d / 2 ≤ |P.eval x| := by
    have := abs_sub_abs_le_abs_sub (ℓ * x ^ d) (P.eval x)
    rw [abs_sub_comm, abs_mul, abs_pow, abs_of_pos hx0] at this
    linarith
  have hup : |P.eval x| ≤ 3 * |ℓ| * x ^ d / 2 := by
    have := abs_sub_abs_le_abs_sub (P.eval x) (ℓ * x ^ d)
    rw [abs_mul, abs_pow, abs_of_pos hx0] at this
    linarith
  constructor
  · calc (x ^ (d + 1))⁻¹ ≤ x⁻¹ := by
          rw [pow_succ]
          exact inv_anti₀ hx0 (le_mul_of_one_le_left hx0.le hd)
      _ ≤ |ℓ| / 2 := by
          rw [inv_le_comm₀ hx0 (by positivity)]
          calc (|ℓ| / 2)⁻¹ = 2 / |ℓ| := by rw [inv_div]
            _ ≤ x := hx2
      _ ≤ |ℓ| * x ^ d / 2 := by
          have := mul_le_mul_of_nonneg_left hd hℓ.le
          linarith
      _ ≤ |P.eval x| := hlow
  · calc |P.eval x| ≤ 3 * |ℓ| / 2 * x ^ d := by linarith
      _ ≤ x * x ^ d := mul_le_mul_of_nonneg_right hx3 (by positivity)
      _ = x ^ (d + 1) := by ring

end Polynomial
