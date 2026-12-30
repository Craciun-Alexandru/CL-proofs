/-
Positively homogeneous functions of one real variable.

A function `f : ℝ → ℝ` is positively homogeneous of degree `r` if `f (t * z) = t ^ r * f z` for
all `t > 0` (real power `t ^ r`). Then `f z = f 1 * z ^ r` for `z > 0` and
`f z = f (-1) * (-z) ^ r` for `z < 0`; in particular `f` is differentiable off `0`, satisfies
Euler's relation `z f'(z) = r f(z)` there, and `t f'(t z) = t ^ r f'(z)` for `t > 0`.

Used for the sums of homogeneous activations of Lemma `app-s-lem:split` and Proposition
`app-s-prop:nolawres` (sections/appendix/c-no-laws.tex). The statements are independent of the
project.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter Topology

/-- `f : ℝ → ℝ` is **positively homogeneous of degree `r`**: `f (t * z) = t ^ r * f z` for all
`t > 0` and all `z`. -/
def IsPosHomogeneous (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z, f (t * z) = t ^ r * f z

namespace IsPosHomogeneous

variable {f : ℝ → ℝ} {r : ℝ}

theorem eq_of_pos (hf : IsPosHomogeneous f r) {z : ℝ} (hz : 0 < z) : f z = f 1 * z ^ r := by
  have h := hf z hz 1
  rw [mul_one] at h
  rw [h, mul_comm]

theorem eq_of_neg (hf : IsPosHomogeneous f r) {z : ℝ} (hz : z < 0) :
    f z = f (-1) * (-z) ^ r := by
  have h := hf (-z) (neg_pos.mpr hz) (-1)
  rw [show -z * -1 = z by ring] at h
  rw [h, mul_comm]

theorem eventuallyEq_of_pos (hf : IsPosHomogeneous f r) {z : ℝ} (hz : 0 < z) :
    f =ᶠ[𝓝 z] fun y => f 1 * y ^ r := by
  filter_upwards [Ioi_mem_nhds hz] with y hy using hf.eq_of_pos hy

theorem eventuallyEq_of_neg (hf : IsPosHomogeneous f r) {z : ℝ} (hz : z < 0) :
    f =ᶠ[𝓝 z] fun y => f (-1) * (-y) ^ r := by
  filter_upwards [Iio_mem_nhds hz] with y hy using hf.eq_of_neg hy

theorem hasDerivAt_of_pos (hf : IsPosHomogeneous f r) {z : ℝ} (hz : 0 < z) :
    HasDerivAt f (f 1 * (r * z ^ (r - 1))) z :=
  ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul (f 1)).congr_of_eventuallyEq
    (hf.eventuallyEq_of_pos hz)

theorem hasDerivAt_of_neg (hf : IsPosHomogeneous f r) {z : ℝ} (hz : z < 0) :
    HasDerivAt f (-(f (-1) * (r * (-z) ^ (r - 1)))) z := by
  have h := ((Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr hz).ne')).comp z
    (hasDerivAt_neg z)).const_mul (f (-1))
  have h' : HasDerivAt (fun y => f (-1) * (-y) ^ r) (-(f (-1) * (r * (-z) ^ (r - 1)))) z := by
    convert h using 1
    · rfl
    · ring
  exact h'.congr_of_eventuallyEq (hf.eventuallyEq_of_neg hz)

theorem differentiableAt (hf : IsPosHomogeneous f r) {z : ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ f z := by
  rcases lt_or_gt_of_ne hz with h | h
  · exact (hf.hasDerivAt_of_neg h).differentiableAt
  · exact (hf.hasDerivAt_of_pos h).differentiableAt

/-- **Euler's relation** `z f'(z) = r f(z)` for `z ≠ 0`. -/
theorem euler (hf : IsPosHomogeneous f r) {z : ℝ} (hz : z ≠ 0) : z * deriv f z = r * f z := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [(hf.hasDerivAt_of_neg h).deriv, hf.eq_of_neg h]
    have hp : 0 < -z := neg_pos.mpr h
    have : (-z) ^ r = (-z) ^ (r - 1) * (-z) := by
      rw [← Real.rpow_add_one hp.ne']; ring_nf
    rw [this]; ring
  · rw [(hf.hasDerivAt_of_pos h).deriv, hf.eq_of_pos h]
    have : z ^ r = z ^ (r - 1) * z := by
      rw [← Real.rpow_add_one h.ne']; ring_nf
    rw [this]; ring

/-- The derivative is positively homogeneous of degree `r - 1`, in the form
`t f'(t z) = t ^ r f'(z)` for `t > 0` and `z ≠ 0`. -/
theorem mul_deriv_mul (hf : IsPosHomogeneous f r) {t : ℝ} (ht : 0 < t) {z : ℝ} (hz : z ≠ 0) :
    t * deriv f (t * z) = t ^ r * deriv f z := by
  have h1 := hf.euler (mul_ne_zero ht.ne' hz)
  have h2 := hf.euler hz
  rw [hf t ht z] at h1
  have : z * (t * deriv f (t * z)) = z * (t ^ r * deriv f z) := by
    calc z * (t * deriv f (t * z)) = t * z * deriv f (t * z) := by ring
      _ = r * (t ^ r * f z) := h1
      _ = t ^ r * (r * f z) := by ring
      _ = t ^ r * (z * deriv f z) := by rw [h2]
      _ = z * (t ^ r * deriv f z) := by ring
  exact mul_left_cancel₀ hz this

/-- A positively homogeneous function which does not vanish at some `z₀ ≠ 0` does not vanish on
the open half-line containing `z₀`. -/
theorem ne_zero_of_sameSign (hf : IsPosHomogeneous f r) {z₀ z : ℝ} (h0 : f z₀ ≠ 0)
    (hs : 0 < z₀ * z) : f z ≠ 0 := by
  have ht : 0 < z / z₀ := by
    have hz0 : z₀ ≠ 0 := by rintro rfl; simp at hs
    rw [div_eq_mul_inv]
    have : z * z₀⁻¹ = (z₀ * z) / (z₀ * z₀) := by field_simp
    rw [this]
    exact div_pos hs (mul_self_pos.mpr hz0)
  have hz0 : z₀ ≠ 0 := by rintro rfl; simp at hs
  have h := hf (z / z₀) ht z₀
  rw [div_mul_cancel₀ z hz0] at h
  rw [h]
  exact mul_ne_zero (Real.rpow_pos_of_pos ht r).ne' h0

end IsPosHomogeneous
