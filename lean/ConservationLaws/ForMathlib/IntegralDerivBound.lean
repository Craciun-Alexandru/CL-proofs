/-
A function whose derivative is bounded by an integrable function.

If `|f'| ≤ φ` on `(a, b)` with `φ` integrable on `[a, b]`, then `|f b - f a| ≤ ∫_a^b φ`. The
derivative `f'` is not asked to be integrable.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory

namespace intervalIntegral

theorem abs_sub_le_integral_of_abs_deriv_le {f f' φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (φint : IntegrableOn φ (Icc a b)) (hφ : ∀ x ∈ Ioo a b, |f' x| ≤ φ x) :
    |f b - f a| ≤ ∫ y in a..b, φ y := by
  rw [abs_le]
  constructor
  · have h := sub_le_integral_of_hasDeriv_right_of_le (g := fun x => -f x) (g' := fun x => -f' x)
      hab hcont.neg (fun x hx => (hderiv x hx).neg.hasDerivWithinAt) φint
      (fun x hx => (neg_le_abs (f' x)).trans (hφ x hx))
    linarith
  · exact sub_le_integral_of_hasDeriv_right_of_le hab hcont
      (fun x hx => (hderiv x hx).hasDerivWithinAt) φint
      (fun x hx => (le_abs_self (f' x)).trans (hφ x hx))

end intervalIntegral
