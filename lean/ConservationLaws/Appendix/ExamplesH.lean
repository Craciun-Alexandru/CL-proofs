/-
The examples of property (H).
Paper: Example `app-ex:H` (sections/appendix/b-property-h.tex).

The class (P) with `z₀ = 0` contains ReLU (`r = 1`, `c₊ = 1`, `c₋ = 0`), leaky ReLU (`r = 1`,
`c₋ = -α c₊`), the absolute value, the monomials `z^n`, the rectified powers `max(0, z)^n`, and
the powers `|z|^r` and `sign(z) |z|^r`; with `z₀ ≠ 0` it contains the shifted versions, in
particular the affine functions `c (z - z₀)`. Each of them is an activation in the sense of the
paper (continuous, `C¹` off the kink `z₀`) with property (H) for `(p, q, r) = (1, -z₀, r)`.

A function of class (P) is a polynomial if and only if `r` is an integer and `c₋ = (-1)^r c₊`
(`isPoly_powerAbout_iff`). Hence ReLU, leaky ReLU with slope `α ≠ 1`, and `|z|` are
non-polynomial; leaky ReLU with slope `α = 1` is the identity.
-/
import ConservationLaws.TwoCount.OneDim
import ConservationLaws.AnalyticCases
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace ConservationLaws

namespace Appendix

namespace ExamplesH

open Set Filter _root_.Polynomial
open scoped Topology

/-! ### The examples -/

/-- ReLU, `max(z, 0)`. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- Leaky ReLU with slope `α`: `z` for `z ≥ 0` and `α z` for `z < 0`. -/
noncomputable def leakyRelu (α : ℝ) (z : ℝ) : ℝ := if 0 ≤ z then z else α * z

/-- The rectified power `max(0, z)^n`. -/
noncomputable def rectPow (n : ℕ) (z : ℝ) : ℝ := max 0 z ^ n

/-- The power `|z|^r` with a real exponent. -/
noncomputable def absPow (r : ℝ) (z : ℝ) : ℝ := |z| ^ r

/-- The odd power `sign(z) |z|^r` with a real exponent. -/
noncomputable def signPow (r : ℝ) (z : ℝ) : ℝ := Real.sign z * |z| ^ r

theorem relu_eq : relu = powerAbout 1 0 0 1 := by
  funext z
  rcases le_or_gt 0 z with h | h
  · rw [powerAbout_of_le h, relu, max_eq_left h]; simp
  · rw [powerAbout_of_lt h, relu, max_eq_right h.le]; simp

theorem leakyRelu_eq (α : ℝ) : leakyRelu α = powerAbout 1 (-α) 0 1 := by
  funext z
  rcases le_or_gt 0 z with h | h
  · rw [powerAbout_of_le h]; simp [leakyRelu, h]
  · rw [powerAbout_of_lt h]; simp [leakyRelu, not_le.mpr h]

theorem abs_eq_powerAbout : (fun z : ℝ => |z|) = powerAbout 1 1 0 1 := by
  funext z
  rcases le_or_gt 0 z with h | h
  · rw [powerAbout_of_le h, abs_of_nonneg h]; simp
  · rw [powerAbout_of_lt h, abs_of_neg h]; simp

theorem pow_eq_powerAbout (n : ℕ) :
    (fun z : ℝ => z ^ n) = powerAbout 1 ((-1) ^ n) 0 n := by
  funext z
  rcases le_or_gt 0 z with h | h
  · rw [powerAbout_of_le h, sub_zero, Real.rpow_natCast, one_mul]
  · rw [powerAbout_of_lt h, zero_sub, Real.rpow_natCast, ← mul_pow]
    simp

theorem rectPow_eq {n : ℕ} (hn : n ≠ 0) : rectPow n = powerAbout 1 0 0 n := by
  funext z
  rcases le_or_gt 0 z with h | h
  · rw [powerAbout_of_le h, rectPow, max_eq_right h, sub_zero, Real.rpow_natCast, one_mul]
  · rw [powerAbout_of_lt h, rectPow, max_eq_left h.le, zero_pow hn, zero_mul]

theorem absPow_eq (r : ℝ) : absPow r = powerAbout 1 1 0 r := by
  funext z
  rcases le_or_gt 0 z with h | h
  · rw [powerAbout_of_le h, absPow, abs_of_nonneg h, sub_zero, one_mul]
  · rw [powerAbout_of_lt h, absPow, abs_of_neg h, zero_sub, one_mul]

theorem signPow_eq {r : ℝ} (hr : 0 < r) : signPow r = powerAbout 1 (-1) 0 r := by
  funext z
  rcases lt_trichotomy z 0 with h | rfl | h
  · rw [powerAbout_of_lt h, signPow, Real.sign_of_neg h, abs_of_neg h, zero_sub]
  · rw [powerAbout_self hr, signPow, Real.sign_zero, zero_mul]
  · rw [powerAbout_of_le h.le, signPow, Real.sign_of_pos h, abs_of_pos h, sub_zero]

/-- The shifted version `σ(z - z₀)` of a power about `0` is the power about `z₀`. -/
theorem powerAbout_shift (cp cm z₀ r : ℝ) :
    (fun z => powerAbout cp cm 0 r (z - z₀)) = powerAbout cp cm z₀ r := by
  funext z
  simp only [powerAbout, sub_nonneg, sub_zero, zero_sub, neg_sub]

/-- The affine function `c (z - z₀)` is the power about `z₀` with `r = 1`, `c₊ = c`,
`c₋ = -c`. -/
theorem affine_eq_powerAbout (c z₀ : ℝ) :
    (fun z => c * (z - z₀)) = powerAbout c (-c) z₀ 1 := by
  funext z
  rcases le_or_gt z₀ z with h | h
  · rw [powerAbout_of_le h, Real.rpow_one]
  · rw [powerAbout_of_lt h, Real.rpow_one]; ring

/-! ### Property (H) for the class (P) -/

/-- **Example `app-ex:H`, the class (P).** A power about `z₀` of degree `r > 0` is an
activation with the kink `z₀`, and has property (H) for `(p, q, r) = (1, -z₀, r)`, both in the
form of the paper (the equation off the kink) and in the form `PropertyH`. -/
theorem classP {σ : ℝ → ℝ} {cp cm z₀ r : ℝ} (hr : 0 < r) (hσ : σ = powerAbout cp cm z₀ r) :
    IsActivation σ {z₀} ∧ PropertyHOff {z₀} σ 1 (-z₀) r ∧ PropertyH σ 1 (-z₀) r := by
  subst hσ
  have h := propertyH_powerAbout cp cm z₀ hr
  have ha := isActivation_powerAbout cp cm z₀ hr
  exact ⟨ha, h.off fun z hz => ha.differentiableAt hz, h⟩

/-- The class (P) with `z₀ = 0`: property (H₀) for `(p, r) = (1, r)`. -/
theorem classP_zero {σ : ℝ → ℝ} {cp cm r : ℝ} (hr : 0 < r) (hσ : σ = powerAbout cp cm 0 r) :
    IsActivation σ {0} ∧ PropertyHOff {0} σ 1 0 r ∧ PropertyH₀ σ 1 r := by
  simpa using classP hr hσ

/-- **ReLU** has property (H₀) with `(p, r) = (1, 1)`. -/
theorem relu_classP : IsActivation relu {0} ∧ PropertyHOff {0} relu 1 0 1 ∧ PropertyH₀ relu 1 1 :=
  classP_zero one_pos relu_eq

/-- **Leaky ReLU** with any slope `α` has property (H₀) with `(p, r) = (1, 1)`. -/
theorem leakyRelu_classP (α : ℝ) :
    IsActivation (leakyRelu α) {0} ∧ PropertyHOff {0} (leakyRelu α) 1 0 1 ∧
      PropertyH₀ (leakyRelu α) 1 1 :=
  classP_zero one_pos (leakyRelu_eq α)

/-- **The absolute value** has property (H₀) with `(p, r) = (1, 1)`. -/
theorem abs_classP :
    IsActivation (fun z : ℝ => |z|) {0} ∧ PropertyHOff {0} (fun z : ℝ => |z|) 1 0 1 ∧
      PropertyH₀ (fun z : ℝ => |z|) 1 1 :=
  classP_zero one_pos abs_eq_powerAbout

/-- **The monomial `z^n`**, `n ≥ 1`, has property (H₀) with `(p, r) = (1, n)`. -/
theorem pow_classP {n : ℕ} (hn : n ≠ 0) :
    IsActivation (fun z : ℝ => z ^ n) {0} ∧ PropertyHOff {0} (fun z : ℝ => z ^ n) 1 0 n ∧
      PropertyH₀ (fun z : ℝ => z ^ n) 1 n :=
  classP_zero (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (pow_eq_powerAbout n)

/-- **The rectified power `max(0, z)^n`**, `n ≥ 1`, has property (H₀) with `(p, r) = (1, n)`. -/
theorem rectPow_classP {n : ℕ} (hn : n ≠ 0) :
    IsActivation (rectPow n) {0} ∧ PropertyHOff {0} (rectPow n) 1 0 n ∧
      PropertyH₀ (rectPow n) 1 n :=
  classP_zero (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (rectPow_eq hn)

/-- **The power `|z|^r`**, `r > 0`, has property (H₀) with `(p, r) = (1, r)`. -/
theorem absPow_classP {r : ℝ} (hr : 0 < r) :
    IsActivation (absPow r) {0} ∧ PropertyHOff {0} (absPow r) 1 0 r ∧ PropertyH₀ (absPow r) 1 r :=
  classP_zero hr (absPow_eq r)

/-- **The power `sign(z) |z|^r`**, `r > 0`, has property (H₀) with `(p, r) = (1, r)`. -/
theorem signPow_classP {r : ℝ} (hr : 0 < r) :
    IsActivation (signPow r) {0} ∧ PropertyHOff {0} (signPow r) 1 0 r ∧
      PropertyH₀ (signPow r) 1 r :=
  classP_zero hr (signPow_eq hr)

/-- **The shifted versions**: if `σ` is a power about `0` of degree `r > 0`, then `σ(z - z₀)`
has property (H) with `(p, q, r) = (1, -z₀, r)`. -/
theorem shift_classP {σ : ℝ → ℝ} {cp cm r : ℝ} (hr : 0 < r) (hσ : σ = powerAbout cp cm 0 r)
    (z₀ : ℝ) :
    IsActivation (fun z => σ (z - z₀)) {z₀} ∧ PropertyHOff {z₀} (fun z => σ (z - z₀)) 1 (-z₀) r ∧
      PropertyH (fun z => σ (z - z₀)) 1 (-z₀) r := by
  subst hσ
  exact classP hr (powerAbout_shift cp cm z₀ r)

/-- **The affine functions** `c (z - z₀)` have property (H) with `(p, q, r) = (1, -z₀, 1)`. -/
theorem affine_classP (c z₀ : ℝ) :
    IsActivation (fun z => c * (z - z₀)) {z₀} ∧
      PropertyHOff {z₀} (fun z => c * (z - z₀)) 1 (-z₀) 1 ∧
      PropertyH (fun z => c * (z - z₀)) 1 (-z₀) 1 :=
  classP one_pos (affine_eq_powerAbout c z₀)

/-! ### Which functions of class (P) are polynomials -/

theorem isPoly_shift_iff {σ : ℝ → ℝ} (z₀ : ℝ) :
    AnalyticStatement.IsPoly (fun z => σ (z - z₀)) ↔ AnalyticStatement.IsPoly σ := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P.comp (X + C z₀), funext fun z => ?_⟩
    have := congrFun hP (z + z₀)
    simp only [add_sub_cancel_right] at this
    simp [this]
  · rintro ⟨P, rfl⟩
    exact ⟨P.comp (X - C z₀), funext fun z => by simp⟩

/-- A non-polynomial function of class (P) about `0` is not a polynomial. -/
theorem not_isPoly_powerAbout_zero {cp cm r : ℝ} (hr : 0 < r) (hcls : TwoCount.ClassPNonPoly cp cm r) :
    ¬ AnalyticStatement.IsPoly (powerAbout cp cm 0 r) := by
  rintro ⟨P, hP⟩
  have hd : ∀ t, deriv (powerAbout cp cm 0 r) t = (derivative P).eval t := fun t => by
    rw [hP]; exact (Polynomial.hasDerivAt P t).deriv
  have h := TwoCount.poly_eq_zero_of_branch hr hcls (P := C r) (η := 1)
    (g := fun t => (derivative P).eval t)
    ((AnalyticOnNhd.eval_polynomial (derivative P)) 0 (mem_univ _)) one_pos
    (fun t ht => by
      rw [← hd, ← TwoCount.sP, TwoCount.deriv_sP_pos ht.1, eval_C]; ring)
    (fun t ht => by
      rw [← hd, ← TwoCount.sP, TwoCount.deriv_sP_neg ht.2, eval_C]; ring)
  exact hr.ne' (C_eq_zero.mp h)

/-- **A function of class (P) is a polynomial if and only if `r` is an integer and
`c₋ = (-1)^r c₊`** (Example `app-ex:H`). -/
theorem isPoly_powerAbout_iff {cp cm z₀ r : ℝ} (hr : 0 < r) (hc : cp ≠ 0 ∨ cm ≠ 0) :
    AnalyticStatement.IsPoly (powerAbout cp cm z₀ r) ↔ ∃ n : ℕ, r = n ∧ cm = (-1) ^ n * cp := by
  rw [← powerAbout_shift, isPoly_shift_iff]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    refine not_isPoly_powerAbout_zero hr ?_ h
    by_cases hi : ∀ n : ℤ, r ≠ n
    · exact Or.inl ⟨hi, hc⟩
    · push Not at hi
      obtain ⟨n, hn'⟩ := hi
      have h0 : 0 ≤ n := by exact_mod_cast (hn' ▸ hr).le
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact Or.inr ⟨m, by simpa using hn', hn m (by simpa using hn')⟩
  · rintro ⟨n, rfl, rfl⟩
    refine ⟨C cp * X ^ n, funext fun z => ?_⟩
    have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rcases le_or_gt 0 z with h | h
    · rw [powerAbout_of_le h, sub_zero, Real.rpow_natCast]; simp
    · rw [powerAbout_of_lt h, zero_sub, Real.rpow_natCast, neg_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      linear_combination (cp * z ^ n) * h1

/-- A power about a point of degree one is a polynomial only if `c₋ = -c₊`. -/
theorem not_isPoly_degree_one {cp cm z₀ : ℝ} (h : cm ≠ -cp) :
    ¬ AnalyticStatement.IsPoly (powerAbout cp cm z₀ 1) := by
  have hc : cp ≠ 0 ∨ cm ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (by rw [h'.1, h'.2, neg_zero])
  rw [isPoly_powerAbout_iff one_pos hc]
  rintro ⟨n, hn, hcm⟩
  have : n = 1 := by exact_mod_cast hn.symm
  subst this
  exact h (by simpa using hcm)

/-- **ReLU is not a polynomial.** -/
theorem relu_not_isPoly : ¬ AnalyticStatement.IsPoly relu := by
  rw [relu_eq]; exact not_isPoly_degree_one (by norm_num)

/-- **Leaky ReLU with slope `α ≠ 1` is not a polynomial.** -/
theorem leakyRelu_not_isPoly {α : ℝ} (hα : α ≠ 1) : ¬ AnalyticStatement.IsPoly (leakyRelu α) := by
  rw [leakyRelu_eq]; exact not_isPoly_degree_one (by intro h; exact hα (by linarith))

/-- **Leaky ReLU with slope `1` is the identity.** -/
theorem leakyRelu_one : leakyRelu 1 = id := by
  funext z; simp [leakyRelu]

/-- **The absolute value is not a polynomial.** -/
theorem abs_not_isPoly : ¬ AnalyticStatement.IsPoly (fun z : ℝ => |z|) := by
  rw [abs_eq_powerAbout]; exact not_isPoly_degree_one (by norm_num)

end ExamplesH

end Appendix

end ConservationLaws
