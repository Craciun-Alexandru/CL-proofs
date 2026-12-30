/-
Mish `z · tanh(log(1 + e^z))`: `1, σ, σ'` are independent over the polynomials.

Paper: Theorem `app-thm:known` (2) and Corollary `app-s-cor:list` of
`sections/appendix/c-no-laws.tex` list Mish among the activations without conservation laws.

With `v = e^{-z}` one has `tanh(log(1 + e^z)) = (1 + 2v) / (1 + 2v + 2v²)`, so Mish and its
derivative are rational in `z` and `v`. Multiplying `P₀ + P₁σ + P₂σ' = 0` by `(1 + 2v + 2v²)²`
gives `∑_{n ≤ 4} A_n(z) e^{-nz} = 0` with polynomials `A_n`, and `exp_poly_sum_zero` (the limit
`z → +∞`, repeated) gives `A_n = 0`, hence `P₀ = P₁ = P₂ = 0`.
-/
import ConservationLaws.Dilation.KnownActivations

namespace ConservationLaws

namespace Dilation

open scoped Topology
open Polynomial Filter Real

/-- **Polynomials against the exponentials `e^{-nz}`**: if `∑_{n ≤ N} A_n(z) e^{-nz} = 0` for
all real `z`, with polynomials `A_n`, then `A_n = 0` for `n ≤ N`. -/
theorem exp_poly_sum_zero (N : ℕ) (A : ℕ → ℝ[X])
    (h : ∀ z, ∑ n ∈ Finset.range (N + 1), (A n).eval z * Real.exp (-(n * z)) = 0) :
    ∀ n ≤ N, A n = 0 := by
  induction N generalizing A with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    refine Polynomial.funext fun z => ?_
    simpa using h z
  | succ N ih =>
    have hsplit : ∀ z, (A 0).eval z + Real.exp (-z) *
        ∑ n ∈ Finset.range (N + 1), (A (n + 1)).eval z * Real.exp (-(n * z)) = 0 := by
      intro z
      have hz := h z
      rw [Finset.sum_range_succ'] at hz
      rw [Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at hz
      rw [← hz, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      push_cast
      ring
    have h0 : A 0 = 0 := by
      apply eq_zero_of_tendsto
      have t : Tendsto (fun z => ∑ n ∈ Finset.range (N + 1),
          (A (n + 1)).eval z * Real.exp (-(((n + 1 : ℕ) : ℝ) * z))) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.range (N + 1)) (fun n _ =>
          tendsto_eval_mul_exp (A (n + 1)) (Nat.cast_add_one_pos n))
        simpa using this
      refine t.neg.congr' (Eventually.of_forall fun z => ?_)
      have hz := hsplit z
      rw [Finset.mul_sum] at hz
      have e : ∑ n ∈ Finset.range (N + 1),
          (A (n + 1)).eval z * Real.exp (-(((n + 1 : ℕ) : ℝ) * z))
          = ∑ n ∈ Finset.range (N + 1),
            Real.exp (-z) * ((A (n + 1)).eval z * Real.exp (-(n * z))) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        push_cast
        ring
      rw [e]
      linarith
    have hrest : ∀ z, ∑ n ∈ Finset.range (N + 1),
        (A (n + 1)).eval z * Real.exp (-(n * z)) = 0 := by
      intro z
      have hz := hsplit z
      rw [h0, eval_zero, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'
    have ih' := ih (fun n => A (n + 1)) hrest
    intro n hn
    rcases n with _ | m
    · exact h0
    · exact ih' m (by omega)

/-- Mish, `z · tanh(log(1 + e^z))`. -/
noncomputable def mish (z : ℝ) : ℝ := z * Real.tanh (Real.log (1 + Real.exp z))

theorem tanh_log_one_add_exp (z : ℝ) :
    Real.tanh (Real.log (1 + Real.exp z))
      = (1 + 2 * Real.exp (-z)) / (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2) := by
  have hu := Real.exp_pos z
  have h1 : 0 < 1 + Real.exp z := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg (Real.log _),
    Real.exp_log h1, Real.exp_neg]
  have hD : 0 < 1 + 2 * (Real.exp z)⁻¹ + 2 * (Real.exp z)⁻¹ ^ 2 := by positivity
  field_simp
  ring

theorem mish_eq (z : ℝ) : mish z
    = z * ((1 + 2 * Real.exp (-z)) / (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2)) := by
  rw [mish, tanh_log_one_add_exp]

theorem analyticOnNhd_mish : AnalyticOnNhd ℝ mish Set.univ := by
  intro z _
  have e : mish = fun z =>
      z * ((1 + 2 * Real.exp (-z)) / (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2)) :=
    funext mish_eq
  rw [e]
  have hv : AnalyticAt ℝ (fun z : ℝ => Real.exp (-z)) z := analyticAt_rexp.comp analyticAt_id.neg
  have hD : (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2) ≠ 0 := by positivity
  exact analyticAt_id.mul ((analyticAt_const.add (analyticAt_const.mul hv)).div
    ((analyticAt_const.add (analyticAt_const.mul hv)).add (analyticAt_const.mul (hv.pow 2))) hD)

theorem deriv_mish (z : ℝ) : deriv mish z =
    (1 + 2 * Real.exp (-z)) / (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2)
    + 4 * z * Real.exp (-z) ^ 2 * (1 + Real.exp (-z))
      / (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2) ^ 2 := by
  have e : mish = fun z =>
      z * ((1 + 2 * Real.exp (-z)) / (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2)) :=
    funext mish_eq
  set v := Real.exp (-z) with hvdef
  have hv : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-v) z := by
    have := (hasDerivAt_neg z).exp
    convert this using 1
    rw [hvdef]; ring
  have hN : HasDerivAt (fun z : ℝ => 1 + 2 * Real.exp (-z)) (2 * -v) z :=
    (hv.const_mul 2).const_add 1
  have hD : HasDerivAt (fun z : ℝ => 1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2)
      (2 * -v + 2 * (2 * v * -v)) z := by
    have := (hN.add ((hv.pow 2).const_mul 2))
    convert this using 1
    simp only [Nat.cast_ofNat]; ring
  have hD0 : (1 + 2 * v + 2 * v ^ 2) ≠ 0 := by positivity
  have h : HasDerivAt (fun z : ℝ => z * ((1 + 2 * Real.exp (-z)) /
      (1 + 2 * Real.exp (-z) + 2 * Real.exp (-z) ^ 2))) _ z :=
    (hasDerivAt_id' z).mul (hN.div hD hD0)
  rw [e, h.deriv, ← hvdef]
  field_simp
  ring

theorem mish_global (P0 P1 P2 : ℝ[X])
    (h : ∀ z, P0.eval z + P1.eval z * mish z + P2.eval z * deriv mish z = 0) :
    P0 = 0 ∧ P1 = 0 ∧ P2 = 0 := by
  let A : ℕ → ℝ[X] := fun n =>
    if n = 0 then P0 + X * P1 + P2 else
    if n = 1 then C 4 * P0 + C 4 * X * P1 + C 4 * P2 else
    if n = 2 then C 8 * P0 + C 6 * X * P1 + C 6 * P2 + C 4 * X * P2 else
    if n = 3 then C 8 * P0 + C 4 * X * P1 + C 4 * P2 + C 4 * X * P2 else
    C 4 * P0
  have hA := exp_poly_sum_zero 4 A (fun z => by
    have hz := h z
    rw [deriv_mish, mish_eq] at hz
    set v := Real.exp (-z) with hvdef
    have hpow : ∀ n : ℕ, Real.exp (-(n * z)) = v ^ n := fun n => by
      rw [hvdef, ← Real.exp_natCast_mul]; ring_nf
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hpow]
    simp only [A]
    norm_num
    have hD0 : (1 + 2 * v + 2 * v ^ 2) ≠ 0 := by positivity
    have : (P0.eval z + P1.eval z * (z * ((1 + 2 * v) / (1 + 2 * v + 2 * v ^ 2)))
        + P2.eval z * ((1 + 2 * v) / (1 + 2 * v + 2 * v ^ 2)
          + 4 * z * v ^ 2 * (1 + v) / (1 + 2 * v + 2 * v ^ 2) ^ 2))
        * (1 + 2 * v + 2 * v ^ 2) ^ 2 = 0 := by rw [hz, zero_mul]
    field_simp at this
    linear_combination this)
  have a0 := hA 0 (by norm_num)
  have a1 := hA 3 (by norm_num)
  have a4 := hA 4 (by norm_num)
  simp only [A] at a0 a1 a4
  norm_num at a0 a1 a4
  have hX : (X : ℝ[X]) ≠ 0 := X_ne_zero
  have h0 : P0 = 0 := a4
  have h2 : C 4 * X * P2 = 0 := by linear_combination a1 - C 4 * a0 - (C 8 - C 4) * h0
  have h2' : P2 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd (C_eq_zero.mp h) (by norm_num)
      · exact absurd h hX
    · exact h
  have h1 : X * P1 = 0 := by linear_combination a0 - h0 - h2'
  exact ⟨h0, (mul_eq_zero.mp h1).resolve_left hX, h2'⟩

/-- `1, σ, σ'` are independent over the polynomials for Mish. -/
theorem indep3_mish : Indep3 mish :=
  indep3_of_global analyticOnNhd_mish mish_global

end Dilation

end ConservationLaws
