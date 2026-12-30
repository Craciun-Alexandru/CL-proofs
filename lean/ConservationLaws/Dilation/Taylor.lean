/-
Lemma `an-dil` (dilation test): Taylor series at `0` of real functions of one variable, as formal
power series. `T F` is the Taylor series of `F`; `HasT F p` says that `F` is analytic at `0` with
Taylor series `p`. The map `T` is compatible with sums, products, determinants, polynomials and
dilations `s ↦ f (y s)`, and an analytic function with nonzero Taylor series does not vanish at
small `s ≠ 0`.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

namespace ConservationLaws

namespace Dilation

open scoped Topology Nat
open Finset

/-- The Taylor coefficients of `F` at `0`. -/
noncomputable def tc (F : ℝ → ℝ) (n : ℕ) : ℝ := iteratedDeriv n F 0 / n !

/-- The Taylor series of `F` at `0`. -/
noncomputable def T (F : ℝ → ℝ) : PowerSeries ℝ := PowerSeries.mk (tc F)

@[simp] theorem coeff_T (F : ℝ → ℝ) (n : ℕ) : PowerSeries.coeff n (T F) = tc F n :=
  PowerSeries.coeff_mk _ _

/-- `F` is analytic at `0` with Taylor series `p`. -/
def HasT (F : ℝ → ℝ) (p : PowerSeries ℝ) : Prop := AnalyticAt ℝ F 0 ∧ T F = p

theorem hasT_const (c : ℝ) : HasT (fun _ => c) (PowerSeries.C c) := by
  refine ⟨analyticAt_const, ?_⟩
  ext n
  rw [coeff_T, PowerSeries.coeff_C, tc, iteratedDeriv_const]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne']

theorem HasT.add {F G : ℝ → ℝ} {p r : PowerSeries ℝ} (hF : HasT F p) (hG : HasT G r) :
    HasT (fun s => F s + G s) (p + r) := by
  refine ⟨hF.1.add hG.1, ?_⟩
  rw [← hF.2, ← hG.2]
  ext n
  rw [map_add, coeff_T, coeff_T, coeff_T, tc, tc, tc]
  have h := iteratedDeriv_add (n := n) (hF.1.contDiffAt (n := n)) (hG.1.contDiffAt (n := n))
  have e : (fun s => F s + G s) = F + G := rfl
  rw [e, h, add_div]

theorem HasT.mul {F G : ℝ → ℝ} {p r : PowerSeries ℝ} (hF : HasT F p) (hG : HasT G r) :
    HasT (fun s => F s * G s) (p * r) := by
  refine ⟨hF.1.mul hG.1, ?_⟩
  rw [← hF.2, ← hG.2]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (T F) * PowerSeries.coeff j (T G)), coeff_T, tc]
  have h := iteratedDeriv_mul (n := n) (hF.1.contDiffAt (n := n)) (hG.1.contDiffAt (n := n))
  have e : (fun s => F s * G s) = F * G := rfl
  rw [e, h, Finset.sum_div, Nat.succ_eq_add_one]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hc : (n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i ! : ℝ) ≠ 0 := by positivity
  have h2 : ((n - i)! : ℝ) ≠ 0 := by positivity
  have h3 : (n ! : ℝ) ≠ 0 := by positivity
  rw [coeff_T, coeff_T, tc, tc, div_mul_div_comm, div_eq_div_iff h3 (mul_ne_zero h1 h2), ← hc]
  ring

theorem hasT_sum {κ : Type*} (s : Finset κ) (F : κ → ℝ → ℝ) (p : κ → PowerSeries ℝ)
    (h : ∀ i ∈ s, HasT (F i) (p i)) : HasT (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasT_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem hasT_prod {κ : Type*} (s : Finset κ) (F : κ → ℝ → ℝ) (p : κ → PowerSeries ℝ)
    (h : ∀ i ∈ s, HasT (F i) (p i)) : HasT (fun x => ∏ i ∈ s, F i x) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasT_const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The Taylor series of a determinant is the determinant of the Taylor series. -/
theorem hasT_det {κ : Type*} [Fintype κ] [DecidableEq κ] (M : ℝ → Matrix κ κ ℝ)
    (P : Matrix κ κ (PowerSeries ℝ)) (h : ∀ i j, HasT (fun s => M s i j) (P i j)) :
    HasT (fun s => (M s).det) P.det := by
  simp only [Matrix.det_apply']
  refine hasT_sum _ _ _ fun σ _ => ?_
  have hc := hasT_const (((Equiv.Perm.sign σ : ℤ) : ℝ))
  rw [map_intCast] at hc
  exact hc.mul (hasT_prod _ _ _ fun i _ => h (σ i) i)

theorem hasT_id : HasT (fun s => s) PowerSeries.X := by
  refine ⟨analyticAt_id, ?_⟩
  ext n
  rw [coeff_T, PowerSeries.coeff_X, tc]
  rcases n with _ | _ | n
  · simp
  · simp
  · have h : deriv (fun s : ℝ => s) = fun _ => 1 := by
      funext s
      simp
    rw [iteratedDeriv_succ', h, iteratedDeriv_const]
    simp

theorem hasT_eval (P : Polynomial ℝ) : HasT (fun z => P.eval z) (P : PowerSeries ℝ) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simpa [Polynomial.coe_C] using hasT_const a
  | add p r hp hr =>
    simpa [Polynomial.coe_add] using hp.add hr
  | monomial n a h =>
    have h' := h.mul hasT_id
    have e : (fun z : ℝ => (Polynomial.C a * Polynomial.X ^ (n + 1)).eval z)
        = fun z => (Polynomial.C a * Polynomial.X ^ n).eval z * z := by
      funext z
      simp [pow_succ, mul_assoc]
    rw [e]
    have e2 : ((Polynomial.C a * Polynomial.X ^ (n + 1) : Polynomial ℝ) : PowerSeries ℝ)
        = ((Polynomial.C a * Polynomial.X ^ n : Polynomial ℝ) : PowerSeries ℝ) * PowerSeries.X := by
      rw [← Polynomial.coe_X, ← Polynomial.coe_mul, pow_succ, mul_assoc]
    rw [e2]
    exact h'

theorem eventually_iteratedDeriv_comp_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (y : ℝ) (n : ℕ) :
    (iteratedDeriv n fun s => f (y * s)) =ᶠ[𝓝 0] fun s => y ^ n * iteratedDeriv n f (y * s) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    exact Filter.EventuallyEq.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    have ht : Filter.Tendsto (fun s : ℝ => y * s) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun s : ℝ => y * s := continuous_const.mul continuous_id
      have h := hc.tendsto 0
      rwa [mul_zero] at h
    have hd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv n f) (y * s) := by
      refine (ht.eventually hf.eventually_analyticAt).mono fun s hs => ?_
      have h := (hs.iterated_deriv n).differentiableAt
      rwa [← iteratedDeriv_eq_iterate] at h
    refine hd.mono fun s hs => ?_
    have h1 : HasDerivAt (fun s : ℝ => y * s) y s := by
      simpa using (hasDerivAt_id s).const_mul y
    have h2 := (hs.hasDerivAt.comp s h1).const_mul (y ^ n)
    have h3 := h2.deriv
    simp only [Function.comp_def] at h3
    rw [h3, iteratedDeriv_succ]
    ring

theorem hasT_comp_mul {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (y : ℝ) :
    HasT (fun s => f (y * s)) (PowerSeries.rescale y (T f)) := by
  constructor
  · have hf' : AnalyticAt ℝ f (y * 0) := by simpa using hf
    exact hf'.comp (analyticAt_const.mul analyticAt_id)
  · ext n
    rw [coeff_T, PowerSeries.coeff_rescale, coeff_T, tc, tc,
      (eventually_iteratedDeriv_comp_mul hf y n).eq_of_nhds]
    simp only [mul_zero]
    ring

/-- An analytic function with nonzero Taylor series does not vanish at small `s ≠ 0`. -/
theorem HasT.eventually_ne {F : ℝ → ℝ} {p : PowerSeries ℝ} (hF : HasT F p) (hp : p ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), F s ≠ 0 := by
  rcases hF.1.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply hp
    rw [← hF.2]
    ext n
    have h0 : F =ᶠ[𝓝 0] fun _ => (0 : ℝ) := h
    rw [coeff_T, tc, h0.iteratedDeriv_eq n, iteratedDeriv_const]
    simp
  · exact h

/-- An analytic function with zero Taylor series vanishes near `0`. -/
theorem eventually_eq_zero_of_T {F : ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (h : T F = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), F s = 0 := by
  refine hF.hasFPowerSeriesAt.locally_zero_iff.mpr ?_
  ext1 n
  refine FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ ?_
  have h1 := congrArg (PowerSeries.coeff n) h
  rw [coeff_T] at h1
  simpa [tc] using h1

end Dilation

end ConservationLaws
