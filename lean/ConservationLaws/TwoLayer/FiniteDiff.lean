/-
One-dimensional tools for Theorem `app-s-thm:two` (i) (sections/appendix/c-no-laws.tex).

The paper applies the operators `∂²_{v_j}`; we use second central differences instead, which kill
the same functions (those which are affine along `v_j`) and need no multivariate calculus.

* `D2 h f z = f (z + h) - 2 f z + f (z - h)`, iterated as `Dl hs f`.
* `iteratedDeriv_eq_zero_of_Dl`: if `Dl hs f = 0` near `z` for all small steps `hs` of length
  `n` and `f` is analytic near `z`, then `f^{(2n)} = 0` near `z`.
* `polyOn_of_iteratedDeriv`: an analytic function with `f^{(N)} = 0` on an open preconnected set
  is a polynomial there.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

namespace ConservationLaws

namespace TwoLayer

open Polynomial Filter Set
open scoped Topology

/-- `f` coincides with a polynomial on `U`. -/
def PolyOn (f : ℝ → ℝ) (U : Set ℝ) : Prop := ∃ p : ℝ[X], ∀ z ∈ U, f z = p.eval z

/-- The second central difference with step `h`. -/
def D2 (h : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun z => f (z + h) - 2 * f z + f (z - h)

/-- Iterated second central differences with the steps `hs`. -/
def Dl : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h :: hs, f => D2 h (Dl hs f)

/-- The total step `∑ |h|`. -/
def rad (hs : List ℝ) : ℝ := (hs.map fun h => |h|).sum

@[simp] theorem rad_nil : rad [] = 0 := rfl

@[simp] theorem rad_cons (h : ℝ) (hs : List ℝ) : rad (h :: hs) = |h| + rad hs := by
  simp [rad]

theorem rad_nonneg (hs : List ℝ) : 0 ≤ rad hs := by
  induction hs with
  | nil => simp
  | cons h hs ih => rw [rad_cons]; exact add_nonneg (abs_nonneg h) ih

theorem rad_le {hs : List ℝ} {η : ℝ} (h : ∀ x ∈ hs, |x| ≤ η) : rad hs ≤ hs.length * η := by
  induction hs with
  | nil => simp
  | cons a hs ih =>
    rw [rad_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    push_cast
    linarith

theorem Dl_const_mul (hs : List ℝ) (a : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    Dl hs (fun y => a * f y) z = a * Dl hs f z := by
  induction hs generalizing z with
  | nil => rfl
  | cons h hs ih => simp only [Dl, D2, ih]; ring

theorem Dl_add (hs : List ℝ) (f g : ℝ → ℝ) (z : ℝ) :
    Dl hs (fun y => f y + g y) z = Dl hs f z + Dl hs g z := by
  induction hs generalizing z with
  | nil => rfl
  | cons h hs ih => simp only [Dl, D2, ih]; ring

theorem analyticAt_shift_add {G : ℝ → ℝ} {z h : ℝ} (hG : AnalyticAt ℝ G (z + h)) :
    AnalyticAt ℝ (fun y => G (y + h)) z :=
  AnalyticAt.comp (g := G) (f := fun y => y + h) hG (by fun_prop)

theorem analyticAt_shift_sub {G : ℝ → ℝ} {z h : ℝ} (hG : AnalyticAt ℝ G (z - h)) :
    AnalyticAt ℝ (fun y => G (y - h)) z :=
  AnalyticAt.comp (g := G) (f := fun y => y - h) hG (by fun_prop)

theorem analyticAt_D2 {G : ℝ → ℝ} {z h : ℝ} (h1 : AnalyticAt ℝ G (z + h))
    (h2 : AnalyticAt ℝ G z) (h3 : AnalyticAt ℝ G (z - h)) : AnalyticAt ℝ (D2 h G) z :=
  ((analyticAt_shift_add h1).sub (analyticAt_const.mul h2)).add (analyticAt_shift_sub h3)

/-- `Dl hs f` is analytic at `z` if `f` is analytic on the closed `rad hs`-neighbourhood. -/
theorem analyticAt_Dl (hs : List ℝ) (f : ℝ → ℝ) :
    ∀ z, (∀ y, |y - z| ≤ rad hs → AnalyticAt ℝ f y) → AnalyticAt ℝ (Dl hs f) z := by
  induction hs with
  | nil => intro z hf; exact hf z (by simp)
  | cons h hs ih =>
    intro z hf
    have key : ∀ w, |w - z| ≤ |h| → AnalyticAt ℝ (Dl hs f) w := fun w hw =>
      ih w fun y hy => hf y (by
        rw [rad_cons]
        calc |y - z| = |(y - w) + (w - z)| := by ring_nf
          _ ≤ |y - w| + |w - z| := abs_add_le _ _
          _ ≤ rad hs + |h| := add_le_add hy hw
          _ = |h| + rad hs := by ring)
    exact analyticAt_D2 (key _ (by simp)) (key _ (by simp)) (key _ (by simp))

/-- Differentiation commutes with `Dl hs` where `f` is analytic. -/
theorem deriv_Dl (hs : List ℝ) (f : ℝ → ℝ) :
    ∀ z, (∀ y, |y - z| ≤ rad hs → AnalyticAt ℝ f y) →
      deriv (Dl hs f) z = Dl hs (deriv f) z := by
  induction hs with
  | nil => intro z _; rfl
  | cons h hs ih =>
    intro z hf
    have hb : ∀ w, |w - z| ≤ |h| → ∀ y, |y - w| ≤ rad hs → AnalyticAt ℝ f y :=
      fun w hw y hy => hf y (by
        rw [rad_cons]
        calc |y - z| = |(y - w) + (w - z)| := by ring_nf
          _ ≤ |y - w| + |w - z| := abs_add_le _ _
          _ ≤ rad hs + |h| := add_le_add hy hw
          _ = |h| + rad hs := by ring)
    have key : ∀ w, |w - z| ≤ |h| → AnalyticAt ℝ (Dl hs f) w := fun w hw =>
      analyticAt_Dl hs f w (hb w hw)
    have e1 : |z + h - z| ≤ |h| := by simp
    have e2 : |z - z| ≤ |h| := by simp
    have e3 : |z - h - z| ≤ |h| := by simp
    have d1 := (analyticAt_shift_add (key _ e1)).differentiableAt
    have d2 := (key _ e2).differentiableAt
    have d3 := (analyticAt_shift_sub (key _ e3)).differentiableAt
    show deriv (fun y => Dl hs f (y + h) - 2 * Dl hs f y + Dl hs f (y - h)) z
      = Dl hs (deriv f) (z + h) - 2 * Dl hs (deriv f) z + Dl hs (deriv f) (z - h)
    refine ((d1.hasDerivAt.sub (d2.hasDerivAt.const_mul 2)).add d3.hasDerivAt).deriv.trans ?_
    rw [deriv_comp_add_const, deriv_comp_sub_const,
      ih _ (hb _ e1), ih _ (hb _ e2), ih _ (hb _ e3)]

/-- If `D2 h G z = 0` for all small `h`, then `G''(z) = 0`. -/
theorem deriv2_eq_zero_of_D2 {G : ℝ → ℝ} {z η : ℝ} (hη : 0 < η)
    (hG : ∀ y, |y - z| < η → AnalyticAt ℝ G y) (h0 : ∀ h, |h| < η → D2 h G z = 0) :
    deriv (deriv G) z = 0 := by
  set k : ℝ → ℝ := fun h => G (z + h) - 2 * G z + G (z - h) with hk
  have hk0 : k =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
    have : |h| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    exact h0 h this
  have hdk : deriv k =ᶠ[𝓝 0] fun h => deriv G (z + h) - deriv G (z - h) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
    have hh' : |h| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have a1 : DifferentiableAt ℝ (fun t => G (z + t)) h :=
      (AnalyticAt.comp (g := G) (f := fun t => z + t) (hG (z + h) (by simpa using hh'))
        (by fun_prop)).differentiableAt
    have a3 : DifferentiableAt ℝ (fun t => G (z - t)) h :=
      (AnalyticAt.comp (g := G) (f := fun t => z - t) (hG (z - h) (by simpa [abs_neg] using hh'))
        (by fun_prop)).differentiableAt
    show deriv (fun t => G (z + t) - 2 * G z + G (z - t)) h = _
    refine ((a1.hasDerivAt.sub (hasDerivAt_const h (2 * G z))).add a3.hasDerivAt).deriv.trans ?_
    rw [deriv_comp_const_add, deriv_comp_const_sub]
    ring
  have h1 : deriv (deriv k) 0 = 0 := by
    rw [(hk0.deriv).deriv_eq]
    simp
  rw [hdk.deriv_eq] at h1
  have hG' : AnalyticAt ℝ (deriv G) z := (hG z (by simpa using hη)).deriv
  have b1 : DifferentiableAt ℝ (fun t => deriv G (z + t)) 0 :=
    (AnalyticAt.comp (g := deriv G) (f := fun t => z + t) (by simpa using hG')
      (by fun_prop)).differentiableAt
  have b3 : DifferentiableAt ℝ (fun t => deriv G (z - t)) 0 :=
    (AnalyticAt.comp (g := deriv G) (f := fun t => z - t) (by simpa using hG')
      (by fun_prop)).differentiableAt
  have h2 : deriv (fun h => deriv G (z + h) - deriv G (z - h)) 0
      = deriv (fun t => deriv G (z + t)) 0 - deriv (fun t => deriv G (z - t)) 0 :=
    (b1.hasDerivAt.sub b3.hasDerivAt).deriv
  rw [h1, deriv_comp_const_add, deriv_comp_const_sub] at h2
  simp only [add_zero, sub_zero] at h2
  linarith

/-- **The one-dimensional step**: if `Dl hs f = 0` near `z` for all steps `hs` of length `n`
with `|h| < η`, and `f` is analytic on the `(n + 2) η`-neighbourhood of `z`, then
`f^{(2n)} = 0` on the `η`-neighbourhood of `z`. -/
theorem iteratedDeriv_eq_zero_of_Dl (n : ℕ) :
    ∀ (f : ℝ → ℝ) (z η : ℝ), 0 < η →
      (∀ y, |y - z| < (n + 2) * η → AnalyticAt ℝ f y) →
      (∀ hs : List ℝ, hs.length = n → (∀ h ∈ hs, |h| < η) → ∀ y, |y - z| < η → Dl hs f y = 0) →
      ∀ y, |y - z| < η → iteratedDeriv (2 * n) f y = 0 := by
  induction n with
  | zero =>
    intro f z η _ _ hD y hy
    have := hD [] rfl (by simp) y hy
    simpa [iteratedDeriv_zero, Dl] using this
  | succ n ih =>
    intro f z η hη hf hD
    have hf' : ∀ y, |y - z| < (n + 2) * η → AnalyticAt ℝ (deriv (deriv f)) y := fun y hy =>
      ((hf y (by push_cast; nlinarith)).deriv).deriv
    have key : ∀ hs : List ℝ, hs.length = n → (∀ h ∈ hs, |h| < η) → ∀ y, |y - z| < η →
        Dl hs (deriv (deriv f)) y = 0 := by
      intro hs hlen hsm y hy
      have hrad : rad hs ≤ n * η := by
        have := rad_le (hs := hs) (η := η) fun x hx => (hsm x hx).le
        rwa [hlen] at this
      -- `f` is analytic on the `rad hs`-neighbourhoods of the points near `y`
      have hfa : ∀ w, |w - y| < η → ∀ u, |u - w| ≤ rad hs → AnalyticAt ℝ f u := by
        intro w hw u hu
        refine hf u ?_
        calc |u - z| = |(u - w) + (w - y) + (y - z)| := by ring_nf
          _ ≤ |u - w| + |w - y| + |y - z| := abs_add_three _ _ _
          _ < ((n + 1 : ℕ) + 2) * η := by push_cast; nlinarith
      have hfa' : ∀ w, |w - y| < η → ∀ u, |u - w| ≤ rad hs → AnalyticAt ℝ (deriv f) u :=
        fun w hw u hu => (hfa w hw u hu).deriv
      -- `Dl hs f'' = (Dl hs f)''`
      have hev : deriv (Dl hs f) =ᶠ[𝓝 y] Dl hs (deriv f) := by
        filter_upwards [Metric.ball_mem_nhds y hη] with w hw
        have hw' : |w - y| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hw
        exact deriv_Dl hs f w (hfa w hw')
      have e : deriv (deriv (Dl hs f)) y = Dl hs (deriv (deriv f)) y := by
        rw [hev.deriv_eq]
        exact deriv_Dl hs (deriv f) y (hfa' y (by simpa using hη))
      rw [← e]
      refine deriv2_eq_zero_of_D2 hη (fun w hw => analyticAt_Dl hs f w (hfa w hw)) ?_
      intro h hh
      have := hD (h :: hs) (by simp [hlen]) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hh
        · exact hsm x hx) y hy
      simpa [Dl] using this
    intro y hy
    have := ih (deriv (deriv f)) z η hη hf' key y hy
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, iteratedDeriv_succ', iteratedDeriv_succ']
    exact this

/-- An antiderivative of a polynomial. -/
theorem exists_derivative_eq (p : ℝ[X]) : ∃ P : ℝ[X], derivative P = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [derivative_add, hP, hQ]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    congr 1
    push_cast
    field_simp

theorem analyticOnNhd_iteratedDeriv {f : ℝ → ℝ} {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U) :
    ∀ N, AnalyticOnNhd ℝ (iteratedDeriv N f) U := by
  intro N
  induction N with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ N ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- An analytic function whose `N`-th derivative vanishes on an open preconnected set `U` is a
polynomial on `U`. -/
theorem polyOn_of_iteratedDeriv {U : Set ℝ} (hU : IsOpen U) (hc : IsPreconnected U) :
    ∀ (N : ℕ) (f : ℝ → ℝ), AnalyticOnNhd ℝ f U → (∀ y ∈ U, iteratedDeriv N f y = 0) →
      PolyOn f U := by
  intro N
  induction N with
  | zero =>
    intro f _ h
    exact ⟨0, fun y hy => by simpa [iteratedDeriv_zero] using h y hy⟩
  | succ N ih =>
    intro f hf h
    obtain ⟨p, hp⟩ := ih (deriv f) hf.deriv fun y hy => by
      rw [← iteratedDeriv_succ']; exact h y hy
    obtain ⟨P, hP⟩ := exists_derivative_eq p
    obtain ⟨c, hc'⟩ := hU.exists_eq_add_of_deriv_eq hc
      (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt)
      (P.differentiable.differentiableOn (s := U)) (g := fun y => P.eval y)
      (fun y hy => by rw [hp y hy, Polynomial.deriv, hP])
    exact ⟨P + C c, fun y hy => by rw [hc' hy]; simp⟩

end TwoLayer

end ConservationLaws
