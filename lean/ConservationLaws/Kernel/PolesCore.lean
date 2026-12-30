/-
The algebraic core of the proof of Theorem `app-thm:kernel` (d) by poles
(sections/appendix/c-no-laws.tex, "Proof of Theorem `app-thm:kernel` (d)", third paragraph).

Let `σ = p / q` be a rational function and `ζ` a root of `q` of multiplicity `κ ≥ 1` with
`p(ζ) ≠ 0`, that is a pole of order `κ`. We write `σ(u) = p(u) / q(u)` and
`σ'(u) = (p' q - p q')(u) / q(u)²` (`Poles.comp`, `Poles.compDeriv`).

* `Poles.local_expansion`: at a point where `u` takes the value `ζ` (with any multiplicity) and
  `s σ(u) + σ'(u) v` is regular, `v = (s / κ)(u - ζ) + O((u - ζ)²)`. The paper states this at
  points where `u - ζ` has a simple zero ("Its two highest coefficients give ..."); the
  multiplicity plays no role.
* `Poles.exists_eq_of_expansion`: if moreover `v = O(u²)` at the poles of `u` and `v` is
  regular where `u` is, the quotient of `v - c (u - ζ)` by `(u - ζ)²` is regular on the whole
  sphere, hence a constant ("It is therefore a constant").
* `Poles.eq_of_two_expansions`, `Poles.eq_zero_of_two_poles`: two distinct poles `ζ ≠ ζ'` of
  `σ` force `s = 0` and `v = 0` ("A polynomial of degree at most two which vanishes at two
  points and has equal derivatives there is zero"). The two poles need not have the same
  order: the derivatives at `ζ, ζ'` are `s/κ, s/κ'`, while a polynomial of degree at most two
  vanishing at both has opposite derivatives there.
* `Poles.min_le_of_pole_bound`: the bound of the paper, order at most `N + 1` at a pole of
  order `N`, implies `v = O(u²)` there.

The valuations are abstract (`ν : AddValuation K (WithTop ℤ)`, trivial on `ℂ`); for the Riemann
sphere they are `Poles.place` (`Poles.eq_zero_of_two_poles_sphere`).
-/
import ConservationLaws.Kernel.PolesPlaces

namespace ConservationLaws

namespace Poles

open Polynomial

noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- `σ(u)` for the rational function `σ = p / q`. -/
def comp (p q : ℂ[X]) (u : K) : K := aeval u p / aeval u q

/-- `σ'(u)` for `σ = p / q`, with `σ' = (p' q - p q') / q²`. -/
def compDeriv (p q : ℂ[X]) (u : K) : K :=
  aeval u (derivative p * q - p * derivative q) / aeval u q ^ 2

theorem withTop_lt_add {a b : WithTop ℤ} (ha : a ≠ ⊤) (hb : 0 < b) : a < b + a := by
  induction a using WithTop.recTopCoe with
  | top => exact absurd rfl ha
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b =>
      have : (0 : ℤ) < b := WithTop.coe_lt_coe.mp hb
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      omega

section Val

variable (ν : AddValuation K (WithTop ℤ))
  (hν : ∀ c : ℂ, c ≠ 0 → ν (algebraMap ℂ K c) = 0)
include hν

theorem val_const_nonneg (c : ℂ) : 0 ≤ ν (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [hν c hc]

theorem val_aeval_nonneg {u : K} (hu : 0 ≤ ν u) (r : ℂ[X]) : 0 ≤ ν (aeval u r) := by
  refine Polynomial.induction_on r (fun a => ?_) (fun f g hf hg => ?_) (fun n a _ => ?_)
  · rw [aeval_C]
    exact val_const_nonneg ν hν a
  · rw [map_add]
    exact le_trans (le_min hf hg) (ν.map_add _ _)
  · rw [map_mul, aeval_C, map_pow, aeval_X, ν.map_mul, ν.map_pow]
    exact add_nonneg (val_const_nonneg ν hν a) (nsmul_nonneg hu _)

theorem val_nonneg_of_sub {u : K} {ζ : ℂ} (hu : 0 ≤ ν (u - algebraMap ℂ K ζ)) : 0 ≤ ν u := by
  have := ν.map_add (u - algebraMap ℂ K ζ) (algebraMap ℂ K ζ)
  rw [sub_add_cancel] at this
  exact le_trans (le_min hu (val_const_nonneg ν hν ζ)) this

theorem val_aeval_of_eval_ne_zero {u : K} {ζ : ℂ} (hu : 0 < ν (u - algebraMap ℂ K ζ))
    {r : ℂ[X]} (hr : r.eval ζ ≠ 0) : ν (aeval u r) = 0 := by
  have hu0 := val_nonneg_of_sub ν hν hu.le
  have e : aeval u r = (u - algebraMap ℂ K ζ) * aeval u (r /ₘ (X - C ζ)) +
      algebraMap ℂ K (r.eval ζ) := by
    conv_lhs => rw [← modByMonic_add_div r (X - C ζ)]
    rw [modByMonic_X_sub_C_eq_C_eval, map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C]
    ring
  rw [e, ν.map_add_eq_of_lt_right, hν _ hr]
  rw [hν _ hr, ν.map_mul]
  exact lt_of_lt_of_le hu (le_add_of_nonneg_right (val_aeval_nonneg ν hν hu0 _))

/-- **The local expansion** ("At a point with `u_i = ζ` the sum `ẇ_i σ(u_i) + w_i σ'(u_i) u̇_i`
is regular. Its two highest coefficients give `u̇_i = (s_i/κ)(u_i - ζ) + O((u_i - ζ)²)`"). Here
`σ = p / q` with `q = (X - ζ)^κ q₁`, `κ = k + 1`, `p(ζ) ≠ 0`, `q₁(ζ) ≠ 0`, and `ν` is the order
at a point where `u` takes the value `ζ`, with any multiplicity. -/
theorem local_expansion {p q₁ : ℂ[X]} {ζ s : ℂ} {k : ℕ} (hp : p.eval ζ ≠ 0)
    (hq₁ : q₁.eval ζ ≠ 0) {u v : K} (hu : 0 < ν (u - algebraMap ℂ K ζ))
    (hu' : u - algebraMap ℂ K ζ ≠ 0)
    (hreg : 0 ≤ ν (algebraMap ℂ K s * comp p ((X - C ζ) ^ (k + 1) * q₁) u +
      compDeriv p ((X - C ζ) ^ (k + 1) * q₁) u * v)) :
    ν ((u - algebraMap ℂ K ζ) ^ 2) ≤
      ν (v - algebraMap ℂ K (s / (k + 1)) * (u - algebraMap ℂ K ζ)) := by
  have hu0 := val_nonneg_of_sub ν hν hu.le
  have hP : ν (aeval u p) = 0 := val_aeval_of_eval_ne_zero ν hν hu hp
  have hQ : ν (aeval u q₁) = 0 := val_aeval_of_eval_ne_zero ν hν hu hq₁
  have hQ0 : aeval u q₁ ≠ 0 := by
    intro h
    rw [h, ν.map_zero] at hQ
    exact WithTop.top_ne_zero hQ
  have hD : 0 ≤ ν (aeval u (derivative p * q₁ - p * derivative q₁)) :=
    val_aeval_nonneg ν hν hu0 _
  have hκ : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hκK : algebraMap ℂ K ((k : ℂ) + 1) ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have hκv : ν (algebraMap ℂ K ((k : ℂ) + 1)) = 0 := hν _ hκ
  set t := u - algebraMap ℂ K ζ with ht
  set P := aeval u p with hPdef
  set Q := aeval u q₁ with hQdef
  set D := aeval u (derivative p * q₁ - p * derivative q₁) with hDdef
  set E := algebraMap ℂ K s * comp p ((X - C ζ) ^ (k + 1) * q₁) u +
      compDeriv p ((X - C ζ) ^ (k + 1) * q₁) u * v with hE
  set κ := algebraMap ℂ K ((k : ℂ) + 1) with hκdef
  have h1 : aeval u ((X - C ζ) ^ (k + 1) * q₁) = t ^ (k + 1) * Q := by
    simp [ht, hQdef]
  have h2 : aeval u (derivative p * ((X - C ζ) ^ (k + 1) * q₁) -
      p * derivative ((X - C ζ) ^ (k + 1) * q₁)) = t ^ k * (t * D - κ * P * Q) := by
    simp only [derivative_mul, derivative_X_sub_C_pow, map_sub, map_mul, map_add, map_pow,
      aeval_X, aeval_C, ht, hPdef, hQdef, hDdef, hκdef, Nat.add_sub_cancel]
    simp only [map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one]
    ring
  have key : E * (t ^ 2 * t ^ k * Q ^ 2) =
      P * Q * (algebraMap ℂ K s * t - κ * v) + t * D * v := by
    have ht0 : t ≠ 0 := hu'
    rw [hE, comp, compDeriv, h1, h2]
    field_simp
    ring
  -- the order of the numerator
  have hB : ν (t ^ 2) ≤ ν (P * Q * (algebraMap ℂ K s * t - κ * v) + t * D * v) := by
    rw [← key, ν.map_mul, ν.map_mul, ν.map_mul, ν.map_pow Q, hQ, ν.map_pow t k]
    have hk : 0 ≤ k • ν t := nsmul_nonneg hu.le k
    rw [nsmul_zero, add_zero]
    calc ν (t ^ 2) = 0 + (ν (t ^ 2) + 0) := by rw [zero_add, add_zero]
      _ ≤ ν E + (ν (t ^ 2) + k • ν t) := add_le_add hreg (add_le_add le_rfl hk)
  have htv : ν t ≠ ⊤ := ν.ne_top_iff.mpr hu'
  have ht2 : ν (t ^ 2) = ν t + ν t := by rw [ν.map_pow, two_nsmul]
  -- first `ν v ≥ ν t`
  have hv : ν t ≤ ν v := by
    by_contra hlt
    push Not at hlt
    have hvtop : ν v ≠ ⊤ := ne_top_of_lt hlt
    have e : P * Q * (algebraMap ℂ K s * t - κ * v) + t * D * v =
        -(κ * P * Q * v) + (P * Q * algebraMap ℂ K s * t + t * D * v) := by ring
    have hval1 : ν (-(κ * P * Q * v)) = ν v := by
      rw [ν.map_neg, ν.map_mul, ν.map_mul, ν.map_mul, hκv, hP, hQ, zero_add, zero_add, zero_add]
    have hlt1 : ν v < ν (P * Q * algebraMap ℂ K s * t) := by
      rw [ν.map_mul, ν.map_mul, ν.map_mul, hP, hQ, zero_add, zero_add]
      exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (val_const_nonneg ν hν s))
    have hlt2 : ν v < ν (t * D * v) := by
      rw [ν.map_mul, ν.map_mul]
      exact withTop_lt_add hvtop (lt_of_lt_of_le hu (le_add_of_nonneg_right hD))
    have hlt3 : ν v < ν (P * Q * algebraMap ℂ K s * t + t * D * v) :=
      lt_of_lt_of_le (lt_min hlt1 hlt2) (ν.map_add _ _)
    have hBv : ν (P * Q * (algebraMap ℂ K s * t - κ * v) + t * D * v) = ν v := by
      rw [e, ν.map_add_eq_of_lt_left (by rwa [hval1]), hval1]
    rw [hBv, ht2] at hB
    exact absurd (lt_of_le_of_lt hB hlt) (not_lt.mpr (le_of_lt (withTop_lt_add htv hu)))
  -- then the second coefficient
  have htDv : ν (t ^ 2) ≤ ν (t * D * v) := by
    rw [ν.map_mul, ν.map_mul, ht2]
    exact add_le_add (le_add_of_nonneg_right hD) hv
  have hA : ν (t ^ 2) ≤ ν (algebraMap ℂ K s * t - κ * v) := by
    have e : P * Q * (algebraMap ℂ K s * t - κ * v) =
        (P * Q * (algebraMap ℂ K s * t - κ * v) + t * D * v) - t * D * v := by ring
    have := ν.map_sub (P * Q * (algebraMap ℂ K s * t - κ * v) + t * D * v) (t * D * v)
    rw [← e] at this
    have h' : ν (P * Q * (algebraMap ℂ K s * t - κ * v)) = ν (algebraMap ℂ K s * t - κ * v) := by
      rw [ν.map_mul, ν.map_mul, hP, hQ, zero_add, zero_add]
    rw [h'] at this
    exact le_trans (le_min hB htDv) this
  have e : v - algebraMap ℂ K (s / ((k : ℂ) + 1)) * t =
      algebraMap ℂ K (-1 / ((k : ℂ) + 1)) * (algebraMap ℂ K s * t - κ * v) := by
    rw [map_div₀, map_div₀, map_neg, map_one, ← hκdef]
    field_simp
    ring
  rw [e, ν.map_mul]
  have hc : (-1 / ((k : ℂ) + 1)) ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hκ
  rw [hν _ hc, zero_add]
  exact hA

end Val

theorem withTop_add_self_lt {a : WithTop ℤ} (ha : a < 0) : a + a < a := by
  induction a using WithTop.recTopCoe with
  | top => exact absurd ha (not_lt.mpr le_top)
  | coe a =>
    have : a < 0 := WithTop.coe_lt_coe.mp ha
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    omega

theorem withTop_nonneg_of_le_add {a b : WithTop ℤ} (ha : a ≠ ⊤) (h : a ≤ b + a) : 0 ≤ b := by
  induction a using WithTop.recTopCoe with
  | top => exact absurd rfl ha
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => exact le_top
    | coe b =>
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at h
      exact WithTop.coe_le_coe.mpr (by omega)

section Val'

variable (ν : AddValuation K (WithTop ℤ))
  (hν : ∀ c : ℂ, c ≠ 0 → ν (algebraMap ℂ K c) = 0)
include hν

/-- At a pole of `t`, a relation `a t² + b t + d = 0` with constant coefficients is trivial. -/
theorem quad_eq_zero {t : K} (ht : ν t < 0) {a b d : ℂ}
    (h : algebraMap ℂ K a * t ^ 2 + algebraMap ℂ K b * t + algebraMap ℂ K d = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have htop : ν t ≠ ⊤ := ne_top_of_lt ht
  have hbt : ∀ b : ℂ, ν t ≤ ν (algebraMap ℂ K b * t) := fun b => by
    rw [ν.map_mul]
    exact le_add_of_nonneg_left (val_const_nonneg ν hν b)
  have ha : a = 0 := by
    by_contra ha
    have h1 : ν (algebraMap ℂ K a * t ^ 2) = ν t + ν t := by
      rw [ν.map_mul, hν a ha, zero_add, ν.map_pow, two_nsmul]
    have h2 : ν t ≤ ν (algebraMap ℂ K b * t + algebraMap ℂ K d) :=
      le_trans (le_min (hbt b) (le_trans ht.le (val_const_nonneg ν hν d))) (ν.map_add _ _)
    rw [add_assoc] at h
    have h3 := ν.map_add_eq_of_lt_left
      (lt_of_lt_of_le (h1 ▸ withTop_add_self_lt ht) h2)
    rw [h, ν.map_zero, h1] at h3
    exact WithTop.add_ne_top.mpr ⟨htop, htop⟩ h3.symm
  subst ha
  have hb : b = 0 := by
    by_contra hb
    have h1 : ν (algebraMap ℂ K b * t) = ν t := by rw [ν.map_mul, hν b hb, zero_add]
    have h3 := ν.map_add_eq_of_lt_left (x := algebraMap ℂ K b * t) (y := algebraMap ℂ K d)
      (h1 ▸ lt_of_lt_of_le ht (val_const_nonneg ν hν d))
    rw [map_zero, zero_mul, zero_add] at h
    rw [h, ν.map_zero, h1] at h3
    exact htop h3.symm
  subst hb
  refine ⟨rfl, rfl, ?_⟩
  simpa using h

theorem val_sub_const_of_neg {u : K} (hu : ν u < 0) (ζ : ℂ) :
    ν (u - algebraMap ℂ K ζ) = ν u :=
  ν.map_sub_eq_of_lt_left (lt_of_lt_of_le hu (val_const_nonneg ν hν ζ))

end Val'

section Global

variable {ι : Type*} (ν : ι → AddValuation K (WithTop ℤ))
  (hν : ∀ i (c : ℂ), c ≠ 0 → ν i (algebraMap ℂ K c) = 0)
  (hliou : ∀ f : K, (∀ i, 0 ≤ ν i f) → ∃ c : ℂ, f = algebraMap ℂ K c)
include hν hliou

/-- **The quotient is constant** ("the quotient of `u̇_i - (s_i/κ)(u_i - ζ)` by `(u_i - ζ)²` is
regular at these points, and it is regular at the poles of `u_i` ... It is therefore a
constant"). The bound at the poles is `v = O(u²)`, and `v` is regular where `u` is. -/
theorem exists_eq_of_expansion {u v : K} {ζ c : ℂ} (hu : u - algebraMap ℂ K ζ ≠ 0)
    (hv : ∀ i, min 0 (ν i (u ^ 2)) ≤ ν i v)
    (hexp : ∀ i, 0 < ν i (u - algebraMap ℂ K ζ) →
      ν i ((u - algebraMap ℂ K ζ) ^ 2) ≤ ν i (v - algebraMap ℂ K c * (u - algebraMap ℂ K ζ))) :
    ∃ C : ℂ, v = algebraMap ℂ K c * (u - algebraMap ℂ K ζ) +
      algebraMap ℂ K C * (u - algebraMap ℂ K ζ) ^ 2 := by
  set t := u - algebraMap ℂ K ζ with ht
  have hbound : ∀ i, ν i (t ^ 2) ≤ ν i (v - algebraMap ℂ K c * t) := by
    intro i
    by_cases hpos : 0 < ν i t
    · exact hexp i hpos
    push Not at hpos
    have hct : ν i t ≤ ν i (algebraMap ℂ K c * t) := by
      rw [(ν i).map_mul]
      exact le_add_of_nonneg_left (val_const_nonneg (ν i) (hν i) c)
    refine le_trans (le_min ?_ ?_) ((ν i).map_sub _ _)
    · by_cases hneg : ν i u < 0
      · have h1 : ν i t = ν i u := val_sub_const_of_neg (ν i) (hν i) hneg ζ
        have h2 := hv i
        rw [(ν i).map_pow, two_nsmul] at h2 ⊢
        rw [min_eq_right (le_trans (withTop_add_self_lt hneg).le hneg.le)] at h2
        rw [h1]
        exact h2
      · push Not at hneg
        have h0 : ν i t = 0 := le_antisymm hpos
          (le_trans (le_min hneg (val_const_nonneg (ν i) (hν i) ζ)) ((ν i).map_sub _ _))
        have h2 := hv i
        rw [(ν i).map_pow, two_nsmul, min_eq_left (add_nonneg hneg hneg)] at h2
        rw [(ν i).map_pow, h0, nsmul_zero]
        exact h2
    · by_cases hneg : ν i u < 0
      · have h1 : ν i t = ν i u := val_sub_const_of_neg (ν i) (hν i) hneg ζ
        rw [(ν i).map_pow, two_nsmul]
        exact le_trans (h1 ▸ (withTop_add_self_lt hneg).le) hct
      · push Not at hneg
        have h0 : ν i t = 0 := le_antisymm hpos
          (le_trans (le_min hneg (val_const_nonneg (ν i) (hν i) ζ)) ((ν i).map_sub _ _))
        rw [(ν i).map_pow, h0, nsmul_zero]
        exact h0 ▸ hct
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 hu
  obtain ⟨C, hC⟩ := hliou ((v - algebraMap ℂ K c * t) / t ^ 2) (fun i => by
    have htop : ν i (t ^ 2) ≠ ⊤ := (ν i).ne_top_iff.mpr ht2
    refine withTop_nonneg_of_le_add htop ?_
    rw [← (ν i).map_mul, div_mul_cancel₀ _ ht2]
    exact hbound i)
  refine ⟨C, ?_⟩
  rw [← hC]
  field_simp
  ring

/-- **Two poles** ("The same holds at `ζ̄ ≠ ζ` ... A polynomial of degree at most two which
vanishes at two points and has equal derivatives there is zero"), in the form: two expansions
at distinct values `ζ ≠ ζ'` with coefficients `c, c'` force `c' = -c` and
`v = (c / (ζ - ζ')) (u - ζ)(u - ζ')`. -/
theorem eq_of_two_expansions {u v : K} {ζ ζ' c c' : ℂ} (hζ : ζ ≠ ζ')
    (hpole : ∃ i, ν i u < 0) (hv : ∀ i, min 0 (ν i (u ^ 2)) ≤ ν i v)
    (hexp : ∀ i, 0 < ν i (u - algebraMap ℂ K ζ) →
      ν i ((u - algebraMap ℂ K ζ) ^ 2) ≤ ν i (v - algebraMap ℂ K c * (u - algebraMap ℂ K ζ)))
    (hexp' : ∀ i, 0 < ν i (u - algebraMap ℂ K ζ') →
      ν i ((u - algebraMap ℂ K ζ') ^ 2) ≤
        ν i (v - algebraMap ℂ K c' * (u - algebraMap ℂ K ζ'))) :
    c' = -c ∧ v = algebraMap ℂ K (c / (ζ - ζ')) * (u - algebraMap ℂ K ζ) *
      (u - algebraMap ℂ K ζ') := by
  obtain ⟨i, hi⟩ := hpole
  have hne : ∀ ζ : ℂ, u - algebraMap ℂ K ζ ≠ 0 := fun ζ h => by
    rw [sub_eq_zero] at h
    rw [h] at hi
    exact absurd (val_const_nonneg (ν i) (hν i) ζ) (not_le.mpr hi)
  obtain ⟨C, hC⟩ := exists_eq_of_expansion ν hν hliou (hne ζ) hv hexp
  obtain ⟨C', hC'⟩ := exists_eq_of_expansion ν hν hliou (hne ζ') hv hexp'
  have hti : ν i (u - algebraMap ℂ K ζ) < 0 := by
    rw [val_sub_const_of_neg (ν i) (hν i) hi]
    exact hi
  have hδ : ζ - ζ' ≠ 0 := sub_ne_zero.mpr hζ
  have hq : algebraMap ℂ K (C - C') * (u - algebraMap ℂ K ζ) ^ 2 +
      algebraMap ℂ K (c - c' - 2 * C' * (ζ - ζ')) * (u - algebraMap ℂ K ζ) +
      algebraMap ℂ K (-(c' * (ζ - ζ') + C' * (ζ - ζ') ^ 2)) = 0 := by
    simp only [map_sub, map_mul, map_add, map_neg, map_pow, map_ofNat]
    linear_combination hC' - hC
  obtain ⟨h1, h2, h3⟩ := quad_eq_zero (ν i) (hν i) hti hq
  have hc'' : c' + C' * (ζ - ζ') = 0 := by
    have : (ζ - ζ') * (c' + C' * (ζ - ζ')) = 0 := by linear_combination -h3
    exact (mul_eq_zero.mp this).resolve_left hδ
  have hc' : c' = -c := by linear_combination h2 + 2 * hc''
  have hCc : C = c / (ζ - ζ') := by
    rw [eq_div_iff hδ]
    linear_combination (ζ - ζ') * h1 - h2 - hc''
  refine ⟨hc', ?_⟩
  rw [hC, hCc, map_div₀, map_sub]
  have hδK : algebraMap ℂ K ζ - algebraMap ℂ K ζ' ≠ 0 := by
    rw [← map_sub]
    exact (_root_.map_ne_zero _).mpr hδ
  field_simp
  ring

omit hliou in
/-- The expansion at all points where `u` takes the value of a pole `ζ` of `σ = p / q`. -/
theorem expansion_of_pole {p q : ℂ[X]} (hq : q ≠ 0) {ζ s : ℂ} (hpζ : p.eval ζ ≠ 0)
    (hκ : 0 < q.rootMultiplicity ζ) {u v : K} (hu : u - algebraMap ℂ K ζ ≠ 0)
    (hreg : ∀ i, 0 < ν i (u - algebraMap ℂ K ζ) →
      0 ≤ ν i (algebraMap ℂ K s * comp p q u + compDeriv p q u * v)) (i : ι)
    (hi : 0 < ν i (u - algebraMap ℂ K ζ)) :
    ν i ((u - algebraMap ℂ K ζ) ^ 2) ≤ ν i (v - algebraMap ℂ K (s / (q.rootMultiplicity ζ : ℂ)) *
      (u - algebraMap ℂ K ζ)) := by
  obtain ⟨q₁, hq₁, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq ζ
  have hq₁ζ : q₁.eval ζ ≠ 0 := fun h => hndvd (dvd_iff_isRoot.mpr h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hκ.ne'
  have h := hreg i hi
  rw [hq₁, hk] at h
  have := local_expansion (ν i) (hν i) hpζ hq₁ζ hi hu h
  rw [hk]
  push_cast
  exact this

/-- **The one-neuron step of the proof of Theorem `app-thm:kernel` (d) by poles.** Let
`σ = p / q` have two distinct poles `ζ ≠ ζ'` (of any orders). Let `u` have a pole, let `v` be
regular where `u` is and `v = O(u²)` at the poles of `u`, and let `s σ(u) + σ'(u) v` be regular
at all points where `u` takes the value `ζ` or `ζ'`. Then `s = 0` and `v = 0`. -/
theorem eq_zero_of_two_poles {p q : ℂ[X]} (hq : q ≠ 0) {ζ ζ' s : ℂ} (hζ : ζ ≠ ζ')
    (hpζ : p.eval ζ ≠ 0) (hpζ' : p.eval ζ' ≠ 0)
    (hκ : 0 < q.rootMultiplicity ζ) (hκ' : 0 < q.rootMultiplicity ζ')
    {u v : K} (hpole : ∃ i, ν i u < 0) (hv : ∀ i, min 0 (ν i (u ^ 2)) ≤ ν i v)
    (hreg : ∀ i, (0 < ν i (u - algebraMap ℂ K ζ) ∨ 0 < ν i (u - algebraMap ℂ K ζ')) →
      0 ≤ ν i (algebraMap ℂ K s * comp p q u + compDeriv p q u * v)) :
    s = 0 ∧ v = 0 := by
  obtain ⟨i₀, hi₀⟩ := hpole
  have hne : ∀ ζ : ℂ, u - algebraMap ℂ K ζ ≠ 0 := fun ζ h => by
    rw [sub_eq_zero] at h
    rw [h] at hi₀
    exact absurd (val_const_nonneg (ν i₀) (hν i₀) ζ) (not_le.mpr hi₀)
  obtain ⟨hc, hv0⟩ := eq_of_two_expansions ν hν hliou hζ ⟨i₀, hi₀⟩ hv
    (expansion_of_pole ν hν hq hpζ hκ (hne ζ) (fun i hi => hreg i (Or.inl hi)))
    (expansion_of_pole ν hν hq hpζ' hκ' (hne ζ') (fun i hi => hreg i (Or.inr hi)))
  set κ : ℂ := (q.rootMultiplicity ζ : ℂ)
  set κ' : ℂ := (q.rootMultiplicity ζ' : ℂ)
  have hκ0 : κ ≠ 0 := Nat.cast_ne_zero.mpr hκ.ne'
  have hκ0' : κ' ≠ 0 := Nat.cast_ne_zero.mpr hκ'.ne'
  have hsum : κ + κ' ≠ 0 := by
    have : ((q.rootMultiplicity ζ + q.rootMultiplicity ζ' : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    simpa [κ, κ'] using this
  have hs : s = 0 := by
    have e : s * (κ + κ') = (s / κ' + s / κ) * (κ * κ') := by
      field_simp
    rw [hc, neg_add_cancel, zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_right hsum
  refine ⟨hs, ?_⟩
  rw [hv0, hs, zero_div, zero_div, map_zero, zero_mul, zero_mul]

end Global

omit [Algebra ℂ K] in
/-- The bound of the paper ("At a pole of `u_i` of order `N` every variation `u̇_i` has a pole
of order at most `N+1`, and it has no other poles") implies `v = O(u²)` at the poles of `u`. -/
theorem min_le_of_pole_bound (ν : AddValuation K (WithTop ℤ)) {u v : K}
    (hreg : 0 ≤ ν u → 0 ≤ ν v)
    (hpole : ∀ n : ℤ, ν u = n → n < 0 → (((n - 1 : ℤ)) : WithTop ℤ) ≤ ν v) :
    min 0 (ν (u ^ 2)) ≤ ν v := by
  by_cases h : 0 ≤ ν u
  · exact le_trans (min_le_left _ _) (hreg h)
  push Not at h
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hn] at h
  have hn0 : n < 0 := WithTop.coe_lt_coe.mp h
  rw [ν.map_pow, ← hn, two_nsmul, ← WithTop.coe_add]
  exact le_trans (min_le_right _ _)
    (le_trans (WithTop.coe_le_coe.mpr (by omega)) (hpole n hn.symm hn0))

/-- **The one-neuron step on the Riemann sphere**, with the pole bound of the paper. -/
theorem eq_zero_of_two_poles_sphere {p q : ℂ[X]} (hq : q ≠ 0) {ζ ζ' s : ℂ} (hζ : ζ ≠ ζ')
    (hpζ : p.eval ζ ≠ 0) (hpζ' : p.eval ζ' ≠ 0)
    (hκ : 0 < q.rootMultiplicity ζ) (hκ' : 0 < q.rootMultiplicity ζ')
    {u v : RatFunc ℂ} (hpole : ∃ x, place x u < 0)
    (hv : ∀ x, 0 ≤ place x u → 0 ≤ place x v)
    (hvpole : ∀ x (n : ℤ), place x u = n → n < 0 → (((n - 1 : ℤ)) : WithTop ℤ) ≤ place x v)
    (hreg : ∀ x, (0 < place x (u - algebraMap ℂ _ ζ) ∨ 0 < place x (u - algebraMap ℂ _ ζ')) →
      0 ≤ place x (algebraMap ℂ _ s * comp p q u + compDeriv p q u * v)) :
    s = 0 ∧ v = 0 :=
  eq_zero_of_two_poles place (fun x _ hc => place_const x hc)
    (fun _ hf => exists_eq_const_of_regular hf) hq hζ hpζ hpζ' hκ hκ' hpole
    (fun x => min_le_of_pole_bound (place x) (hv x) (hvpole x)) hreg

end

end Poles

end ConservationLaws
