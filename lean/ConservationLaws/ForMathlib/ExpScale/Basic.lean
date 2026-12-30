/-
**Asymptotic expansions in several exponential scales** (sections/appendix/c-no-laws.tex,
subsection `app-s-sec:calc`, the definitions and Lemma `app-s-lem:calc` (a)).

Fix `p ≥ 1`, rates `λ_ν > 0` (`ν ∈ ι`, finite) such that `n ↦ |n|_λ = ∑ n_ν λ_ν` is injective on
`ℕ^ι` (this holds if the `λ_ν` are linearly independent over `ℚ`), and *scales* `E_ν > 0` with
`E_ν(x) = exp(-λ_ν x^p + O(x^{p-1}))`. Fix an algebra `𝒞` of functions which is *moderate*:
each element vanishes near `+∞` or lies between `x^{-K}` and `x^K` near `+∞`.

A function `Φ` *has the expansion* `∑_n c_n E^n` (`HasExp`) if all `c_n ∈ 𝒞` and for every `M` the
difference `Φ - ∑_{|n|_λ ≤ M} c_n E^n` is `O(exp(-M' x^p))` for some `M' > M`. The coefficients
are a multivariate power series `c : MvPowerSeries ι (ℝ → ℝ)`, so that products of expansions are
products of power series.

Main results:
* `ExpScales.HasExp.coeff_unique`: the coefficients are determined by `Φ` (up to eventual
  equality) (Lemma `app-s-lem:calc` (a)).
* `ExpScales.HasExp.isNull_of_eq_zero` and friends.

The rest of Lemma `app-s-lem:calc` is in `ForMathlib/ExpScale/Algebra.lean` and
`ForMathlib/ExpScale/Comp.lean`.
-/
import ConservationLaws.ForMathlib.DominantPower
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finsupp.Interval
import Mathlib.Order.Preorder.Finsupp

open Filter Finset Real

namespace Asymptotics

/-- **Exponential scales**: `p ≥ 1`, rates `λ_ν > 0` with `n ↦ ∑ n_ν λ_ν` injective, and scales
`E_ν` with `exp(-λ_ν x^p - K x^{p-1}) ≤ E_ν(x) ≤ exp(-λ_ν x^p + K x^{p-1})` near `+∞`. -/
structure ExpScales (ι : Type*) [Fintype ι] where
  /-- The exponent `p` of the gauge `x^p`. -/
  p : ℕ
  one_le_p : 1 ≤ p
  /-- The rates. -/
  lam : ι → ℝ
  lam_pos : ∀ ν, 0 < lam ν
  /-- Different multi-indices have different weights. -/
  inj : ∀ n m : ι →₀ ℕ, ∑ ν, (n ν : ℝ) * lam ν = ∑ ν, (m ν : ℝ) * lam ν → n = m
  /-- The scales. -/
  E : ι → ℝ → ℝ
  /-- The constant in the error term. -/
  K : ℝ
  E_bounds : ∀ ν, ∀ᶠ x in atTop, Real.exp (-(lam ν * x ^ p) - K * x ^ (p - 1)) ≤ E ν x ∧
    E ν x ≤ Real.exp (-(lam ν * x ^ p) + K * x ^ (p - 1))

/-- `log x` and `x^{p-1}` are negligible against `x^p`: for `ε > 0`,
`x^K exp(K₂ x^{p-1}) ≤ exp(ε x^p)` near `+∞`. -/
theorem eventually_pow_mul_exp_le {p : ℕ} (hp : 1 ≤ p) (K : ℕ) (K₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ K * Real.exp (K₂ * x ^ (p - 1)) ≤ Real.exp (ε * x ^ p) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (c := ε / (2 * K + 2)) (by positivity)
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * |K₂| / ε)] with x hx h1 h2
  have hx0 : 0 < x := by linarith
  have hxp : x ≤ x ^ p := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ p := pow_le_pow_right₀ h1 hp
  have hpp : x ^ p = x * x ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq0 : 0 ≤ x ^ (p - 1) := by positivity
  rw [← Real.exp_log (pow_pos hx0 K), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_pow]
  simp only [Real.norm_eq_abs, id, abs_of_pos hx0] at hx
  have hl : Real.log x ≤ ε / (2 * K + 2) * x := le_trans (le_abs_self _) hx
  have h3 : (K : ℝ) * Real.log x ≤ ε / 2 * x := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    calc (K : ℝ) * Real.log x ≤ K * (ε / (2 * K + 2) * x) :=
          mul_le_mul_of_nonneg_left hl hK0
      _ ≤ ε / 2 * x := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hx0.le
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have h4 : K₂ * x ^ (p - 1) ≤ ε / 2 * x ^ p := by
    rw [hpp]
    have : |K₂| ≤ ε / 2 * x := by
      rw [div_le_iff₀ hε] at h2; linarith
    calc K₂ * x ^ (p - 1) ≤ |K₂| * x ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hq0
      _ ≤ ε / 2 * x * x ^ (p - 1) := mul_le_mul_of_nonneg_right this hq0
      _ = ε / 2 * (x * x ^ (p - 1)) := by ring
  have h5 : ε / 2 * x ≤ ε / 2 * x ^ p := mul_le_mul_of_nonneg_left hxp (by positivity)
  linarith

namespace ExpScales

variable {ι : Type*} [Fintype ι] (S : ExpScales ι)

/-- The weight `|n|_λ = ∑ n_ν λ_ν`. -/
def wt (n : ι →₀ ℕ) : ℝ := ∑ ν, (n ν : ℝ) * S.lam ν

/-- The monomial `E^n = ∏ E_ν^{n_ν}`. -/
noncomputable def mono (n : ι →₀ ℕ) (x : ℝ) : ℝ := ∏ ν, S.E ν x ^ n ν

/-- The length `∑ n_ν`, as a real number. -/
def len (n : ι →₀ ℕ) : ℝ := ∑ ν, (n ν : ℝ)

variable {S}

theorem wt_nonneg (n : ι →₀ ℕ) : 0 ≤ S.wt n :=
  Finset.sum_nonneg fun ν _ => mul_nonneg (Nat.cast_nonneg _) (S.lam_pos ν).le

theorem len_nonneg (n : ι →₀ ℕ) : 0 ≤ len n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem wt_add (n m : ι →₀ ℕ) : S.wt (n + m) = S.wt n + S.wt m := by
  simp only [wt, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem wt_zero : S.wt 0 = 0 := by simp [wt]

theorem wt_single (ν : ι) (k : ℕ) : S.wt (Finsupp.single ν k) = k * S.lam ν := by
  classical
  simp only [wt, Finsupp.single_apply]
  rw [Finset.sum_eq_single ν (fun μ _ hμ => by simp [hμ]) (by simp)]
  simp

theorem wt_le_of_le {n m : ι →₀ ℕ} (h : n ≤ m) : S.wt n ≤ S.wt m :=
  Finset.sum_le_sum fun ν _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h ν))
    (S.lam_pos ν).le

theorem wt_inj {n m : ι →₀ ℕ} (h : S.wt n = S.wt m) : n = m := S.inj n m h

theorem coord_le_wt (n : ι →₀ ℕ) (ν : ι) : (n ν : ℝ) * S.lam ν ≤ S.wt n :=
  Finset.single_le_sum (f := fun μ => (n μ : ℝ) * S.lam μ)
    (fun μ _ => mul_nonneg (Nat.cast_nonneg _) (S.lam_pos μ).le) (Finset.mem_univ ν)

@[simp] theorem mono_zero (x : ℝ) : S.mono 0 x = 1 := by simp [mono]

theorem mono_add (n m : ι →₀ ℕ) (x : ℝ) : S.mono (n + m) x = S.mono n x * S.mono m x := by
  simp only [mono, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mono_single [DecidableEq ι] (ν : ι) (k : ℕ) (x : ℝ) :
    S.mono (Finsupp.single ν k) x = S.E ν x ^ k := by
  simp only [mono, Finsupp.single_apply]
  rw [Finset.prod_eq_single ν (fun μ _ hμ => by simp [hμ]) (by simp)]
  simp

/-- The two-sided bound `E^n = exp(-|n|_λ x^p ± K |n| x^{p-1})`. -/
theorem eventually_mono_bounds (n : ι →₀ ℕ) : ∀ᶠ x in atTop,
    Real.exp (-(S.wt n * x ^ S.p) - S.K * len n * x ^ (S.p - 1)) ≤ S.mono n x ∧
    S.mono n x ≤ Real.exp (-(S.wt n * x ^ S.p) + S.K * len n * x ^ (S.p - 1)) := by
  have hall := (eventually_all (ι := ι)).2 S.E_bounds
  filter_upwards [hall] with x hx
  have hlow : Real.exp (-(S.wt n * x ^ S.p) - S.K * len n * x ^ (S.p - 1))
      = ∏ ν, Real.exp (-(S.lam ν * x ^ S.p) - S.K * x ^ (S.p - 1)) ^ n ν := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    simp only [wt, len, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  have hup : Real.exp (-(S.wt n * x ^ S.p) + S.K * len n * x ^ (S.p - 1))
      = ∏ ν, Real.exp (-(S.lam ν * x ^ S.p) + S.K * x ^ (S.p - 1)) ^ n ν := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    simp only [wt, len, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hlow]
    exact Finset.prod_le_prod₀ (fun ν _ => by positivity)
      fun ν _ => pow_le_pow_left₀ (by positivity) (hx ν).1 _
  · rw [hup]
    exact Finset.prod_le_prod₀ (fun ν _ => pow_nonneg ((Real.exp_pos _).le.trans (hx ν).1) _)
      fun ν _ => pow_le_pow_left₀ ((Real.exp_pos _).le.trans (hx ν).1) (hx ν).2 _

theorem eventually_mono_pos (n : ι →₀ ℕ) : ∀ᶠ x in atTop, 0 < S.mono n x :=
  (eventually_mono_bounds n).mono fun _ hx => (Real.exp_pos _).trans_le hx.1

/-! ### Small functions and polynomially bounded functions -/

variable (S)

/-- `f` is *beyond `M`*: `|f(x)| ≤ C exp(-M' x^p)` near `+∞` for some `M' > M`. -/
def Small (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M' > M, ∃ C, ∀ᶠ x in atTop, |f x| ≤ C * Real.exp (-M' * x ^ S.p)

variable {S}

/-- `f` is *polynomially bounded*: `|f(x)| ≤ C x^K` near `+∞`. -/
def PolyBdd (f : ℝ → ℝ) : Prop := ∃ (K : ℕ) (C : ℝ), ∀ᶠ x in atTop, |f x| ≤ C * x ^ K

theorem PolyBdd.const (b : ℝ) : PolyBdd fun _ => b :=
  ⟨0, |b|, Eventually.of_forall fun _ => by simp⟩

theorem PolyBdd.id : PolyBdd fun x => x :=
  ⟨1, 1, by filter_upwards [eventually_ge_atTop 0] with x hx; simp [abs_of_nonneg hx]⟩

theorem PolyBdd.mul {f g : ℝ → ℝ} (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd (f * g) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K + L, C * D, ?_⟩
  filter_upwards [hK, hL, eventually_ge_atTop 0] with x h1 h2 hx
  rw [Pi.mul_apply, abs_mul, pow_add]
  have hC : 0 ≤ C * x ^ K := (abs_nonneg _).trans h1
  calc |f x| * |g x| ≤ (C * x ^ K) * (D * x ^ L) :=
        mul_le_mul h1 h2 (abs_nonneg _) hC
    _ = C * D * (x ^ K * x ^ L) := by ring

theorem PolyBdd.add {f g : ℝ → ℝ} (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd (f + g) := by
  obtain ⟨K, C, hK⟩ := hf
  obtain ⟨L, D, hL⟩ := hg
  refine ⟨K + L, |C| + |D|, ?_⟩
  filter_upwards [hK, hL, eventually_ge_atTop 1] with x h1 h2 hx
  have hxK : x ^ K ≤ x ^ (K + L) := pow_le_pow_right₀ hx (by omega)
  have hxL : x ^ L ≤ x ^ (K + L) := pow_le_pow_right₀ hx (by omega)
  have hx0 : 0 ≤ x ^ K := by positivity
  have hx1 : 0 ≤ x ^ L := by positivity
  rw [Pi.add_apply]
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C * x ^ K + D * x ^ L := add_le_add h1 h2
    _ ≤ |C| * x ^ (K + L) + |D| * x ^ (K + L) := by
        exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self C) hx0).trans
            (mul_le_mul_of_nonneg_left hxK (abs_nonneg _)))
          ((mul_le_mul_of_nonneg_right (le_abs_self D) hx1).trans
            (mul_le_mul_of_nonneg_left hxL (abs_nonneg _)))
    _ = (|C| + |D|) * x ^ (K + L) := by ring

theorem PolyBdd.of_le {f g : ℝ → ℝ} (hg : PolyBdd g) (h : ∀ᶠ x in atTop, |f x| ≤ |g x|) :
    PolyBdd f := by
  obtain ⟨K, C, hK⟩ := hg
  exact ⟨K, C, by filter_upwards [hK, h] with x h1 h2; exact h2.trans h1⟩

theorem PolyBdd.congr {f g : ℝ → ℝ} (hg : PolyBdd g) (h : f =ᶠ[atTop] g) : PolyBdd f :=
  hg.of_le (h.mono fun x hx => by rw [hx])

theorem PolyBdd.neg {f : ℝ → ℝ} (hf : PolyBdd f) : PolyBdd (-f) :=
  hf.of_le (Eventually.of_forall fun x => by simp)

theorem PolyBdd.sub {f g : ℝ → ℝ} (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem PolyBdd.sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ} (hf : ∀ i ∈ s, PolyBdd (f i)) :
    PolyBdd (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PolyBdd.const 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem PolyBdd.pow {f : ℝ → ℝ} (hf : PolyBdd f) (k : ℕ) : PolyBdd (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact PolyBdd.const 1
  | succ k ih => rw [pow_succ]; exact ih.mul hf

/-- A power-tame function (for the scale `x`) is polynomially bounded. -/
theorem PolyBdd.of_isPowTame {f : ℝ → ℝ} (hf : IsPowTame atTop (fun x => x) f) : PolyBdd f := by
  rcases hf with h0 | ⟨K, hK⟩
  · exact (PolyBdd.const 0).congr h0
  · exact ⟨K, 1, hK.mono fun x hx => by rw [one_mul]; exact hx.2⟩

/-- `E^n ≤ exp(-(|n|_λ - ε) x^p)` near `+∞`. -/
theorem eventually_mono_le_exp (n : ι →₀ ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, S.mono n x ≤ Real.exp (-(S.wt n - ε) * x ^ S.p) := by
  filter_upwards [eventually_mono_bounds n,
    eventually_pow_mul_exp_le S.one_le_p 0 (S.K * len n) hε] with x hx h
  refine hx.2.trans ?_
  rw [pow_zero, one_mul] at h
  have := Real.exp_le_exp.mp h
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- `exp(-(|n|_λ + ε) x^p) ≤ E^n` near `+∞`. -/
theorem eventually_exp_le_mono (n : ι →₀ ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, Real.exp (-(S.wt n + ε) * x ^ S.p) ≤ S.mono n x := by
  filter_upwards [eventually_mono_bounds n,
    eventually_pow_mul_exp_le S.one_le_p 0 (S.K * len n) hε] with x hx h
  refine le_trans ?_ hx.1
  rw [pow_zero, one_mul] at h
  have := Real.exp_le_exp.mp h
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- **The basic smallness criterion**: `|f| ≤ |g| exp(-N x^p)` with `g` polynomially bounded and
`N > M` makes `f` beyond `M`. -/
theorem small_of_le {f g : ℝ → ℝ} {M N : ℝ} (hMN : M < N) (hg : PolyBdd g)
    (h : ∀ᶠ x in atTop, |f x| ≤ |g x| * Real.exp (-N * x ^ S.p)) : S.Small M f := by
  obtain ⟨K, C, hK⟩ := hg
  have hε : 0 < (N - M) / 2 := by linarith
  refine ⟨(N + M) / 2, by linarith, |C|, ?_⟩
  filter_upwards [h, hK, eventually_pow_mul_exp_le S.one_le_p K 0 hε,
    eventually_ge_atTop (0 : ℝ)] with x h1 h2 h3 hx
  rw [zero_mul, Real.exp_zero, mul_one] at h3
  calc |f x| ≤ |g x| * Real.exp (-N * x ^ S.p) := h1
    _ ≤ (|C| * Real.exp ((N - M) / 2 * x ^ S.p)) * Real.exp (-N * x ^ S.p) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc |g x| ≤ C * x ^ K := h2
          _ ≤ |C| * x ^ K := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ ≤ |C| * Real.exp ((N - M) / 2 * x ^ S.p) :=
              mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    _ = |C| * Real.exp (-((N + M) / 2) * x ^ S.p) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem Small.mono {M M₀ : ℝ} {f : ℝ → ℝ} (h : S.Small M f) (hM : M₀ ≤ M) : S.Small M₀ f := by
  obtain ⟨M', hM', C, hC⟩ := h
  exact ⟨M', by linarith, C, hC⟩

theorem Small.of_le {M : ℝ} {f g : ℝ → ℝ} (h : S.Small M g)
    (hfg : ∀ᶠ x in atTop, |f x| ≤ |g x|) : S.Small M f := by
  obtain ⟨M', hM', C, hC⟩ := h
  exact ⟨M', hM', C, by filter_upwards [hC, hfg] with x h1 h2; exact h2.trans h1⟩

theorem Small.congr {M : ℝ} {f g : ℝ → ℝ} (h : S.Small M g) (hfg : f =ᶠ[atTop] g) :
    S.Small M f := h.of_le (hfg.mono fun x hx => by rw [hx])

theorem small_zero (M : ℝ) : S.Small M 0 :=
  ⟨M + 1, by linarith, 0, Eventually.of_forall fun x => by simp⟩

theorem Small.neg {M : ℝ} {f : ℝ → ℝ} (h : S.Small M f) : S.Small M (-f) :=
  h.of_le (Eventually.of_forall fun x => by simp)

theorem Small.add {M : ℝ} {f g : ℝ → ℝ} (hf : S.Small M f) (hg : S.Small M g) :
    S.Small M (f + g) := by
  obtain ⟨M₁, h₁, C₁, hC₁⟩ := hf
  obtain ⟨M₂, h₂, C₂, hC₂⟩ := hg
  refine ⟨min M₁ M₂, lt_min h₁ h₂, |C₁| + |C₂|, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_ge_atTop (0 : ℝ)] with x h1 h2 hx
  have hxp : 0 ≤ x ^ S.p := by positivity
  have e1 : Real.exp (-M₁ * x ^ S.p) ≤ Real.exp (-min M₁ M₂ * x ^ S.p) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left M₁ M₂])
  have e2 : Real.exp (-M₂ * x ^ S.p) ≤ Real.exp (-min M₁ M₂ * x ^ S.p) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right M₁ M₂])
  rw [Pi.add_apply]
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C₁ * Real.exp (-M₁ * x ^ S.p) + C₂ * Real.exp (-M₂ * x ^ S.p) := add_le_add h1 h2
    _ ≤ |C₁| * Real.exp (-min M₁ M₂ * x ^ S.p) + |C₂| * Real.exp (-min M₁ M₂ * x ^ S.p) := by
        exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)))
          ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left e2 (abs_nonneg _)))
    _ = (|C₁| + |C₂|) * Real.exp (-min M₁ M₂ * x ^ S.p) := by ring

theorem Small.sub {M : ℝ} {f g : ℝ → ℝ} (hf : S.Small M f) (hg : S.Small M g) :
    S.Small M (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Small.sum {κ : Type*} (s : Finset κ) {M : ℝ} {f : κ → ℝ → ℝ}
    (hf : ∀ i ∈ s, S.Small M (f i)) : S.Small M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact small_zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- A function beyond `M` times a polynomially bounded function is beyond `M`. -/
theorem Small.mul_polyBdd {M : ℝ} {f g : ℝ → ℝ} (hf : S.Small M f) (hg : PolyBdd g) :
    S.Small M (f * g) := by
  obtain ⟨M', hM', C, hC⟩ := hf
  refine small_of_le hM' ((PolyBdd.const C).mul hg) ?_
  filter_upwards [hC] with x hx
  rw [Pi.mul_apply, Pi.mul_apply, abs_mul, abs_mul]
  calc |f x| * |g x| ≤ C * Real.exp (-M' * x ^ S.p) * |g x| :=
        mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ ≤ |C| * |g x| * Real.exp (-M' * x ^ S.p) := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
          (abs_nonneg _)) (Real.exp_pos _).le

theorem Small.polyBdd_mul {M : ℝ} {f g : ℝ → ℝ} (hf : S.Small M f) (hg : PolyBdd g) :
    S.Small M (g * f) := by
  rw [mul_comm]; exact hf.mul_polyBdd hg

theorem Small.const_mul {M : ℝ} {f : ℝ → ℝ} (hf : S.Small M f) (b : ℝ) :
    S.Small M (fun x => b * f x) := hf.polyBdd_mul (PolyBdd.const b)

/-- A polynomially bounded function is beyond every negative `M`. -/
theorem PolyBdd.small {M : ℝ} {f : ℝ → ℝ} (hf : PolyBdd f) (hM : M < 0) : S.Small M f := by
  refine small_of_le (N := M / 2) (by linarith) hf ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have : 1 ≤ Real.exp (-(M / 2) * x ^ S.p) :=
    Real.one_le_exp (mul_nonneg (by linarith) (by positivity))
  nlinarith [abs_nonneg (f x)]

/-- A function beyond some `M ≥ 0` is bounded. -/
theorem Small.polyBdd {M : ℝ} {f : ℝ → ℝ} (hf : S.Small M f) (hM : 0 ≤ M) : PolyBdd f := by
  obtain ⟨M', hM', C, hC⟩ := hf
  refine ⟨0, |C|, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with x h hx
  have : Real.exp (-M' * x ^ S.p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg hx S.p])
  rw [pow_zero, mul_one]
  calc |f x| ≤ C * Real.exp (-M' * x ^ S.p) := h
    _ ≤ |C| * Real.exp (-M' * x ^ S.p) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg C)
    _ = |C| := mul_one _

theorem wt_pos {n : ι →₀ ℕ} (hn : n ≠ 0) : 0 < S.wt n := by
  obtain ⟨ν, hν⟩ : ∃ ν, n ν ≠ 0 := by
    by_contra h; push_neg at h; exact hn (Finsupp.ext h)
  have h1 : (0 : ℝ) < (n ν : ℝ) * S.lam ν :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hν)) (S.lam_pos ν)
  exact h1.trans_le (coord_le_wt n ν)

theorem polyBdd_mono (n : ι →₀ ℕ) : PolyBdd (S.mono n) := by
  by_cases hn : n = 0
  · subst hn; exact (PolyBdd.const 1).congr (Eventually.of_forall fun x => mono_zero x)
  refine ⟨0, 1, ?_⟩
  filter_upwards [eventually_mono_le_exp (S := S) n (wt_pos (S := S) hn), eventually_mono_pos (S := S) n]
    with x h hpos
  rw [abs_of_pos hpos, pow_zero, mul_one]
  simpa using h

/-- **A term beyond `M`**: if `g` is polynomially bounded and `|n|_λ > M`, then `g E^n` is beyond
`M`. -/
theorem small_mul_mono {M : ℝ} {g : ℝ → ℝ} (hg : PolyBdd g) {n : ι →₀ ℕ} (hn : M < S.wt n) :
    S.Small M (fun x => g x * S.mono n x) := by
  have hε : 0 < (S.wt n - M) / 2 := by linarith
  refine small_of_le (N := S.wt n - (S.wt n - M) / 2) (by linarith) hg ?_
  filter_upwards [eventually_mono_le_exp (S := S) n hε, eventually_mono_pos n] with x h hpos
  rw [abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **A term not beyond its own weight**: if `|g| ≥ x^{-K}` near `+∞`, then `g E^n` is not beyond
`|n|_λ`. -/
theorem not_small_mul_mono {g : ℝ → ℝ} {K : ℕ} (hg : ∀ᶠ x in atTop, (x ^ K)⁻¹ ≤ |g x|)
    (n : ι →₀ ℕ) : ¬ S.Small (S.wt n) (fun x => g x * S.mono n x) := by
  rintro ⟨M', hM', C, hC⟩
  set ε := (M' - S.wt n) / 3 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hev : ∀ᶠ x in atTop, Real.exp (ε * x ^ S.p) ≤ C := by
    filter_upwards [hC, hg, eventually_exp_le_mono (S := S) n hε,
      eventually_pow_mul_exp_le S.one_le_p K 0 hε, eventually_ge_atTop (1 : ℝ)]
      with x h1 h2 h3 h4 hx
    rw [zero_mul, Real.exp_zero, mul_one] at h4
    have hxK : 0 < x ^ K := by positivity
    have hlow : Real.exp (-ε * x ^ S.p) ≤ |g x| := by
      refine le_trans ?_ h2
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ hxK h4
    have hm0 : 0 ≤ S.mono n x := (Real.exp_pos _).le.trans h3
    have hprod : Real.exp (-(S.wt n + 2 * ε) * x ^ S.p) ≤ |g x * S.mono n x| := by
      rw [abs_mul, abs_of_nonneg hm0]
      calc Real.exp (-(S.wt n + 2 * ε) * x ^ S.p)
          = Real.exp (-ε * x ^ S.p) * Real.exp (-(S.wt n + ε) * x ^ S.p) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ |g x| * S.mono n x := mul_le_mul hlow h3 (Real.exp_pos _).le (abs_nonneg _)
    have hM'eq : M' = S.wt n + 3 * ε := by rw [hεdef]; ring
    have key := hprod.trans h1
    rw [hM'eq] at key
    have : Real.exp (-(S.wt n + 2 * ε) * x ^ S.p)
        = Real.exp (ε * x ^ S.p) * Real.exp (-(S.wt n + 3 * ε) * x ^ S.p) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this] at key
    exact le_of_mul_le_mul_right key (Real.exp_pos _)
  obtain ⟨x, hx⟩ := (hev.and (eventually_ge_atTop (max 1 (C / ε)))).exists
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx.2
  have hxC : C / ε ≤ x := le_trans (le_max_right _ _) hx.2
  have hxp : x ≤ x ^ S.p := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ S.p := pow_le_pow_right₀ hx1 S.one_le_p
  have h1 := Real.add_one_le_exp (ε * x ^ S.p)
  have h2 : C ≤ ε * x := by rwa [div_le_iff₀ hε, mul_comm] at hxC
  nlinarith [hx.1]

end ExpScales

end Asymptotics
