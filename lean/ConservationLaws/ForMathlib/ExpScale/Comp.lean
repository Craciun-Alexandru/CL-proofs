/-
**Expansions in exponential scales: supports, composition, and one new scale**
(sections/appendix/c-no-laws.tex, Lemma `app-s-lem:calc` (b) for `𝒟_J`, (d), (e)).

* `ExpScales.SuppIn J c`: the coefficients `c_n` vanish unless `n` is supported in `J`
  (the algebra `𝒟_J` of the paper). Closure under the algebra operations.
* `abs_sub_taylor_le`: Taylor's formula with a bound on the remainder, two-sided.
* `ExpScales.HasExp.comp`: **(d), (e)**. If `δ ∼ d` is small, `F` is smooth near `y(x)`, the
  derivatives `F^{(i)}(y(x))` lie in `𝒞` and are bounded by powers of `x` near `y(x)`, then
  `F(y + δ)` has an expansion (`taylorComp`), with leading coefficient `F(y)` and the support of
  `d`. Part (d) of the paper is the case `y = 0` (used for `g = exp`), part (e) the case
  `y = C x + D`, `F = a`.
* `ExpScales.hasExp_shift`: a function approximated by `∑_{n ≤ N} E_ν^n φ_n` with `φ_n ∼ Θ_n`
  supported off `ν` has the expansion `∑_n X_ν^n Θ_n` (`shift`).
-/
import ConservationLaws.ForMathlib.ExpScale.Algebra
import Mathlib.Analysis.Calculus.Taylor

open Filter Finset Real
open scoped Nat ContDiff

namespace Asymptotics

/-- **Taylor's formula with a bound on the remainder**, in both directions: if `F` is smooth on
`(y - 1, y + 1)`, `|h| < 1` and `|F^{(I+1)}| ≤ B` between `y` and `y + h`, then
`|F(y + h) - ∑_{i ≤ I} F^{(i)}(y) h^i / i!| ≤ B |h|^{I+1}`. -/
theorem abs_sub_taylor_le {F : ℝ → ℝ} {y h B : ℝ} {I : ℕ}
    (hF : ContDiffOn ℝ ∞ F (Set.Ioo (y - 1) (y + 1))) (hh : |h| < 1)
    (hB : ∀ s, |s| ≤ |h| → |iteratedDeriv (I + 1) F (y + s)| ≤ B) :
    |F (y + h) - ∑ i ∈ range (I + 1), iteratedDeriv i F y * h ^ i / i !| ≤ B * |h| ^ (I + 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
  rcases eq_or_ne h 0 with rfl | h0
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by simp]
    simp
  have hsub : Set.uIcc y (y + h) ⊆ Set.Ioo (y - 1) (y + 1) := by
    intro z hz
    rw [Set.mem_uIcc] at hz
    have := abs_lt.mp hh
    constructor <;> rcases hz with hz | hz <;> linarith [hz.1, hz.2]
  have hne : y ≠ y + h := by intro e; exact h0 (by linarith)
  obtain ⟨x', hx', heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    ((hF.mono hsub).of_le (by exact_mod_cast le_top))
  have hu : UniqueDiffOn ℝ (Set.uIcc y (y + h)) := uniqueDiffOn_uIcc hne
  have hT : taylorWithinEval F I (Set.uIcc y (y + h)) y (y + h)
      = ∑ i ∈ range (I + 1), iteratedDeriv i F y * h ^ i / i ! := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hca : ContDiffAt ℝ i F y :=
      (hF.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hca Set.left_mem_uIcc,
      ← iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, add_sub_cancel_left]
    ring
  rw [← hT, heq]
  have hx's : |x' - y| ≤ |h| := by
    have hmin : y - |h| ≤ min y (y + h) :=
      le_min (by linarith [abs_nonneg h]) (by linarith [neg_abs_le h])
    have hmax : max y (y + h) ≤ y + |h| :=
      max_le (by linarith [abs_nonneg h]) (by linarith [le_abs_self h])
    have h1 := hx'.1
    have h2 := hx'.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd := hB (x' - y) hx's
  rw [add_sub_cancel] at hbd
  rw [abs_div, abs_mul, abs_pow, add_sub_cancel_left, Nat.abs_cast]
  have hf : (1 : ℝ) ≤ ((I + 1) ! : ℝ) := by exact_mod_cast Nat.factorial_pos (I + 1)
  rw [div_le_iff₀ (by linarith)]
  calc |iteratedDeriv (I + 1) F x'| * |h| ^ (I + 1) ≤ B * |h| ^ (I + 1) :=
        mul_le_mul_of_nonneg_right hbd (by positivity)
    _ ≤ B * |h| ^ (I + 1) * ((I + 1) ! : ℝ) :=
        le_mul_of_one_le_right (by positivity) hf

namespace ExpScales

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ExpScales ι}
variable {𝒞 : Subalgebra ℝ (ℝ → ℝ)}

/-! ### Supports: the algebras `𝒟_J` -/

/-- **`c ∈ 𝒟_J`**: `c_n = 0` whenever `n_ν ≠ 0` for some `ν ∉ J`. -/
def SuppIn (J : Set ι) (c : MvPowerSeries ι (ℝ → ℝ)) : Prop :=
  ∀ n : ι →₀ ℕ, (∃ ν ∉ J, n ν ≠ 0) → MvPowerSeries.coeff n c = 0

theorem SuppIn.mono {J J' : Set ι} {c : MvPowerSeries ι (ℝ → ℝ)} (h : SuppIn J c)
    (hJ : J ⊆ J') : SuppIn J' c := fun n ⟨ν, hν, hn⟩ => h n ⟨ν, fun h' => hν (hJ h'), hn⟩

theorem SuppIn.add {J : Set ι} {c d : MvPowerSeries ι (ℝ → ℝ)} (hc : SuppIn J c)
    (hd : SuppIn J d) : SuppIn J (c + d) := fun n hn => by
  rw [map_add, hc n hn, hd n hn, add_zero]

theorem SuppIn.sub {J : Set ι} {c d : MvPowerSeries ι (ℝ → ℝ)} (hc : SuppIn J c)
    (hd : SuppIn J d) : SuppIn J (c - d) := fun n hn => by
  rw [map_sub, hc n hn, hd n hn, sub_zero]

theorem suppIn_zero (J : Set ι) : SuppIn J (0 : MvPowerSeries ι (ℝ → ℝ)) := fun n _ => by
  simp

theorem suppIn_C (J : Set ι) (g : ℝ → ℝ) : SuppIn J (MvPowerSeries.C g) := fun n ⟨ν, _, hn⟩ => by
  rw [MvPowerSeries.coeff_C, if_neg]
  rintro rfl; exact hn rfl

theorem suppIn_X {J : Set ι} {ν : ι} (hν : ν ∈ J) : SuppIn J (MvPowerSeries.X ν) :=
  fun n ⟨μ, hμ, hn⟩ => by
  rw [MvPowerSeries.coeff_X, if_neg]
  rintro rfl
  have : μ = ν := by
    by_contra hne; exact hn (by simp [Finsupp.single_apply, Ne.symm hne])
  exact hμ (this ▸ hν)

theorem SuppIn.mul {J : Set ι} {c d : MvPowerSeries ι (ℝ → ℝ)} (hc : SuppIn J c)
    (hd : SuppIn J d) : SuppIn J (c * d) := fun n ⟨ν, hν, hn⟩ => by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  have : p.1 ν ≠ 0 ∨ p.2 ν ≠ 0 := by
    by_contra h; push_neg at h
    exact hn (by rw [← hsum, Finsupp.coe_add, Pi.add_apply, h.1, h.2])
  rcases this with h | h
  · rw [hc p.1 ⟨ν, hν, h⟩, zero_mul]
  · rw [hd p.2 ⟨ν, hν, h⟩, mul_zero]

theorem SuppIn.pow {J : Set ι} {c : MvPowerSeries ι (ℝ → ℝ)} (hc : SuppIn J c) (k : ℕ) :
    SuppIn J (c ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← map_one MvPowerSeries.C]; exact suppIn_C J 1
  | succ k ih => rw [pow_succ]; exact ih.mul hc

theorem SuppIn.sum {κ : Type*} (s : Finset κ) {J : Set ι} {c : κ → MvPowerSeries ι (ℝ → ℝ)}
    (h : ∀ i ∈ s, SuppIn J (c i)) : SuppIn J (∑ i ∈ s, c i) := fun n hn => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

/-! ### Composition with a smooth function: (d), (e) -/

/-- The length `∑ n_ν` of a multi-index, as a natural number. -/
def deg (n : ι →₀ ℕ) : ℕ := ∑ ν, n ν

theorem deg_add (n m : ι →₀ ℕ) : deg (n + m) = deg n + deg m := by
  simp [deg, Finset.sum_add_distrib]

theorem deg_eq_zero {n : ι →₀ ℕ} (h : deg n = 0) : n = 0 := by
  ext ν
  have := (Finset.sum_eq_zero_iff.mp h) ν (Finset.mem_univ ν)
  simpa using this

/-- A series without constant term has `(d^i)_n = 0` for `|n| < i`. -/
theorem coeff_pow_eq_zero {d : MvPowerSeries ι (ℝ → ℝ)}
    (hd : MvPowerSeries.constantCoeff d = 0) :
    ∀ (i : ℕ) (n : ι →₀ ℕ), deg n < i → MvPowerSeries.coeff n (d ^ i) = 0 := by
  intro i
  induction i with
  | zero => intro n hn; omega
  | succ i ih =>
    intro n hn
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    by_cases h2 : p.2 = 0
    · rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hd, mul_zero]
    · have h2' : 1 ≤ deg p.2 := Nat.one_le_iff_ne_zero.mpr fun h => h2 (deg_eq_zero h)
      have : deg p.1 < i := by
        have := deg_add p.1 p.2; rw [hsum] at this; omega
      rw [ih p.1 this, zero_mul]

/-- **The composed series** `∑_i g_i d^i`, coefficientwise (a finite sum for each index when
`d` has no constant term). -/
noncomputable def taylorComp (g : ℕ → ℝ → ℝ) (d : MvPowerSeries ι (ℝ → ℝ)) :
    MvPowerSeries ι (ℝ → ℝ) :=
  fun n => ∑ i ∈ range (deg n + 1), MvPowerSeries.coeff n (MvPowerSeries.C (g i) * d ^ i)

theorem coeff_taylorComp (g : ℕ → ℝ → ℝ) (d : MvPowerSeries ι (ℝ → ℝ)) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n (taylorComp g d)
      = ∑ i ∈ range (deg n + 1), MvPowerSeries.coeff n (MvPowerSeries.C (g i) * d ^ i) := rfl

theorem coeff_taylorComp_eq {g : ℕ → ℝ → ℝ} {d : MvPowerSeries ι (ℝ → ℝ)}
    (hd : MvPowerSeries.constantCoeff d = 0) {n : ι →₀ ℕ} {I : ℕ} (hI : deg n ≤ I) :
    MvPowerSeries.coeff n (taylorComp g d)
      = MvPowerSeries.coeff n (∑ i ∈ range (I + 1), MvPowerSeries.C (g i) * d ^ i) := by
  rw [map_sum]
  show ∑ i ∈ range (deg n + 1), _ = _
  rw [← Finset.sum_range_add_sum_Ico _ (show deg n + 1 ≤ I + 1 by omega),
    Finset.sum_eq_zero (s := Ico _ _) fun i hi => ?_, add_zero]
  rw [MvPowerSeries.coeff_C_mul, coeff_pow_eq_zero hd i n (by simp at hi; omega), mul_zero]

theorem constantCoeff_taylorComp (g : ℕ → ℝ → ℝ) (d : MvPowerSeries ι (ℝ → ℝ)) :
    MvPowerSeries.coeff 0 (taylorComp g d) = g 0 := by
  show ∑ i ∈ range (deg (0 : ι →₀ ℕ) + 1), _ = _
  simp [deg]

theorem SuppIn.taylorComp {J : Set ι} (g : ℕ → ℝ → ℝ) {d : MvPowerSeries ι (ℝ → ℝ)}
    (hd : SuppIn J d) : SuppIn J (taylorComp g d) := fun n hn => by
  rw [coeff_taylorComp]
  exact Finset.sum_eq_zero fun i _ => ((suppIn_C J (g i)).mul (hd.pow i)) n hn

theorem coeff_mul_mem {c d : MvPowerSeries ι (ℝ → ℝ)} (hc : ∀ n, MvPowerSeries.coeff n c ∈ 𝒞)
    (hd : ∀ n, MvPowerSeries.coeff n d ∈ 𝒞) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n (c * d) ∈ 𝒞 := by
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun p _ => mul_mem (hc _) (hd _)

theorem coeff_pow_mem {d : MvPowerSeries ι (ℝ → ℝ)} (hd : ∀ n, MvPowerSeries.coeff n d ∈ 𝒞)
    (i : ℕ) (n : ι →₀ ℕ) : MvPowerSeries.coeff n (d ^ i) ∈ 𝒞 := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, MvPowerSeries.coeff_one]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  | succ i ih => rw [pow_succ]; exact coeff_mul_mem ih hd n

theorem coeff_taylorComp_mem {g : ℕ → ℝ → ℝ} (hg : ∀ i, g i ∈ 𝒞)
    {d : MvPowerSeries ι (ℝ → ℝ)} (hd : ∀ n, MvPowerSeries.coeff n d ∈ 𝒞) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n (taylorComp g d) ∈ 𝒞 := by
  rw [coeff_taylorComp]
  refine sum_mem fun i _ => ?_
  rw [MvPowerSeries.coeff_C_mul]
  exact mul_mem (hg i) (coeff_pow_mem hd i n)

theorem const_mul_mem {f : ℝ → ℝ} (hf : f ∈ 𝒞) (b : ℝ) : (fun x => b * f x) ∈ 𝒞 := by
  have := 𝒞.smul_mem hf b
  simpa [Pi.smul_def] using this

/-- A small series has no constant term in its partial sums of order `0`: a function with a small
expansion is `O(exp(-η x^p))` for some `η > 0`. -/
theorem HasExp.small_zero {δ : ℝ → ℝ} {d : MvPowerSeries ι (ℝ → ℝ)} (hδ : S.HasExp 𝒞 δ d)
    (hd0 : MvPowerSeries.constantCoeff d = 0) : S.Small 0 δ := by
  refine (hδ.2 0).congr (Eventually.of_forall fun x => ?_)
  have : S.psum d 0 x = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn0 : n = 0 := by
      by_contra h; exact absurd (mem_low.mp hn) (not_le.mpr (wt_pos (S := S) h))
    rw [hn0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hd0, Pi.zero_apply, zero_mul]
  simp [this]

/-- A function beyond `0` is eventually smaller than `1` in absolute value. -/
theorem Small.eventually_abs_lt_one {f : ℝ → ℝ} (hf : S.Small 0 f) :
    ∀ᶠ x in atTop, |f x| < 1 := by
  obtain ⟨η, hη, C, hC⟩ := hf
  filter_upwards [hC, eventually_ge_atTop (max 1 ((|C| + 1) / η))] with x h hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (|C| + 1) / η ≤ x := le_trans (le_max_right _ _) hx
  have hxp : x ≤ x ^ S.p := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ S.p := pow_le_pow_right₀ hx1 S.one_le_p
  have h1 : |C| + 1 ≤ η * x ^ S.p := by
    rw [div_le_iff₀ hη] at hx2; nlinarith
  have h2 := Real.add_one_le_exp (η * x ^ S.p)
  have h3 : C * Real.exp (-η * x ^ S.p) < 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [le_abs_self C]
  linarith

/-- **Lemma `app-s-lem:calc` (d), (e): composition with a smooth function.** Let `δ ∼ d` with
`d` without constant term, let `F` be smooth on `(y(x) - 1, y(x) + 1)` for large `x`, with
`x ↦ F^{(i)}(y(x))` in `𝒞` and `|F^{(i)}(y(x) + s)| ≤ C x^K` for `|s| < 1`. Then
`F(y + δ) ∼ ∑_i F^{(i)}(y) d^i / i!`. Its leading coefficient is `F(y)`
(`constantCoeff_taylorComp`), and it lies in `𝒟_J` if `d` does (`SuppIn.taylorComp`). -/
theorem HasExp.comp (h𝒞 : IsModerate 𝒞) {F y δ : ℝ → ℝ} {d : MvPowerSeries ι (ℝ → ℝ)}
    (hδ : S.HasExp 𝒞 δ d) (hd0 : MvPowerSeries.constantCoeff d = 0)
    (hF : ∀ᶠ x in atTop, ContDiffOn ℝ ∞ F (Set.Ioo (y x - 1) (y x + 1)))
    (hcoef : ∀ i, (fun x => iteratedDeriv i F (y x)) ∈ 𝒞)
    (hbound : ∀ i, ∃ (K : ℕ) (C : ℝ), ∀ᶠ x in atTop, ∀ s, |s| < 1 →
      |iteratedDeriv i F (y x + s)| ≤ C * x ^ K) :
    S.HasExp 𝒞 (fun x => F (y x + δ x))
      (taylorComp (fun i x => (i ! : ℝ)⁻¹ * iteratedDeriv i F (y x)) d) := by
  set g : ℕ → ℝ → ℝ := fun i x => (i ! : ℝ)⁻¹ * iteratedDeriv i F (y x) with hgdef
  have hg : ∀ i, g i ∈ 𝒞 := fun i => const_mul_mem (hcoef i) _
  refine ⟨coeff_taylorComp_mem hg hδ.1, fun M => ?_⟩
  obtain ⟨η, hη, C0, hC0⟩ := hδ.small_zero hd0
  have hδ1 := (hδ.small_zero hd0).eventually_abs_lt_one
  set I := max ((S.low M).sup deg) ⌈M / η⌉₊ with hIdef
  have hIM : M < (I + 1 : ℕ) * η := by
    have h1 : M / η ≤ ⌈M / η⌉₊ := Nat.le_ceil _
    have h2 : (⌈M / η⌉₊ : ℝ) ≤ I := by exact_mod_cast le_max_right _ _
    rw [div_le_iff₀ hη] at h1
    push_cast; nlinarith
  -- the Taylor polynomial and its expansion
  set Q : MvPowerSeries ι (ℝ → ℝ) := ∑ i ∈ range (I + 1), MvPowerSeries.C (g i) * d ^ i
  have hQ : S.HasExp 𝒞 (∑ i ∈ range (I + 1), g i * δ ^ i) Q :=
    HasExp.sum _ fun i _ => (hasExp_C h𝒞 (hg i)).mul h𝒞 (hδ.pow h𝒞 i)
  have hpsum : ∀ x, S.psum Q M x = S.psum (taylorComp g d) M x := by
    intro x
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coeff_taylorComp_eq hd0 (le_trans (Finset.le_sup hn) (le_max_left _ _))]
  -- the remainder
  obtain ⟨K, C1, hK⟩ := hbound (I + 1)
  have hrem : S.Small M fun x => F (y x + δ x) - ∑ i ∈ range (I + 1), g i x * δ x ^ i := by
    refine small_of_le hIM (g := fun x => C1 * C0 ^ (I + 1) * x ^ K)
      ((PolyBdd.const (C1 * C0 ^ (I + 1))).mul (PolyBdd.id.pow K) |>.congr
        (Eventually.of_forall fun x => by simp)) ?_
    filter_upwards [hF, hK, hC0, hδ1] with x hFx hKx hC0x hδx
    have hT := abs_sub_taylor_le (I := I) (B := C1 * x ^ K) hFx hδx
      fun s hs => hKx s (lt_of_le_of_lt hs hδx)
    have hsum : ∑ i ∈ range (I + 1), iteratedDeriv i F (y x) * δ x ^ i / i !
        = ∑ i ∈ range (I + 1), g i x * δ x ^ i :=
      Finset.sum_congr rfl fun i _ => by simp only [g]; ring
    rw [hsum] at hT
    refine hT.trans ?_
    have hδp : |δ x| ^ (I + 1) ≤ C0 ^ (I + 1) * Real.exp (-((I + 1 : ℕ) * η) * x ^ S.p) := by
      have : Real.exp (-((I + 1 : ℕ) * η) * x ^ S.p) = Real.exp (-η * x ^ S.p) ^ (I + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hC0x _
    have hB0 : 0 ≤ C1 * x ^ K := (abs_nonneg _).trans (hKx 0 (by simp))
    calc C1 * x ^ K * |δ x| ^ (I + 1)
        ≤ C1 * x ^ K * (C0 ^ (I + 1) * Real.exp (-((I + 1 : ℕ) * η) * x ^ S.p)) :=
          mul_le_mul_of_nonneg_left hδp hB0
      _ = (C1 * C0 ^ (I + 1) * x ^ K) * Real.exp (-((I + 1 : ℕ) * η) * x ^ S.p) := by ring
      _ ≤ |C1 * C0 ^ (I + 1) * x ^ K| * Real.exp (-((I + 1 : ℕ) * η) * x ^ S.p) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  refine (hrem.add (hQ.2 M)).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, hpsum]
  ring

end ExpScales

end Asymptotics
