/-
**A dominant-power argument for linear independence of the powers of a fast-growing function.**

Let `Λ → ∞` along a filter `l` be a *scale*, and call a function `g` *power-tame* (for `Λ`) if it
vanishes eventually or is eventually between `Λ^{-K}` and `Λ^K` in absolute value for some `K`.
If `Y > 0` grows faster than every power of `Λ` (`Λ^K = o(Y)` for all `K`), then in a sum
`∑_{i < N} Y^i g_i` with power-tame coefficients the term with the largest index `i` whose
coefficient is not eventually zero dominates. Hence:
* the sum vanishes eventually only if every coefficient vanishes eventually
  (the powers `1, Y, Y^2, …` are linearly independent over power-tame functions), and
* the sum is again power-tame, for the scale `Y Λ`.

This replaces, in the project, the use of the theorem of Ax in the proof of Theorem
`app-thm:exp` (a) (sections/appendix/g-other.tex): iterating with `Y = exp(V)` gives towers of
exponentials whose powers are independent over the functions of the lower levels.

Main declarations: `Asymptotics.IsPowTame`, `Asymptotics.isPowTame_const`,
`Asymptotics.IsPowTame.const_mul`, `Asymptotics.IsPowTame.sum_pow_mul`.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Finset

namespace Asymptotics

variable {α : Type*} {l : Filter α}

/-- A function `g` is *power-tame along `l` for the scale `Λ`* if `g` vanishes eventually, or
`Λ^{-K} ≤ |g| ≤ Λ^K` eventually for some natural number `K`. -/
def IsPowTame (l : Filter α) (Λ g : α → ℝ) : Prop :=
  g =ᶠ[l] 0 ∨ ∃ K : ℕ, ∀ᶠ x in l, (Λ x ^ K)⁻¹ ≤ |g x| ∧ |g x| ≤ Λ x ^ K

/-- Constants are power-tame for a scale tending to infinity. -/
theorem isPowTame_const {Λ : α → ℝ} (hΛ : Tendsto Λ l atTop) (b : ℝ) :
    IsPowTame l Λ fun _ => b := by
  by_cases hb : b = 0
  · exact Or.inl (Eventually.of_forall fun _ => by simp [hb])
  refine Or.inr ⟨1, ?_⟩
  have hb0 : 0 < |b| := abs_pos.mpr hb
  filter_upwards [hΛ.eventually_ge_atTop (max |b| |b|⁻¹)] with x hx
  have h1 : |b| ≤ Λ x := le_trans (le_max_left _ _) hx
  have h2 : |b|⁻¹ ≤ Λ x := le_trans (le_max_right _ _) hx
  rw [pow_one]
  exact ⟨(inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hb0) h2) hb0).mpr h2, h1⟩

/-- A nonzero constant multiple of a power-tame function is power-tame. -/
theorem IsPowTame.const_mul {Λ g : α → ℝ} (hΛ : Tendsto Λ l atTop) {c : ℝ} (hc : c ≠ 0)
    (hg : IsPowTame l Λ g) : IsPowTame l Λ fun x => c * g x := by
  rcases hg with hg | ⟨K, hK⟩
  · exact Or.inl (hg.mono fun x hx => by simp [show g x = 0 from hx])
  refine Or.inr ⟨K + 1, ?_⟩
  have hc0 : 0 < |c| := abs_pos.mpr hc
  filter_upwards [hK, hΛ.eventually_ge_atTop (max 1 (max |c| |c|⁻¹))] with x hx hΛx
  have hL1 : 1 ≤ Λ x := le_trans (le_max_left _ _) hΛx
  have hL0 : 0 < Λ x := lt_of_lt_of_le one_pos hL1
  have h1 : |c| ≤ Λ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΛx
  have h2 : |c|⁻¹ ≤ Λ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΛx
  have h3 : (Λ x)⁻¹ ≤ |c| := (inv_le_comm₀ hL0 hc0).mpr h2
  have hPK : 0 < Λ x ^ K := pow_pos hL0 K
  rw [abs_mul, pow_succ, mul_inv]
  constructor
  · calc (Λ x ^ K)⁻¹ * (Λ x)⁻¹ = (Λ x)⁻¹ * (Λ x ^ K)⁻¹ := mul_comm _ _
      _ ≤ |c| * |g x| := mul_le_mul h3 hx.1 (by positivity) hc0.le
  · calc |c| * |g x| ≤ Λ x * Λ x ^ K := mul_le_mul h1 hx.2 (abs_nonneg _) hL0.le
      _ = Λ x ^ K * Λ x := mul_comm _ _

/-- The pointwise estimate behind `IsPowTame.sum_pow_mul`: if `Y ≥ (2N + 2) L^{2K}`, `L ≥ 1`,
the coefficient `G m` is at least `L^{-K}`, all coefficients are at most `L^K`, and the
coefficients beyond `m` vanish, then the term `Y^m G m` dominates the sum. -/
theorem sum_pow_mul_bounds {N m K : ℕ} (hm : m < N) {Y L : ℝ} {G : ℕ → ℝ} (hL : 1 ≤ L)
    (hY : (2 * N + 2) * L ^ (2 * K) ≤ Y) (hlow : (L ^ K)⁻¹ ≤ |G m|)
    (hup : ∀ i < N, |G i| ≤ L ^ K) (hzero : ∀ i < N, m < i → G i = 0) :
    (L ^ K)⁻¹ / 2 * Y ^ m ≤ |∑ i ∈ range N, Y ^ i * G i| ∧
      |∑ i ∈ range N, Y ^ i * G i| ≤ N * Y ^ m * L ^ K := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hP : 0 < L ^ K := pow_pos hL0 K
  have hP1 : 1 ≤ L ^ (2 * K) := one_le_pow₀ hL
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (2 * N + 2) * L ^ (2 * K) := by
      have : (1 : ℝ) ≤ 2 * N + 2 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
      nlinarith
    linarith
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos hY1
  have hYm : 0 < Y ^ m := pow_pos hY0 m
  -- every term is at most `Y^m L^K`
  have hterm : ∀ i ∈ range N, |Y ^ i * G i| ≤ Y ^ m * L ^ K := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases him : m < i
    · rw [hzero i hi' him, mul_zero, abs_zero]; positivity
    · rw [abs_mul, abs_of_pos (pow_pos hY0 i)]
      exact mul_le_mul (pow_le_pow_right₀ hY1 (by omega)) (hup i hi') (abs_nonneg _) hYm.le
  refine ⟨?_, ?_⟩
  · -- split off the term `m`
    have hsplit := Finset.add_sum_erase (range N) (fun i => Y ^ i * G i) (mem_range.mpr hm)
    set R := ∑ i ∈ (range N).erase m, Y ^ i * G i with hR
    -- the rest times `Y` is at most `N Y^m L^K`
    have hRY : |R| * Y ≤ N * (Y ^ m * L ^ K) := by
      have h1 : |R| ≤ ∑ i ∈ (range N).erase m, |Y ^ i * G i| := abs_sum_le_sum_abs _ _
      have h2 : ∀ i ∈ (range N).erase m, |Y ^ i * G i| * Y ≤ Y ^ m * L ^ K := by
        intro i hi
        have hi' := mem_range.mp (mem_of_mem_erase hi)
        have hne := ne_of_mem_erase hi
        by_cases him : m < i
        · rw [hzero i hi' him, mul_zero, abs_zero, zero_mul]; positivity
        · rw [abs_mul, abs_of_pos (pow_pos hY0 i)]
          calc Y ^ i * |G i| * Y = Y ^ (i + 1) * |G i| := by ring
            _ ≤ Y ^ m * L ^ K :=
              mul_le_mul (pow_le_pow_right₀ hY1 (by omega)) (hup i hi') (abs_nonneg _) hYm.le
      calc |R| * Y ≤ (∑ i ∈ (range N).erase m, |Y ^ i * G i|) * Y :=
            mul_le_mul_of_nonneg_right h1 hY0.le
        _ = ∑ i ∈ (range N).erase m, |Y ^ i * G i| * Y := Finset.sum_mul _ _ _
        _ ≤ ∑ _i ∈ (range N).erase m, Y ^ m * L ^ K := Finset.sum_le_sum h2
        _ = ((range N).erase m).card * (Y ^ m * L ^ K) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ N * (Y ^ m * L ^ K) := by
            gcongr
            have := card_erase_le (s := range N) (a := m)
            rw [card_range] at this
            exact_mod_cast this
    -- hence `|R| ≤ Y^m L^{-K} / 2`
    have hRle : |R| ≤ (L ^ K)⁻¹ * Y ^ m / 2 := by
      have hPK2 : L ^ (2 * K) = L ^ K * L ^ K := by rw [two_mul, pow_add]
      have hkey : |R| * ((2 * N + 2) * (L ^ K * L ^ K)) ≤ N * (Y ^ m * L ^ K) := by
        rw [← hPK2]
        exact le_trans (mul_le_mul_of_nonneg_left hY (abs_nonneg _)) hRY
      rw [le_div_iff₀ two_pos, ← mul_le_mul_iff_of_pos_right hP]
      have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : (L ^ K)⁻¹ * Y ^ m * L ^ K = Y ^ m := by field_simp
      rw [this]
      have h3 : |R| * ((2 * N + 2) * L ^ K) ≤ N * Y ^ m := by
        refine le_of_mul_le_mul_right ?_ hP
        calc |R| * ((2 * N + 2) * L ^ K) * L ^ K = |R| * ((2 * N + 2) * (L ^ K * L ^ K)) := by
              ring
          _ ≤ N * (Y ^ m * L ^ K) := hkey
          _ = N * Y ^ m * L ^ K := by ring
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      refine le_of_mul_le_mul_right ?_ hN1
      calc |R| * 2 * L ^ K * (N + 1) = |R| * ((2 * N + 2) * L ^ K) := by ring
        _ ≤ N * Y ^ m := h3
        _ ≤ Y ^ m * (N + 1) := by nlinarith
    have hmain : (L ^ K)⁻¹ * Y ^ m ≤ |Y ^ m * G m| := by
      rw [abs_mul, abs_of_pos hYm, mul_comm]
      exact mul_le_mul_of_nonneg_left hlow hYm.le
    rw [← hsplit]
    have := abs_sub_abs_le_abs_sub (Y ^ m * G m) (-R)
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  · calc |∑ i ∈ range N, Y ^ i * G i| ≤ ∑ i ∈ range N, |Y ^ i * G i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range N, Y ^ m * L ^ K := Finset.sum_le_sum hterm
      _ = N * Y ^ m * L ^ K := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- **The dominant power.** Let `Λ → ∞` along `l` and let `Y > 0` eventually with
`Λ^K = o(Y)` for every `K`. If `g_0, …, g_{N-1}` are power-tame for `Λ`, then
* `∑_{i<N} Y^i g_i` vanishes eventually only if every `g_i` vanishes eventually, and
* `∑_{i<N} Y^i g_i` is power-tame for the scale `Y Λ`. -/
theorem IsPowTame.sum_pow_mul [l.NeBot] {Y Λ : α → ℝ} (hΛ : Tendsto Λ l atTop)
    (hY : ∀ᶠ x in l, 0 < Y x) (hdom : ∀ K : ℕ, (fun x => Λ x ^ K) =o[l] Y)
    {N : ℕ} {g : ℕ → α → ℝ} (hg : ∀ i < N, IsPowTame l Λ (g i)) :
    ((fun x => ∑ i ∈ range N, Y x ^ i * g i x) =ᶠ[l] 0 → ∀ i < N, g i =ᶠ[l] 0) ∧
      IsPowTame l (fun x => Y x * Λ x) (fun x => ∑ i ∈ range N, Y x ^ i * g i x) := by
  classical
  by_cases hJ : ∀ i < N, g i =ᶠ[l] 0
  · have hall : ∀ᶠ x in l, ∀ i ∈ range N, g i x = 0 :=
      (eventually_all_finset _).2 fun i hi => hJ i (mem_range.mp hi)
    refine ⟨fun _ => hJ, Or.inl ?_⟩
    filter_upwards [hall] with x hx
    exact Finset.sum_eq_zero fun i hi => by rw [hx i hi, mul_zero]
  push Not at hJ
  set J := (range N).filter fun i => ¬ g i =ᶠ[l] 0 with hJdef
  have hJne : J.Nonempty := by
    obtain ⟨i, hi, hne⟩ := hJ
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hne⟩⟩
  set m := J.max' hJne with hmdef
  have hmJ : m ∈ J := J.max'_mem hJne
  have hmN : m < N := mem_range.mp (mem_filter.mp hmJ).1
  have hKex : ∀ i ∈ J, ∃ K : ℕ, ∀ᶠ x in l, (Λ x ^ K)⁻¹ ≤ |g i x| ∧ |g i x| ≤ Λ x ^ K := by
    intro i hi
    obtain ⟨hiN, hne⟩ := mem_filter.mp hi
    exact (hg i (mem_range.mp hiN)).resolve_left hne
  choose! Kf hKf using hKex
  set K := J.sup Kf with hKdef
  -- the eventual facts
  have E1 : ∀ᶠ x in l, ∀ i ∈ J, (Λ x ^ Kf i)⁻¹ ≤ |g i x| ∧ |g i x| ≤ Λ x ^ Kf i :=
    (eventually_all_finset _).2 hKf
  have E2 : ∀ᶠ x in l, ∀ i ∈ (range N).filter (fun i => g i =ᶠ[l] 0), g i x = 0 :=
    (eventually_all_finset _).2 fun i hi => (mem_filter.mp hi).2
  have E3 : ∀ᶠ x in l, (max 2 N : ℝ) ≤ Λ x := hΛ.eventually_ge_atTop _
  have hc : (0 : ℝ) < 1 / (2 * N + 2) := by positivity
  have E5 := (hdom (2 * K)).def hc
  have hmainev : ∀ᶠ x in l, 1 ≤ Λ x ∧ 2 ≤ Λ x ∧ (N : ℝ) ≤ Λ x ∧ 1 ≤ Y x ∧
      (Λ x ^ K)⁻¹ / 2 * Y x ^ m ≤ |∑ i ∈ range N, Y x ^ i * g i x| ∧
      |∑ i ∈ range N, Y x ^ i * g i x| ≤ N * Y x ^ m * Λ x ^ K := by
    filter_upwards [E1, E2, E3, E5, hY] with x h1 h2 h3 h5 hYx
    have hL2 : 2 ≤ Λ x := le_trans (le_max_left _ _) h3
    have hLN : (N : ℝ) ≤ Λ x := le_trans (le_max_right _ _) h3
    have hL1 : 1 ≤ Λ x := by linarith
    have hL0 : 0 < Λ x := by linarith
    have hYb : (2 * N + 2) * Λ x ^ (2 * K) ≤ Y x := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hL0 _), abs_of_pos hYx] at h5
      have hN : (0 : ℝ) < 2 * N + 2 := by positivity
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hN] at h5
      linarith
    have hY1 : 1 ≤ Y x := by
      have : (1 : ℝ) ≤ (2 * N + 2) * Λ x ^ (2 * K) := by
        have h1' : (1 : ℝ) ≤ Λ x ^ (2 * K) := one_le_pow₀ hL1
        have : (1 : ℝ) ≤ 2 * N + 2 := by have := Nat.cast_nonneg (α := ℝ) N; linarith
        nlinarith
      linarith
    have hup : ∀ i < N, |g i x| ≤ Λ x ^ K := by
      intro i hi
      by_cases hiJ : i ∈ J
      · exact le_trans (h1 i hiJ).2 (pow_le_pow_right₀ hL1 (Finset.le_sup hiJ))
      · have : g i x = 0 := h2 i (mem_filter.mpr ⟨mem_range.mpr hi, by
          by_contra hne; exact hiJ (mem_filter.mpr ⟨mem_range.mpr hi, hne⟩)⟩)
        rw [this, abs_zero]; positivity
    have hlow : (Λ x ^ K)⁻¹ ≤ |g m x| := by
      refine le_trans ?_ (h1 m hmJ).1
      exact inv_anti₀ (pow_pos hL0 _) (pow_le_pow_right₀ hL1 (Finset.le_sup hmJ))
    have hzero : ∀ i < N, m < i → g i x = 0 := by
      intro i hi hmi
      have hiJ : i ∉ J := fun hiJ => absurd (J.le_max' i hiJ) (by omega)
      exact h2 i (mem_filter.mpr ⟨mem_range.mpr hi, by
        by_contra hne; exact hiJ (mem_filter.mpr ⟨mem_range.mpr hi, hne⟩)⟩)
    exact ⟨hL1, hL2, hLN, hY1,
      sum_pow_mul_bounds (G := fun i => g i x) hmN hL1 hYb hlow hup hzero⟩
  refine ⟨fun hf => ?_, Or.inr ⟨N + K + 1, ?_⟩⟩
  · exfalso
    obtain ⟨x, hx0, -, hL2, -, hY1, hlow, -⟩ := (hf.and hmainev).exists
    have hL0 : 0 < Λ x := by linarith
    have hpos : 0 < (Λ x ^ K)⁻¹ / 2 * Y x ^ m := by
      have : 0 < Y x := by linarith
      positivity
    have : (∑ i ∈ range N, Y x ^ i * g i x) = 0 := hx0
    rw [this, abs_zero] at hlow
    linarith
  · filter_upwards [hmainev] with x hx
    obtain ⟨hL1, hL2, hLN, hY1, hlow, hup⟩ := hx
    have hL0 : 0 < Λ x := by linarith
    have hY0 : 0 < Y x := by linarith
    have hZ : Λ x ≤ Y x * Λ x := le_mul_of_one_le_left hL0.le hY1
    have hZ1 : 1 ≤ Y x * Λ x := le_trans hL1 hZ
    constructor
    · refine le_trans ?_ hlow
      have h1 : 2 * Λ x ^ K ≤ (Y x * Λ x) ^ (N + K + 1) := by
        calc 2 * Λ x ^ K ≤ Λ x ^ K * Λ x := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL2 (by positivity)
          _ = Λ x ^ (K + 1) := (pow_succ _ _).symm
          _ ≤ Λ x ^ (N + K + 1) := pow_le_pow_right₀ hL1 (by omega)
          _ ≤ (Y x * Λ x) ^ (N + K + 1) := pow_le_pow_left₀ hL0.le hZ _
      have hYm : 1 ≤ Y x ^ m := one_le_pow₀ hY1
      calc ((Y x * Λ x) ^ (N + K + 1))⁻¹ ≤ (2 * Λ x ^ K)⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = (Λ x ^ K)⁻¹ / 2 * 1 := by rw [mul_inv, mul_one, div_eq_mul_inv, mul_comm]
        _ ≤ (Λ x ^ K)⁻¹ / 2 * Y x ^ m := mul_le_mul_of_nonneg_left hYm (by positivity)
    · refine le_trans hup ?_
      calc (N : ℝ) * Y x ^ m * Λ x ^ K ≤ Λ x * Y x ^ N * Λ x ^ K := by
            gcongr
        _ = Y x ^ N * Λ x ^ (K + 1) := by ring
        _ ≤ Y x ^ (N + K + 1) * Λ x ^ (N + K + 1) := by
            exact mul_le_mul (pow_le_pow_right₀ hY1 (by omega)) (pow_le_pow_right₀ hL1 (by omega))
              (by positivity) (by positivity)
        _ = (Y x * Λ x) ^ (N + K + 1) := (mul_pow _ _ _).symm

end Asymptotics
