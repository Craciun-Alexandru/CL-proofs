/-
**Proof of Theorem `app-s-thm:deep`, Step 1, for one neuron** (sections/appendix/c-no-laws.tex,
equation `app-s-eq:rho`).

Abstract setting: exponential scales `S` with gauge `x^p`, a moderate algebra `𝒞`, a neuron `ν`
whose scale is `E_ν(t) = 𝔢(c t + D) = exp(-κ (c t + D)^p)`, and a pre-activation
`u = c t + D + δ` with `δ ∼ δ_s` small in `𝒟_J`, `ν ∉ J`. If `σ` has a regular tail, then
* `ε = exp(-κ(u^p - (c t + D)^p))` (so that `𝔢(u) = E_ν ε`) has an expansion `e ∈ 𝒟_J` with
  leading coefficient `1` (Lemma `app-s-lem:calc` (b), (d));
* `a_n(u)`, `b_n(u)` have expansions `α_n, β_n ∈ 𝒟_J` with leading coefficients
  `a_n(c t + D)`, `b_n(c t + D)` (Lemma `app-s-lem:calc` (e));
* for all reals `α₀, β₀` and every `w ∼ W ∈ 𝒟_J`,
  `α₀ ρ + β₀ ρ̃ w ∼ ∑_{n ≥ 1} E_ν^n ε^n [α₀ α_n + β₀ β_n W]` (`shift`), where
  `ρ = σ(u) - A u - B`, `ρ̃ = σ'(u) - A` (equation `app-s-eq:rho` and the expansion of `T_j` in
  Step 3).

Main declaration: `DeepKernel.neuron_expansion`.
-/
import ConservationLaws.DeepKernel.Hyp
import ConservationLaws.ForMathlib.ExpScale.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Real Asymptotics Asymptotics.ExpScales
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ExpScales ι}
variable {𝒞 : Subalgebra ℝ (ℝ → ℝ)}

local notation "Cs" => MvPowerSeries.C (σ := ι)

theorem affine_mem {c D : ℝ} (hid : (fun t : ℝ => t) ∈ 𝒞) : (fun t => c * t + D) ∈ 𝒞 := by
  have h1 := const_mul_mem hid c
  have h2 : (fun _ : ℝ => D) ∈ 𝒞 := algebraMap_mem 𝒞 D
  exact add_mem h1 h2

/-- `u = y + δ → ∞` if `y(t) = c t + D`, `c > 0`, and `δ` is beyond `0`. -/
theorem tendsto_affine_add {c D : ℝ} (hc : 0 < c) {δ : ℝ → ℝ} (hδ : ∀ᶠ t in atTop, |δ t| < 1) :
    Tendsto (fun t => c * t + D + δ t) atTop atTop := by
  have h1 : Tendsto (fun t => c * t + (D - 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hc tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [hδ] with t ht
  have := (abs_lt.mp ht).1
  linarith

/-- The bound of the derivatives near `c t + D`, from (T2). -/
theorem bound_near {F : ℝ → ℝ} {c D : ℝ} (hc : 0 < c) {i : ℕ}
    (hF : ∃ K : ℕ, ∀ᶠ z in atTop, |iteratedDeriv i F z| ≤ z ^ K) :
    ∃ (K : ℕ) (C : ℝ), ∀ᶠ t in atTop, ∀ s, |s| < 1 →
      |iteratedDeriv i F (c * t + D + s)| ≤ C * t ^ K := by
  obtain ⟨K, hK⟩ := hF
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hK
  refine ⟨K, (c + |D| + 1) ^ K, ?_⟩
  filter_upwards [eventually_ge_atTop ((max Z 1 - D + 1) / c), eventually_ge_atTop (1 : ℝ)]
    with t ht ht1 s hs
  have hs' := abs_lt.mp hs
  have hct : max Z 1 - D + 1 ≤ c * t := by rw [div_le_iff₀ hc] at ht; linarith
  have hz1 : max Z 1 ≤ c * t + D + s := by linarith
  have hzZ : Z ≤ c * t + D + s := le_trans (le_max_left _ _) hz1
  have hz0 : 0 ≤ c * t + D + s := le_trans (by norm_num) (le_trans (le_max_right _ _) hz1)
  refine (hZ _ hzZ).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ hz0 ?_ K
  have h1 := le_abs_self D
  have h2 : |D| ≤ |D| * t := le_mul_of_one_le_right (abs_nonneg D) ht1
  nlinarith

/-- **Step 1 for one neuron** (equation `app-s-eq:rho`): the expansions of `ε`, `a_n(u)`,
`b_n(u)`, and of `α₀ ρ + β₀ ρ̃ w`. -/
theorem neuron_expansion {σ : ℝ → ℝ} {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ}
    (hσ : TailHyp σ A B κ p a b) (h𝒞 : IsModerate 𝒞) (hp : S.p = p)
    (hid : (fun t : ℝ => t) ∈ 𝒞) {J : Set ι} {ν : ι} (hν : ν ∉ J) {c D : ℝ} (hc : 0 < c)
    (hE : S.E ν = fun t => Real.exp (-κ * (c * t + D) ^ p))
    (hgen_a : ∀ n, 1 ≤ n → ∀ i, (fun t => iteratedDeriv i (a n) (c * t + D)) ∈ 𝒞)
    (hgen_b : ∀ n, 1 ≤ n → ∀ i, (fun t => iteratedDeriv i (b n) (c * t + D)) ∈ 𝒞)
    {δ : ℝ → ℝ} {δs : MvPowerSeries ι (ℝ → ℝ)} (hδ : S.HasExp 𝒞 δ δs)
    (hδ0 : MvPowerSeries.constantCoeff δs = 0) (hδJ : SuppIn J δs) :
    ∃ (e : MvPowerSeries ι (ℝ → ℝ)) (α β : ℕ → MvPowerSeries ι (ℝ → ℝ)),
      (∀ m, MvPowerSeries.coeff m e ∈ 𝒞) ∧ MvPowerSeries.constantCoeff e = 1 ∧ SuppIn J e ∧
      (∀ n, 1 ≤ n → (∀ m, MvPowerSeries.coeff m (α n) ∈ 𝒞) ∧
        MvPowerSeries.constantCoeff (α n) = (fun t => a n (c * t + D))) ∧
      (∀ n, 1 ≤ n → (∀ m, MvPowerSeries.coeff m (β n) ∈ 𝒞) ∧
        MvPowerSeries.constantCoeff (β n) = (fun t => b n (c * t + D))) ∧
      (∀ n, SuppIn J (α n)) ∧ (∀ n, SuppIn J (β n)) ∧
      ∀ (α₀ β₀ : ℝ) (w : ℝ → ℝ) (W : MvPowerSeries ι (ℝ → ℝ)), S.HasExp 𝒞 w W → SuppIn J W →
        S.HasExp 𝒞 (fun t => α₀ * (σ (c * t + D + δ t) - A * (c * t + D + δ t) - B)
            + β₀ * (deriv σ (c * t + D + δ t) - A) * w t)
          (shift ν fun n => e ^ n * (Cs (fun _ => α₀) * α n + Cs (fun _ => β₀) * β n * W)) := by
  set y : ℝ → ℝ := fun t => c * t + D with hy
  have hyC : y ∈ 𝒞 := affine_mem hid
  have hyE : S.HasExp 𝒞 y (Cs y) := hasExp_C h𝒞 hyC
  set u : ℝ → ℝ := fun t => c * t + D + δ t with hu
  have huE : S.HasExp 𝒞 u (Cs y + δs) := (hyE.add hδ).congr (Eventually.of_forall fun t => rfl)
  have hδsmall := hδ.small_zero hδ0
  have hδ1 := hδsmall.eventually_abs_lt_one
  have hutend : Tendsto u atTop atTop := tendsto_affine_add hc hδ1
  -- the series of `ε`
  set argF : ℝ → ℝ := fun t => -κ * (u t ^ p - y t ^ p) with hargF
  set argS := Cs (fun _ => -κ) * ((Cs y + δs) ^ p - (Cs y) ^ p) with hargS
  have hargE : S.HasExp 𝒞 argF argS :=
    (((huE.pow h𝒞 p).sub (hyE.pow h𝒞 p)).const_mul h𝒞 (-κ)).congr
      (Eventually.of_forall fun t => rfl)
  have harg0 : MvPowerSeries.constantCoeff argS = 0 := by
    simp only [hargS, map_mul, map_sub, map_pow, map_add, MvPowerSeries.constantCoeff_C, hδ0,
      add_zero, sub_self, mul_zero]
  have hargJ : SuppIn J argS :=
    (suppIn_C J _).mul ((((suppIn_C J y).add hδJ).pow p).sub ((suppIn_C J y).pow p))
  have hexpE := hargE.comp (F := Real.exp) (y := fun _ => 0) h𝒞 harg0
    (Eventually.of_forall fun _ => Real.contDiff_exp.contDiffOn)
    (fun i => by
      have : (fun x : ℝ => iteratedDeriv i Real.exp ((fun _ : ℝ => (0 : ℝ)) x)) = fun _ => 1 := by
        funext x; simp [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
      rw [this]; exact one_mem _)
    (fun i => ⟨0, Real.exp 1, Eventually.of_forall fun x s hs => by
      simp only [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, zero_add, pow_zero, mul_one]
      rw [abs_of_pos (Real.exp_pos s)]
      exact Real.exp_le_exp.mpr (le_of_lt (abs_lt.mp hs).2)⟩)
  set e := taylorComp (fun i x => (Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i Real.exp ((fun _ => (0 : ℝ)) x))
    argS with he
  have he1 : MvPowerSeries.constantCoeff e = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorComp]
    funext x; simp
  -- the series of `a_n(u)` and `b_n(u)`
  obtain ⟨z₀, hz₀⟩ := hσ.smooth
  have hsm : ∀ F : ℝ → ℝ, ContDiffOn ℝ ∞ F (Set.Ioi z₀) →
      ∀ᶠ t in atTop, ContDiffOn ℝ ∞ F (Set.Ioo (y t - 1) (y t + 1)) := by
    intro F hF
    have : Tendsto y atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hc tendsto_id)
    filter_upwards [this.eventually_ge_atTop (z₀ + 1)] with t ht
    exact hF.mono fun z hz => by simp only [Set.mem_Ioi]; linarith [hz.1]
  set α : ℕ → MvPowerSeries ι (ℝ → ℝ) := fun n =>
    taylorComp (fun i x => (Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i (a n) (y x)) δs with hα
  set β : ℕ → MvPowerSeries ι (ℝ → ℝ) := fun n =>
    taylorComp (fun i x => (Nat.factorial i : ℝ)⁻¹ * iteratedDeriv i (b n) (y x)) δs with hβ
  have hαE : ∀ n, 1 ≤ n → S.HasExp 𝒞 (fun t => a n (y t + δ t)) (α n) := fun n hn =>
    hδ.comp h𝒞 hδ0 (hsm _ (hz₀ n hn).1) (hgen_a n hn)
      (fun i => bound_near hc (hσ.iteratedDeriv_bound_a hn i))
  have hβE : ∀ n, 1 ≤ n → S.HasExp 𝒞 (fun t => b n (y t + δ t)) (β n) := fun n hn =>
    hδ.comp h𝒞 hδ0 (hsm _ (hz₀ n hn).2) (hgen_b n hn)
      (fun i => bound_near hc (hσ.iteratedDeriv_bound_b hn i))
  refine ⟨e, α, β, hexpE.1, he1, hargJ.taylorComp _, fun n hn => ⟨(hαE n hn).1, ?_⟩,
    fun n hn => ⟨(hβE n hn).1, ?_⟩, fun n => hδJ.taylorComp _, fun n => hδJ.taylorComp _, ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorComp]
    funext x; simp [hy]
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorComp]
    funext x; simp [hy]
  intro α₀ β₀ w W hw hWJ
  set ε : ℝ → ℝ := fun t => Real.exp (0 + argF t) with hε
  have hEε : ∀ t, S.E ν t * ε t = Real.exp (-κ * u t ^ p) := by
    intro t
    rw [hE]
    simp only [hε, hargF, ← Real.exp_add]
    congr 1
    simp only [hy, hu]
    ring
  refine hasExp_shift h𝒞 hν (φ := fun n t => ε t ^ n * (α₀ * a n (u t) + β₀ * b n (u t) * w t))
    (fun n hn => ((hexpE.pow h𝒞 n).mul h𝒞 ((((hαE n hn).const_mul h𝒞 α₀).add
      (((hβE n hn).const_mul h𝒞 β₀).mul h𝒞 hw)))).congr (Eventually.of_forall fun t => ?_))
    (fun n => (hargJ.taylorComp _).pow n |>.mul (((suppIn_C J _).mul (hδJ.taylorComp _)).add
      (((suppIn_C J _).mul (hδJ.taylorComp _)).mul hWJ))) ?_
  · simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, hε, hu, hy]
  -- the approximation, from (T1)
  intro M
  set lam' := κ * (c / 2) ^ p with hlam'
  have hlam'0 : 0 < lam' := mul_pos hσ.κ_pos (pow_pos (by linarith) p)
  refine ⟨⌈M / lam'⌉₊, fun N hN => ?_⟩
  have hNM : M < ((N : ℝ) + 1 / 2) * lam' := by
    have h1 : M / lam' ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hlam'0] at h1
    nlinarith
  obtain ⟨Ca, hCa⟩ := ((hσ.expand N).comp_tendsto hutend).bound
  obtain ⟨Cb, hCb⟩ := ((hσ.expand_deriv N).comp_tendsto hutend).bound
  have hwB := hw.polyBdd h𝒞
  have hgB : PolyBdd fun t => |α₀| * |Ca| + |β₀| * |Cb| * |w t| :=
    (PolyBdd.const _).add (((PolyBdd.const (|β₀| * |Cb|)).mul
      (hwB.of_le (Eventually.of_forall fun t => by simp))).congr
        (Eventually.of_forall fun t => rfl))
  refine small_of_le hNM hgB ?_
  have hubig : ∀ᶠ t in atTop, c / 2 * t ≤ u t := by
    filter_upwards [hδ1, eventually_ge_atTop ((|D| + 1) * 2 / c)] with t ht htD
    have h1 := (abs_lt.mp ht).1
    have h2 : (|D| + 1) * 2 ≤ c * t := by rw [div_le_iff₀ hc] at htD; linarith
    simp only [hu]
    linarith [neg_abs_le D]
  filter_upwards [hCa, hCb, hubig, eventually_ge_atTop (0 : ℝ)] with t ha hb hut ht0
  simp only [Function.comp, Real.norm_eq_abs] at ha hb
  rw [abs_of_pos (Real.exp_pos _)] at ha hb
  have hexp : Real.exp (-((N : ℝ) + 1 / 2) * κ * u t ^ p)
      ≤ Real.exp (-(((N : ℝ) + 1 / 2) * lam') * t ^ S.p) := by
    rw [hp]
    refine Real.exp_le_exp.mpr ?_
    have hup : (c / 2 * t) ^ p ≤ u t ^ p := pow_le_pow_left₀ (by positivity) hut p
    have : (c / 2 * t) ^ p = (c / 2) ^ p * t ^ p := mul_pow _ _ _
    have hk : 0 ≤ ((N : ℝ) + 1 / 2) * κ := by have := hσ.κ_pos; positivity
    rw [hlam']
    nlinarith
  -- the identity
  have hid' : (α₀ * (σ (c * t + D + δ t) - A * (c * t + D + δ t) - B)
      + β₀ * (deriv σ (c * t + D + δ t) - A) * w t)
      - ∑ n ∈ Icc 1 N, S.E ν t ^ n * (ε t ^ n * (α₀ * a n (u t) + β₀ * b n (u t) * w t))
      = α₀ * (σ (u t) - (A * u t + B + ∑ n ∈ Icc 1 N, a n (u t) * Real.exp (-κ * u t ^ p) ^ n))
        + β₀ * w t * (deriv σ (u t) - (A + ∑ n ∈ Icc 1 N,
          b n (u t) * Real.exp (-κ * u t ^ p) ^ n)) := by
    have hpow : ∀ n, S.E ν t ^ n * ε t ^ n = Real.exp (-κ * u t ^ p) ^ n := fun n => by
      rw [← mul_pow, hEε]
    have : ∑ n ∈ Icc 1 N, S.E ν t ^ n * (ε t ^ n * (α₀ * a n (u t) + β₀ * b n (u t) * w t))
        = α₀ * ∑ n ∈ Icc 1 N, a n (u t) * Real.exp (-κ * u t ^ p) ^ n
          + β₀ * w t * ∑ n ∈ Icc 1 N, b n (u t) * Real.exp (-κ * u t ^ p) ^ n := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_assoc, hpow]; ring
    rw [this]
    simp only [hu]
    ring
  rw [hid']
  set X := Real.exp (-(((N : ℝ) + 1 / 2) * lam') * t ^ S.p)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  calc |α₀ * (σ (u t) - (A * u t + B + ∑ n ∈ Icc 1 N, a n (u t) * Real.exp (-κ * u t ^ p) ^ n))
        + β₀ * w t * (deriv σ (u t) - (A + ∑ n ∈ Icc 1 N,
          b n (u t) * Real.exp (-κ * u t ^ p) ^ n))|
      ≤ |α₀| * (|Ca| * X) + |β₀| * |w t| * (|Cb| * X) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left (ha.trans ?_) (abs_nonneg _)
          exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
        · rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          exact mul_le_mul (le_abs_self _) hexp (Real.exp_pos _).le (abs_nonneg _)
    _ = (|α₀| * |Ca| + |β₀| * |Cb| * |w t|) * X := by ring
    _ ≤ |(|α₀| * |Ca| + |β₀| * |Cb| * |w t|)| * X :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hX

end DeepKernel

end ConservationLaws
