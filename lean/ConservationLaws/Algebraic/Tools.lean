/-
Tools for Section `an-minimal` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex): the order of an analytic solution of
`(z - z₀) u' = H u` at `z₀`, constancy of a quotient from the Wronskian, and the Riccati
equation `(az + b) σ' = σ² - cσ - β` ("With biases this gives `(cz+d)σ' = σ² - aσ - b`. For
constant nonzero multiplier ... For nonconstant multiplier expand at its real zero ...").
-/
import ConservationLaws.Dilation.RatRelClass
import ConservationLaws.Dilation.Examples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

namespace ConservationLaws

namespace Alg

open scoped Topology
open Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

/-- "Expand at its real zero": if `(z - z₀) u' = H u` near `z₀` with `H` continuous at `z₀`
and `u` analytic and not zero near `z₀`, then `H(z₀)` is the order of `u` at `z₀`. -/
theorem order_eq {u H : ℝ → ℝ} {z₀ : ℝ} (hu : AnalyticAt ℝ u z₀) (hH : ContinuousAt H z₀)
    (hode : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀) * deriv u z = H z * u z)
    (hne : ¬ ∀ᶠ z in 𝓝 z₀, u z = 0) :
    ∃ n : ℕ, H z₀ = n ∧ (u z₀ = 0 → n ≠ 0) := by
  obtain ⟨n, φ, hφ, hφ0, heq⟩ := (hu.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hne
  refine ⟨n, ?_, ?_⟩
  · have hφd : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ φ z :=
      hφ.eventually_analyticAt.mono fun z hz => hz.differentiableAt
    have hder : ∀ᶠ z in 𝓝 z₀, deriv u z = deriv (fun z => (z - z₀) ^ n • φ z) z :=
      heq.eventually_nhds.mono fun z hz => Filter.EventuallyEq.deriv_eq hz
    have key : ∀ᶠ z in 𝓝[≠] z₀,
        (n : ℝ) * φ z + (z - z₀) * deriv φ z - H z * φ z = 0 := by
      filter_upwards [hode, nhdsWithin_le_nhds hφd, nhdsWithin_le_nhds hder,
        nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
      have hz : z - z₀ ≠ 0 := sub_ne_zero.mpr h5
      have hd : HasDerivAt (fun z => (z - z₀) ^ n • φ z)
          ((z - z₀) ^ n • deriv φ z + ((n : ℝ) * (z - z₀) ^ (n - 1) * 1) • φ z) z :=
        (((hasDerivAt_id' z).sub_const z₀).pow n).smul h2.hasDerivAt
      rw [h3, hd.deriv, h4] at h1
      simp only [smul_eq_mul] at h1
      have e : (z - z₀) * ((n : ℝ) * (z - z₀) ^ (n - 1)) = n * (z - z₀) ^ n := by
        rcases n with _ | m
        · simp
        · rw [Nat.add_sub_cancel]
          ring
      apply mul_left_cancel₀ (pow_ne_zero n hz)
      rw [mul_zero]
      linear_combination h1 - φ z * e
    have hF : ContinuousAt (fun z => (n : ℝ) * φ z + (z - z₀) * deriv φ z - H z * φ z) z₀ :=
      ((continuousAt_const.mul hφ.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul hφ.deriv.continuousAt)).sub
        (hH.mul hφ.continuousAt)
    have h0 := tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (key.mono fun z hz => hz.symm))
    simp only [sub_self, zero_mul, add_zero] at h0
    have h1 : ((n : ℝ) - H z₀) * φ z₀ = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 hφ0
  · intro h0 hn
    subst hn
    have h1 := heq.self_of_nhds
    simp only [pow_zero, one_smul] at h1
    exact hφ0 (h1 ▸ h0)

/-- Two solutions of the same linear equation of first order are proportional. -/
theorem wronskian_const {y y₀ : ℝ → ℝ} {a b : ℝ}
    (hy : ∀ z ∈ Set.Ioo a b, DifferentiableAt ℝ y z)
    (hy₀ : ∀ z ∈ Set.Ioo a b, DifferentiableAt ℝ y₀ z)
    (hne : ∀ z ∈ Set.Ioo a b, y₀ z ≠ 0)
    (hW : ∀ z ∈ Set.Ioo a b, deriv y z * y₀ z = y z * deriv y₀ z) :
    ∃ c : ℝ, ∀ z ∈ Set.Ioo a b, y z = c * y₀ z := by
  have hd : ∀ z ∈ Set.Ioo a b, HasDerivAt (fun z => y z / y₀ z)
      ((deriv y z * y₀ z - y z * deriv y₀ z) / y₀ z ^ 2) z := fun z hz =>
    (hy z hz).hasDerivAt.div (hy₀ z hz).hasDerivAt (hne z hz)
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      rw [(hd z hz).deriv, hW z hz, sub_self, zero_div]
      rfl)
  exact ⟨c, fun z hz => (div_eq_iff (hne z hz)).mp (hc z hz)⟩

theorem eq_zero_of_Ioo {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) {a b : ℝ} (hab : a < b)
    (h : ∀ z ∈ Set.Ioo a b, f z = 0) : ∀ z, f z = 0 := by
  have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have h1 : f =ᶠ[𝓝 ((a + b) / 2)] 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with z hz using h z hz
  exact fun z => hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) h1 (Set.mem_univ z)

theorem exists_Ioo_ne {f : ℝ → ℝ} (hf : Continuous f) {z₁ : ℝ} (h : f z₁ ≠ 0) :
    ∃ a b : ℝ, a < b ∧ ∀ z ∈ Set.Ioo a b, f z ≠ 0 := by
  have ho : IsOpen {z | f z ≠ 0} := isOpen_ne_fun hf continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho z₁ h
  refine ⟨z₁ - ε, z₁ + ε, by linarith, fun z hz => hball ?_⟩
  rw [Real.ball_eq_Ioo]
  exact hz

theorem exists_eval_ne {B : ℝ[X]} (hB : B ≠ 0) : ∃ z : ℝ, B.eval z ≠ 0 := by
  by_contra h
  push Not at h
  exact hB (Polynomial.funext fun z => by rw [h z, eval_zero])

theorem comp_neg_X_eq_zero {P : ℝ[X]} (h : P.comp (-X) = 0) : P = 0 := by
  have h1 : (P.comp (-X)).comp (-X) = P := by
    rw [comp_assoc]
    simp
  rw [← h1, h, zero_comp]

/-- `A + B e^{μz} + C e^{2μz} = 0` on the line with `μ ≠ 0` forces `A = B = C = 0`. -/
theorem exp_poly_zero' {μ : ℝ} (hμ : μ ≠ 0) (A B C : ℝ[X])
    (h : ∀ z, A.eval z + B.eval z * Real.exp (μ * z) + C.eval z * Real.exp (2 * μ * z) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · refine exp_poly_zero (k := -μ) (by linarith) A B C fun z => ?_
    have e1 : Real.exp (-(-μ * z)) = Real.exp (μ * z) := by congr 1; ring
    have e2 : Real.exp (-(2 * -μ * z)) = Real.exp (2 * μ * z) := by congr 1; ring
    rw [e1, e2]
    exact h z
  · have h1 := exp_poly_zero (k := μ) hpos (A.comp (-X)) (B.comp (-X)) (C.comp (-X))
      fun z => by
        have e1 : Real.exp (-(μ * z)) = Real.exp (μ * -z) := by congr 1; ring
        have e2 : Real.exp (-(2 * μ * z)) = Real.exp (2 * μ * -z) := by congr 1; ring
        simp only [eval_comp, eval_neg, eval_X]
        rw [e1, e2]
        exact h (-z)
    exact ⟨comp_neg_X_eq_zero h1.1, comp_neg_X_eq_zero h1.2.1, comp_neg_X_eq_zero h1.2.2⟩

theorem isRat_of_const {σ : ℝ → ℝ} {r : ℝ} (h : ∀ z, σ z = r) : IsRat σ :=
  ⟨C r, 1, fun z => by simp, funext fun z => by simp [h z]⟩

theorem continuous_of_analytic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) : Continuous σ :=
  continuous_iff_continuousAt.mpr fun z => (hσ z (Set.mem_univ _)).continuousAt

/-! ### The Riccati equation -/

/-- "For nonconstant multiplier expand at its real zero ... a fractional linear function of
`(z + d/c)^j`": a real-analytic solution of `(az + b) σ' = σ² - cσ - β`, `a ≠ 0`, is rational. -/
theorem riccati_affine {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {a b c β : ℝ} (ha : a ≠ 0)
    (h : ∀ z, (a * z + b) * deriv σ z = σ z ^ 2 - c * σ z - β) : IsRat σ := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ, z₀ = -b / a := ⟨_, rfl⟩
  have hL : ∀ z, a * z + b = a * (z - z₀) := fun z => by
    rw [hz₀]
    field_simp
    ring
  obtain ⟨r₁, hr₁d⟩ : ∃ r₁ : ℝ, r₁ = σ z₀ := ⟨_, rfl⟩
  have hr₁ : r₁ ^ 2 - c * r₁ - β = 0 := by
    have := h z₀
    rw [hL, sub_self, mul_zero, zero_mul] at this
    rw [hr₁d]
    exact this.symm
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ z, w z = σ z - r₁ := ⟨fun z => σ z - r₁, fun _ => rfl⟩
  have hwe : w = fun z => σ z - r₁ := funext hw
  have hwa : AnalyticOnNhd ℝ w Set.univ := by
    rw [hwe]
    exact hσ.sub analyticOnNhd_const
  have hwd : ∀ z, deriv w z = deriv σ z := fun z => by
    rw [hwe]
    exact deriv_sub_const _
  have hode : ∀ z, a * (z - z₀) * deriv w z = w z * (w z + (2 * r₁ - c)) := by
    intro z
    rw [hwd, ← hL, h z, hw]
    linear_combination hr₁
  have hσc := continuous_of_analytic hσ
  have hwc := continuous_of_analytic hwa
  have hw0 : w z₀ = 0 := by rw [hw, hr₁d, sub_self]
  by_cases hz : ∀ᶠ z in 𝓝 z₀, w z = 0
  · have h0 := hwa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z₀) hz
    exact isRat_of_const (r := r₁) fun z => by
      have := h0 (Set.mem_univ z)
      rw [hw] at this
      simpa [sub_eq_zero] using this
  obtain ⟨n, hn, hn0⟩ := order_eq (hwa z₀ trivial) (H := fun z => (w z + (2 * r₁ - c)) / a)
    ((hwc.continuousAt.add continuousAt_const).div_const a)
    (Eventually.of_forall fun z => by
      field_simp
      linear_combination hode z) hz
  have hn0' := hn0 hw0
  have hΔ : 2 * r₁ - c = a * n := by
    simp only [hw0, zero_add] at hn
    field_simp at hn
    linarith
  rcases (hwa z₀ trivial).eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact absurd h1 hz
  obtain ⟨z₁, hz₁w, hz₁⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne (f := fun z => w z * (z - z₀))
    (hwc.mul (continuous_id.sub continuous_const)) (z₁ := z₁)
    (mul_ne_zero hz₁w (sub_ne_zero.mpr hz₁))
  have hyd : ∀ z, HasDerivAt (fun z => (z - z₀) ^ n * (a * n + w z))
      ((n : ℝ) * (z - z₀) ^ (n - 1) * 1 * (a * n + w z) + (z - z₀) ^ n * (0 + deriv w z)) z :=
    fun z => (((hasDerivAt_id' z).sub_const z₀).pow n).mul
      ((hasDerivAt_const z (a * n)).add (hwa z trivial).differentiableAt.hasDerivAt)
  obtain ⟨K, hK⟩ := wronskian_const (y := fun z => (z - z₀) ^ n * (a * n + w z)) (y₀ := w)
    (a := α) (b := γ) (fun z _ => (hyd z).differentiableAt)
    (fun z _ => (hwa z trivial).differentiableAt)
    (fun z hz => (mul_ne_zero_iff.mp (hJ z hz)).1)
    (fun z hz => by
      have hzz : z - z₀ ≠ 0 := (mul_ne_zero_iff.mp (hJ z hz)).2
      have e : (z - z₀) * ((n : ℝ) * (z - z₀) ^ (n - 1)) = n * (z - z₀) ^ n := by
        rcases n with _ | m
        · simp
        · rw [Nat.add_sub_cancel]
          ring
      rw [(hyd z).deriv]
      apply mul_left_cancel₀ (mul_ne_zero ha hzz)
      linear_combination a * (a * n + w z) * w z * e
        + ((z - z₀) ^ n * w z - (z - z₀) ^ n * (a * n + w z)) * hode z
        + (-(z - z₀) ^ n * w z * a * n) * hΔ)
  have hglob := eq_zero_of_Ioo (f := fun z => (z - z₀) ^ n * (a * n + w z) - K * w z)
    ((((analyticOnNhd_id.sub analyticOnNhd_const).pow n).mul
      (analyticOnNhd_const.add hwa)).sub (analyticOnNhd_const.mul hwa)) hαγ
    (fun z hz => by
      have := hK z hz
      linarith)
  refine isRat_of_mul_eq hσc (A := C K - (X - C z₀) ^ n)
    (B := C (a * n) * (X - C z₀) ^ n + C r₁ * (C K - (X - C z₀) ^ n)) ?_ fun z => ?_
  · intro hA
    have e0 := congrArg (eval z₀) hA
    have e1 := congrArg (eval (z₀ + 1)) hA
    simp only [eval_sub, eval_C, eval_pow, eval_X, sub_self, zero_pow hn0', eval_zero,
      add_sub_cancel_left, one_pow] at e0 e1
    linarith
  · have h2 := hglob z
    simp only [hw] at h2
    simp only [eval_sub, eval_C, eval_pow, eval_X, eval_mul, eval_add]
    linear_combination (-1 : ℝ) * h2

/-- A continuous function with values in the roots of `y² - cy - β` is constant. -/
theorem riccati_zero {σ : ℝ → ℝ} (hσ : Continuous σ) {c β : ℝ}
    (h : ∀ z, σ z ^ 2 - c * σ z - β = 0) : IsRat σ := by
  refine isRat_of_const (r := σ 0) fun z => ?_
  by_contra hne
  have hiv := intermediate_value_uIcc (a := 0) (b := z) hσ.continuousOn
  have hinf : (Set.uIcc (σ 0) (σ z)).Infinite := by
    rw [Set.uIcc]
    exact Set.Icc_infinite (min_lt_max.mpr (Ne.symm hne))
  have hp : (X ^ 2 - C c * X - C β : ℝ[X]) ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ[X] => p.coeff 2) h0
    simp at this
  apply hp
  apply eq_zero_of_infinite_isRoot
  refine hinf.mono fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := hiv hy
  simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  exact h x

/-- "For constant nonzero multiplier, separation of roots gives either a rational solution or
a fractional linear function of a nonconstant exponential, contradicting nonrational
algebraicity": a real-analytic solution of `b σ' = σ² - cσ - β`, `b ≠ 0`, which satisfies a quadratic
equation over the polynomials is rational. -/
theorem riccati_const {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {b c β : ℝ} (hb : b ≠ 0)
    (h : ∀ z, b * deriv σ z = σ z ^ 2 - c * σ z - β) {p0 p1 p2 : ℝ[X]} (hp2 : p2 ≠ 0)
    (hq : ∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) : IsRat σ := by
  have hσc := continuous_of_analytic hσ
  have hσd : ∀ z, HasDerivAt σ (deriv σ z) z := fun z =>
    (hσ z trivial).differentiableAt.hasDerivAt
  by_cases hK : 0 ≤ c ^ 2 + 4 * β
  · have hs := Real.sq_sqrt hK
    obtain ⟨r₁, hr₁d⟩ : ∃ r₁ : ℝ, r₁ = (c + Real.sqrt (c ^ 2 + 4 * β)) / 2 := ⟨_, rfl⟩
    have hr₁ : r₁ ^ 2 - c * r₁ - β = 0 := by
      rw [hr₁d]
      linear_combination (1 / 4 : ℝ) * hs
    obtain ⟨Δ, hΔd⟩ : ∃ Δ : ℝ, Δ = 2 * r₁ - c := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ z, w z = σ z - r₁ := ⟨fun z => σ z - r₁, fun _ => rfl⟩
    have hwe : w = fun z => σ z - r₁ := funext hw
    have hwa : AnalyticOnNhd ℝ w Set.univ := by
      rw [hwe]
      exact hσ.sub analyticOnNhd_const
    have hwd : ∀ z, deriv w z = deriv σ z := fun z => by
      rw [hwe]
      exact deriv_sub_const _
    have hode : ∀ z, b * deriv w z = w z * (w z + Δ) := by
      intro z
      rw [hwd, h z, hw, hΔd]
      linear_combination hr₁
    have hwc := continuous_of_analytic hwa
    by_cases hex : ∃ z₁, w z₁ = 0
    · obtain ⟨z₁, hz₁⟩ := hex
      have hz : ∀ᶠ z in 𝓝 z₁, w z = 0 := by
        by_contra hz
        obtain ⟨n, hn, hn0⟩ := order_eq (hwa z₁ trivial)
          (H := fun z => (z - z₁) * (w z + Δ) / b)
          (((continuousAt_id.sub continuousAt_const).mul
            (hwc.continuousAt.add continuousAt_const)).div_const b)
          (Eventually.of_forall fun z => by
            field_simp
            linear_combination (z - z₁) * hode z) hz
        simp only [sub_self, zero_mul, zero_div] at hn
        exact hn0 hz₁ (by exact_mod_cast hn.symm)
      have h0 := hwa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ z₁) hz
      exact isRat_of_const (r := r₁) fun z => by
        have := h0 (Set.mem_univ z)
        rw [hw] at this
        simpa [sub_eq_zero] using this
    push Not at hex
    obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, ∀ z, v z = (w z)⁻¹ := ⟨fun z => (w z)⁻¹, fun _ => rfl⟩
    have hve : v = fun z => (w z)⁻¹ := funext hv
    have hwv : ∀ z, w z * v z = 1 := fun z => by rw [hv, mul_inv_cancel₀ (hex z)]
    have hvd : ∀ z, HasDerivAt v (-deriv w z / w z ^ 2) z := fun z => by
      rw [hve]
      exact ((hwa z trivial).differentiableAt.hasDerivAt).inv (hex z)
    have hvode : ∀ z, b * deriv v z = -1 - Δ * v z := by
      intro z
      rw [(hvd z).deriv, hv]
      have := hex z
      field_simp
      linear_combination (-1 : ℝ) * hode z
    have hσv : ∀ z, v z * σ z = 1 + r₁ * v z := fun z => by
      have h1 := hwv z
      rw [hw] at h1
      linear_combination h1
    by_cases hΔ0 : Δ = 0
    · have hsd : ∀ z, HasDerivAt (fun z => v z + z / b) (deriv v z + 1 / b) z := fun z =>
        (hvd z).differentiableAt.hasDerivAt.add ((hasDerivAt_id' z).div_const b)
      have hconst := is_const_of_deriv_eq_zero (f := fun z => v z + z / b)
        (fun z => (hsd z).differentiableAt)
        (fun z => by
          rw [(hsd z).deriv]
          have := hvode z
          rw [hΔ0] at this
          field_simp
          linarith)
      refine isRat_of_mul_eq hσc (A := C (v 0) - C (1 / b) * X)
        (B := 1 + C r₁ * (C (v 0) - C (1 / b) * X)) ?_ fun z => ?_
      · intro hA
        have := congrArg (fun p : ℝ[X] => p.coeff 1) hA
        simp at this
        exact hb this
      · have h1 := hconst z 0
        simp only [zero_div, add_zero] at h1
        have h2 : v 0 - 1 / b * z = v z := by
          rw [← h1]
          ring
        simp only [eval_sub, eval_C, eval_mul, eval_X, eval_add, eval_one]
        rw [h2]
        exact hσv z
    · have hbΔ : b / Δ ≠ 0 := div_ne_zero hb hΔ0
      obtain ⟨r, K, hrK⟩ := exp_form (σ := v) (fun z => (hvd z).differentiableAt) hbΔ
        (C (-1 / Δ)) (fun z => by
          rw [eval_C]
          have := hvode z
          field_simp
          linarith)
      obtain ⟨μ, hμd⟩ : ∃ μ : ℝ, μ = -(b / Δ)⁻¹ := ⟨_, rfl⟩
      have hμ : μ ≠ 0 := by
        rw [hμd]
        exact neg_ne_zero.mpr (inv_ne_zero hbΔ)
      have hvz : ∀ z, v z = r.eval z + K * Real.exp (μ * z) := fun z => by
        rw [hμd]
        exact congrFun hrK z
      have hquad : ∀ z, (C (r₁ ^ 2) * p2 + C r₁ * p1 + p0).eval z * v z ^ 2
          + (C (2 * r₁) * p2 + p1).eval z * v z + p2.eval z = 0 := by
        intro z
        have h1 := hq z
        have h2 := hwv z
        have h3 : σ z = w z + r₁ := by rw [hw]; ring
        rw [h3] at h1
        simp only [eval_add, eval_mul, eval_C]
        linear_combination v z ^ 2 * h1
          - (p2.eval z * (2 * r₁ * v z + 1 + w z * v z) + p1.eval z * v z) * h2
      obtain ⟨hA, hB, hC⟩ := exp_poly_zero' hμ
        ((C (r₁ ^ 2) * p2 + C r₁ * p1 + p0) * r ^ 2 + (C (2 * r₁) * p2 + p1) * r + p2)
        (C K * (C 2 * (C (r₁ ^ 2) * p2 + C r₁ * p1 + p0) * r + (C (2 * r₁) * p2 + p1)))
        (C (K ^ 2) * (C (r₁ ^ 2) * p2 + C r₁ * p1 + p0))
        (fun z => by
          have h1 := hquad z
          rw [hvz z] at h1
          have e2 : Real.exp (2 * μ * z) = Real.exp (μ * z) ^ 2 := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
          rw [e2]
          simp only [eval_add, eval_mul, eval_C, eval_pow] at h1 ⊢
          linear_combination h1)
      have hK0 : K = 0 := by
        by_contra hK0
        have hA' : C (r₁ ^ 2) * p2 + C r₁ * p1 + p0 = 0 := by
          rcases mul_eq_zero.mp hC with h1 | h1
          · exact absurd (C_eq_zero.mp h1) (pow_ne_zero 2 hK0)
          · exact h1
        rw [hA'] at hA hB
        have hB' : C (2 * r₁) * p2 + p1 = 0 := by
          rcases mul_eq_zero.mp hB with h1 | h1
          · exact absurd (C_eq_zero.mp h1) hK0
          · simpa using h1
        rw [hB'] at hA
        simp only [zero_mul, zero_add] at hA
        exact hp2 hA
      have hvr : ∀ z, v z = r.eval z := fun z => by rw [hvz z, hK0, zero_mul, add_zero]
      refine isRat_of_mul_eq hσc (A := r) (B := 1 + C r₁ * r) ?_ fun z => ?_
      · intro hr0
        have h1 := hwv 0
        rw [hvr 0, hr0, eval_zero, mul_zero] at h1
        exact zero_ne_one h1
      · simp only [eval_add, eval_one, eval_mul, eval_C]
        rw [← hvr z]
        exact hσv z
  · exfalso
    push Not at hK
    obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = Real.sqrt (-(c ^ 2 + 4 * β)) / 2 := ⟨_, rfl⟩
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ -(c ^ 2 + 4 * β) by linarith)
    have hκ : 0 < κ := by
      rw [hκd]
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < -(c ^ 2 + 4 * β) by linarith)
      positivity
    have hκ2 : κ ^ 2 = -(c ^ 2 + 4 * β) / 4 := by
      rw [hκd]
      linear_combination (1 / 4 : ℝ) * hs
    have hQ : ∀ z, b * deriv σ z = (σ z - c / 2) ^ 2 + κ ^ 2 := fun z => by
      rw [h z, hκ2]
      ring
    have hfd : ∀ z, HasDerivAt (fun z => Real.arctan ((σ z - c / 2) / κ) - κ / b * z)
        (1 / (1 + ((σ z - c / 2) / κ) ^ 2) * (deriv σ z / κ) - κ / b * 1) z := fun z =>
      (((hσd z).sub_const (c / 2)).div_const κ).arctan.sub ((hasDerivAt_id' z).const_mul (κ / b))
    have hconst := is_const_of_deriv_eq_zero
      (f := fun z => Real.arctan ((σ z - c / 2) / κ) - κ / b * z)
      (fun z => (hfd z).differentiableAt) (fun z => by
        rw [(hfd z).deriv]
        have hpos : 0 < (σ z - c / 2) ^ 2 + κ ^ 2 := by positivity
        have h1 : deriv σ z = ((σ z - c / 2) ^ 2 + κ ^ 2) / b := by
          rw [← hQ z]
          field_simp
        rw [h1]
        have hκ0 := hκ.ne'
        have hpos' := hpos.ne'
        have h2 : 1 + ((σ z - c / 2) / κ) ^ 2 = ((σ z - c / 2) ^ 2 + κ ^ 2) / κ ^ 2 := by
          field_simp
          ring
        rw [h2]
        field_simp
        ring)
    obtain ⟨f0, hf0⟩ : ∃ f0 : ℝ, f0 = Real.arctan ((σ 0 - c / 2) / κ) - κ / b * 0 := ⟨_, rfl⟩
    have h1 := hconst (b * (Real.pi + |f0|) / κ) 0
    beta_reduce at h1
    rw [← hf0] at h1
    have h2 : κ / b * (b * (Real.pi + |f0|) / κ) = Real.pi + |f0| := by
      have hκ0 := hκ.ne'
      field_simp
    rw [h2] at h1
    have h3 := Real.arctan_lt_pi_div_two ((σ (b * (Real.pi + |f0|) / κ) - c / 2) / κ)
    have h4 := neg_abs_le f0
    linarith [Real.pi_pos]

/-- **The Riccati equation of `an-minimal`**: a real-analytic solution of
`(az + b) σ' = σ² - cσ - β` which is quadratic over the polynomials is rational. -/
theorem riccati_isRat {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {a b c β : ℝ}
    (h : ∀ z, (a * z + b) * deriv σ z = σ z ^ 2 - c * σ z - β) {p0 p1 p2 : ℝ[X]}
    (hp2 : p2 ≠ 0)
    (hq : ∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) : IsRat σ := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, zero_add] at h
    by_cases hb : b = 0
    · subst hb
      exact riccati_zero (continuous_of_analytic hσ) (c := c) (β := β) fun z => by
        have := h z
        rw [zero_mul] at this
        exact this.symm
    · exact riccati_const hσ hb h hp2 hq
  · exact riccati_affine hσ ha h

end Alg

end ConservationLaws
