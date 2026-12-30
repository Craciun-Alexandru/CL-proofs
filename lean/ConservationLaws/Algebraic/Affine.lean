/-
Section `an-dilation` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
the relation `R σ' = σ - q` with an affine `R` and an algebraic `σ`: a real-analytic `σ` which is
algebraic over the polynomials and satisfies `P₁ ((az + b) σ' + σ) + P₀ = 0`, `P₁ ≠ 0`, is
rational. (The paper treats affine `R` under "`q` not Laurent" and "Small degrees"; for an
algebraic `σ` the trace of `σ` over the rational functions is a rational solution of the same
equation, and the difference solves the homogeneous equation.)
-/
import ConservationLaws.Algebraic.Tools

namespace ConservationLaws

namespace Alg

open scoped Topology
open Finset Polynomial Filter ConservationLaws.Dilation ConservationLaws.AnalyticStatement

/-- A root `S` of `∑_{i ≤ n} q_i S^i` satisfies `|q_n S| ≤ ∑ |q_i|`. -/
theorem alg_bound (n : ℕ) (q : ℕ → ℝ) (S : ℝ) (h : ∑ i ∈ range (n + 1), q i * S ^ i = 0) :
    |q n * S| ≤ ∑ i ∈ range (n + 1), |q i| := by
  have hle : |q n| ≤ ∑ i ∈ range (n + 1), |q i| :=
    Finset.single_le_sum (f := fun i => |q i|) (fun i _ => abs_nonneg _)
      (Finset.self_mem_range_succ n)
  rw [abs_mul]
  rcases le_or_gt |S| 1 with h1 | h1
  · calc |q n| * |S| ≤ |q n| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hle
  · rcases n with _ | m
    · simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at h
      simp [h]
    · rw [Finset.sum_range_succ] at h
      have h2 : q (m + 1) * S ^ (m + 1) = -∑ i ∈ range (m + 1), q i * S ^ i := by linarith
      have h3 : |q (m + 1)| * |S| ^ (m + 1) ≤ (∑ i ∈ range (m + 1), |q i|) * |S| ^ m := by
        rw [← abs_pow, ← abs_mul, h2, abs_neg, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by
          have := Finset.mem_range.mp hi
          omega)) (abs_nonneg _)
      have hpos : 0 < |S| ^ m := pow_pos (by linarith) m
      have h4 : |q (m + 1)| * |S| ≤ ∑ i ∈ range (m + 1), |q i| := by
        have h5 : (|q (m + 1)| * |S|) * |S| ^ m
            ≤ (∑ i ∈ range (m + 1), |q i|) * |S| ^ m := by
          rw [mul_assoc, ← pow_succ']
          exact h3
        exact le_of_mul_le_mul_right h5 hpos
      rw [Finset.sum_range_succ (fun i => |q i|)]
      linarith [abs_nonneg (q (m + 1))]

/-- A polynomial bounded by polynomials times a decaying exponential is zero. -/
theorem poly_exp_bound {k : ℝ} (hk : 0 < k) (A : ℝ[X]) (s : Finset ℕ) (B : ℕ → ℝ[X]) (cst : ℝ)
    (h : ∀ z, |A.eval z| ≤ cst * (∑ i ∈ s, |(B i).eval z|) * Real.exp (-(k * z))) : A = 0 := by
  apply eq_zero_of_tendsto
  have h1 : Tendsto (fun z => cst * ∑ i ∈ s, |(B i).eval z * Real.exp (-(k * z))|) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun z => ∑ i ∈ s, |(B i).eval z * Real.exp (-(k * z))|) atTop
        (𝓝 (∑ i ∈ s, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => by simpa using (tendsto_eval_mul_exp (B i) hk).abs
    simpa using h2.const_mul cst
  refine squeeze_zero_norm (fun z => ?_) h1
  rw [Real.norm_eq_abs]
  refine (h z).trans (le_of_eq ?_)
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]

/-- **A relation of minimal degree** of an algebraic `σ` with
`P₁ ((az + b) σ' + σ) + P₀ = 0`: its two highest coefficients `q_{m+1}`, `q_m` satisfy the
identity which says that `-q_m / ((m+1) q_{m+1})` solves the same equation. -/
theorem min_rel {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {P0 P1 : ℝ[X]} {a b : ℝ}
    (hrel : ∀ z, P1.eval z * ((a * z + b) * deriv σ z + σ z) + P0.eval z = 0)
    (halg : ¬ Transc σ) :
    ∃ (m : ℕ) (q : ℕ → ℝ[X]), q (m + 1) ≠ 0 ∧
      (∀ z, ∑ i ∈ range (m + 2), (q i).eval z * σ z ^ i = 0) ∧
      P1 * (C a * X + C b) * (q (m + 1) * derivative (q m) - derivative (q (m + 1)) * q m)
        + P1 * q (m + 1) * q m - ((m : ℝ[X]) + 1) * P0 * q (m + 1) ^ 2 = 0 := by
  classical
  have hσd := fun z => (hσ z trivial).differentiableAt.hasDerivAt
  have hex : ∃ n : ℕ, ∃ Q : ℝ[X][X], Q ≠ 0 ∧
      (∀ z, Q.eval₂ (evalRingHom z) (σ z) = 0) ∧ Q.natDegree = n := by
    unfold Transc at halg
    push Not at halg
    obtain ⟨N, p, hp, hp0⟩ := halg
    have hF : AnalyticOnNhd ℝ (fun z => ∑ i : Fin (N + 1), (p i).eval z * σ z ^ (i : ℕ))
        Set.univ := by
      intro z _
      exact Finset.analyticAt_fun_sum _ fun i _ =>
        ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (p i)) z trivial).mul
          ((hσ z trivial).pow (i : ℕ))
    have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hp
    refine ⟨_, ∑ i : Fin (N + 1), C (p i) * X ^ (i : ℕ), ?_, ?_, rfl⟩
    · intro h0
      apply hp0
      funext j
      have h1 := congrArg (fun Q : ℝ[X][X] => Q.coeff (j : ℕ)) h0
      simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
      rw [Finset.sum_eq_single j (fun i _ hij => if_neg fun h => hij (Fin.ext h.symm))
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl] at h1
      exact h1
    · intro z
      rw [eval₂_finsetSum]
      simp only [eval₂_mul, eval₂_C, eval₂_X_pow, coe_evalRingHom]
      exact hall (Set.mem_univ z)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨Q, hQ0, hQS, hQn⟩ : ∃ Q : ℝ[X][X], Q ≠ 0 ∧
      (∀ z, Q.eval₂ (evalRingHom z) (σ z) = 0) ∧ Q.natDegree = n := hn ▸ Nat.find_spec hex
  have hmin : ∀ R : ℝ[X][X], R ≠ 0 → (∀ z, R.eval₂ (evalRingHom z) (σ z) = 0) →
      n ≤ R.natDegree := fun R hR hRS => hn ▸ Nat.find_min' hex ⟨R, hR, hRS, rfl⟩
  clear hn
  have hsum : ∀ z, ∑ i ∈ range (n + 1), (Q.coeff i).eval z * σ z ^ i = 0 := fun z => by
    have := hQS z
    rw [eval₂_eq_sum_range, hQn] at this
    simpa only [coe_evalRingHom] using this
  have hqn : Q.coeff n ≠ 0 := by
    rw [← hQn]
    exact leadingCoeff_ne_zero.mpr hQ0
  have hqtop : ∀ j, n < j → Q.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (hQn ▸ hj)
  have hn1 : n ≠ 0 := by
    intro h0
    apply hqn
    refine Polynomial.funext fun z => ?_
    have := hsum z
    rw [h0] at this ⊢
    simpa using this
  -- the derivative of the relation
  have hD : ∀ z, ∑ i ∈ range (n + 1), ((derivative (Q.coeff i)).eval z * σ z ^ i
      + (Q.coeff i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z)) = 0 := by
    intro z
    have hd : HasDerivAt (fun z => ∑ i ∈ range (n + 1), (Q.coeff i).eval z * σ z ^ i)
        (∑ i ∈ range (n + 1), ((derivative (Q.coeff i)).eval z * σ z ^ i
          + (Q.coeff i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z))) z :=
      HasDerivAt.fun_sum fun i _ => ((Q.coeff i).hasDerivAt z).mul ((hσd z).pow i)
    have h0 : HasDerivAt (fun z => ∑ i ∈ range (n + 1), (Q.coeff i).eval z * σ z ^ i) 0 z := by
      rw [show (fun z => ∑ i ∈ range (n + 1), (Q.coeff i).eval z * σ z ^ i)
        = fun _ => (0 : ℝ) from funext hsum]
      exact hasDerivAt_const z 0
    exact hd.unique h0
  -- the new relation
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ[X], ∀ i, c i = P1 * (C a * X + C b) * derivative (Q.coeff i)
      - (i : ℝ[X]) * P1 * Q.coeff i - ((i : ℝ[X]) + 1) * Q.coeff (i + 1) * P0 := ⟨_, fun _ => rfl⟩
  have hQ' : ∀ z, ∑ i ∈ range (n + 1), (c i).eval z * σ z ^ i = 0 := by
    intro z
    have e1 : ∀ i : ℕ, (i : ℝ) * σ z ^ (i - 1) * σ z = i * σ z ^ i := by
      intro i
      rcases i with _ | j
      · simp
      · rw [Nat.add_sub_cancel]
        ring
    have hshift : ∑ i ∈ range (n + 1), ((i : ℝ) + 1) * (Q.coeff (i + 1)).eval z * σ z ^ i
        = ∑ i ∈ range (n + 1), (i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1) := by
      rw [Finset.sum_range_succ,
        Finset.sum_range_succ' (fun i => (i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))]
      simp [hqtop (n + 1) (Nat.lt_succ_self n)]
    have hT : ∀ i ∈ range (n + 1), (c i).eval z * σ z ^ i
        = P1.eval z * (a * z + b) * ((derivative (Q.coeff i)).eval z * σ z ^ i
            + (Q.coeff i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z))
          - ((i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))
            * (P1.eval z * ((a * z + b) * deriv σ z + σ z) + P0.eval z)
          + P0.eval z * ((i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))
          - P0.eval z * (((i : ℝ) + 1) * (Q.coeff (i + 1)).eval z * σ z ^ i) := by
      intro i _
      rw [hc]
      simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_natCast, eval_one]
      linear_combination (P1.eval z * (Q.coeff i).eval z) * e1 i
    rw [Finset.sum_congr rfl hT]
    have hsplit : ∑ i ∈ range (n + 1),
        (P1.eval z * (a * z + b) * ((derivative (Q.coeff i)).eval z * σ z ^ i
            + (Q.coeff i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z))
          - ((i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))
            * (P1.eval z * ((a * z + b) * deriv σ z + σ z) + P0.eval z)
          + P0.eval z * ((i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))
          - P0.eval z * (((i : ℝ) + 1) * (Q.coeff (i + 1)).eval z * σ z ^ i))
        = P1.eval z * (a * z + b) * (∑ i ∈ range (n + 1),
            ((derivative (Q.coeff i)).eval z * σ z ^ i
              + (Q.coeff i).eval z * ((i : ℝ) * σ z ^ (i - 1) * deriv σ z)))
          - (∑ i ∈ range (n + 1), (i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))
            * (P1.eval z * ((a * z + b) * deriv σ z + σ z) + P0.eval z)
          + P0.eval z * (∑ i ∈ range (n + 1), (i : ℝ) * (Q.coeff i).eval z * σ z ^ (i - 1))
          - P0.eval z * (∑ i ∈ range (n + 1),
              ((i : ℝ) + 1) * (Q.coeff (i + 1)).eval z * σ z ^ i) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hsplit, hD z, hrel z, hshift]
    ring
  obtain ⟨Q', hQ'd⟩ : ∃ Q' : ℝ[X][X], Q' = ∑ i ∈ range (n + 1), C (c i) * X ^ i := ⟨_, rfl⟩
  have hQ'S : ∀ z, Q'.eval₂ (evalRingHom z) (σ z) = 0 := by
    intro z
    rw [hQ'd, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, coe_evalRingHom]
    exact hQ' z
  have hcoef : ∀ j, j ≤ n → Q'.coeff j = c j := by
    intro j hj
    rw [hQ'd, finsetSum_coeff, Finset.sum_eq_single j]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro i _ hij
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hij)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hdeg' : Q'.natDegree ≤ n := by
    rw [hQ'd]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (by
        have := Finset.mem_range.mp hi
        omega)
  have hR0 : C (Q.coeff n) * Q' - C (c n) * Q = 0 := by
    by_contra hR
    have hRS : ∀ z, (C (Q.coeff n) * Q' - C (c n) * Q).eval₂ (evalRingHom z) (σ z) = 0 := by
      intro z
      rw [eval₂_sub, eval₂_mul, eval₂_mul, hQ'S z, hQS z, mul_zero, mul_zero, sub_zero]
    have h1 := hmin _ hR hRS
    have h2 : (C (Q.coeff n) * Q' - C (c n) * Q).natDegree ≤ n := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans hdeg'
      · exact (natDegree_C_mul_le _ _).trans hQn.le
    have h3 : (C (Q.coeff n) * Q' - C (c n) * Q).leadingCoeff = 0 := by
      rw [leadingCoeff, le_antisymm h2 h1, coeff_sub, coeff_C_mul, coeff_C_mul,
        hcoef n le_rfl]
      ring
    exact hR (leadingCoeff_eq_zero.mp h3)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn1
  refine ⟨m, fun i => Q.coeff i, hqn, hsum, ?_⟩
  have h4 := congrArg (fun R : ℝ[X][X] => R.coeff m) hR0
  simp only [coeff_sub, coeff_C_mul, coeff_zero] at h4
  rw [hcoef m (by omega), hc m, hc (m + 1), hqtop (m + 1 + 1) (by omega)] at h4
  push_cast at h4
  linear_combination h4

/-- **Affine `R` and algebraic `σ`**: a real-analytic `σ` which is algebraic over the polynomials and
satisfies `P₁ ((az + b) σ' + σ) + P₀ = 0`, `P₁ ≠ 0`, is rational. -/
theorem isRat_of_affine_alg {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {P0 P1 : ℝ[X]}
    (hP1 : P1 ≠ 0) {a b : ℝ}
    (hrel : ∀ z, P1.eval z * ((a * z + b) * deriv σ z + σ z) + P0.eval z = 0)
    (halg : ¬ Transc σ) : IsRat σ := by
  have hσc := continuous_of_analytic hσ
  have hσd := fun z => (hσ z trivial).differentiableAt.hasDerivAt
  by_contra hnr
  obtain ⟨m, q, hqn, hsum, hI⟩ := min_rel hσ hrel halg
  obtain ⟨qn, hqnd⟩ : ∃ qn : ℝ[X], qn = q (m + 1) := ⟨_, rfl⟩
  obtain ⟨qm, hqmd⟩ : ∃ qm : ℝ[X], qm = q m := ⟨_, rfl⟩
  rw [← hqnd, ← hqmd] at hI
  rw [← hqnd] at hqn
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ z, u z = ((m : ℝ) + 1) * (qn.eval z * σ z) + qm.eval z :=
    ⟨_, fun _ => rfl⟩
  have hue : u = fun z => ((m : ℝ) + 1) * (qn.eval z * σ z) + qm.eval z := funext hu
  have hud : ∀ z, HasDerivAt u (((m : ℝ) + 1) * ((derivative qn).eval z * σ z
      + qn.eval z * deriv σ z) + (derivative qm).eval z) z := fun z => by
    rw [hue]
    exact (((qn.hasDerivAt z).mul (hσd z)).const_mul _).add (qm.hasDerivAt z)
  have hua : AnalyticOnNhd ℝ u Set.univ := by
    rw [hue]
    exact (analyticOnNhd_const.mul ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) qn).mul hσ)).add
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) qm)
  have hode : ∀ z, P1.eval z * qn.eval z * (a * z + b) * deriv u z
      = P1.eval z * ((a * z + b) * (derivative qn).eval z - qn.eval z) * u z := by
    intro z
    have hIz := congrArg (eval z) hI
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_natCast, eval_one,
      eval_zero] at hIz
    rw [(hud z).deriv, hu]
    linear_combination ((m : ℝ) + 1) * qn.eval z ^ 2 * hrel z + hIz
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hzero : (∀ z, u z = 0) → False := fun h =>
    hnr (isRat_of_mul_eq hσc (A := C ((m : ℝ) + 1) * qn) (B := -qm)
      (mul_ne_zero (C_ne_zero.mpr hm1) hqn) (fun z => by
        have := h z
        rw [hu] at this
        simp only [eval_mul, eval_C, eval_neg]
        linarith))
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      exact hnr (isRat_of_mul_eq hσc (A := P1) (B := -P0) hP1 (fun z => by
        have := hrel z
        rw [eval_neg]
        linarith))
    obtain ⟨z₁, hz₁⟩ := exists_eval_ne (mul_ne_zero hP1 hqn)
    obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne (f := fun z => (P1 * qn).eval z)
      (Polynomial.continuous _) hz₁
    have hy₀d : ∀ z, HasDerivAt (fun z => qn.eval z * Real.exp (-b⁻¹ * z))
        ((derivative qn).eval z * Real.exp (-b⁻¹ * z)
          + qn.eval z * (Real.exp (-b⁻¹ * z) * (-b⁻¹ * 1))) z := fun z =>
      (qn.hasDerivAt z).mul (((hasDerivAt_id' z).const_mul (-b⁻¹)).exp)
    have hy₀a : AnalyticOnNhd ℝ (fun z => qn.eval z * Real.exp (-b⁻¹ * z)) Set.univ := by
      refine (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) qn).mul ?_
      intro z _
      exact AnalyticAt.comp (g := Real.exp) (f := fun z => -b⁻¹ * z) analyticAt_rexp
        (analyticAt_const.mul analyticAt_id)
    obtain ⟨K, hK⟩ := wronskian_const (y := u)
      (y₀ := fun z => qn.eval z * Real.exp (-b⁻¹ * z)) (a := α) (b := γ)
      (fun z _ => (hud z).differentiableAt) (fun z _ => (hy₀d z).differentiableAt)
      (fun z hz => by
        have h1 := hJ z hz
        rw [eval_mul] at h1
        exact mul_ne_zero (mul_ne_zero_iff.mp h1).2 (Real.exp_pos _).ne')
      (fun z hz => by
        have h1 := hJ z hz
        rw [eval_mul] at h1
        have h2 := hode z
        simp only [zero_mul, zero_add] at h2
        have hb' : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
        rw [(hy₀d z).deriv]
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero_iff.mp h1).1 hb)
        linear_combination Real.exp (-b⁻¹ * z) * h2
          + (P1.eval z * u z * qn.eval z * Real.exp (-b⁻¹ * z)) * hb')
    have hglob := eq_zero_of_Ioo (f := fun z => u z - K * (qn.eval z * Real.exp (-b⁻¹ * z)))
      (hua.sub (analyticOnNhd_const.mul hy₀a)) hαγ
      (fun z hz => by
        have := hK z hz
        linarith)
    by_cases hK0 : K = 0
    · exact hzero fun z => by
        have := hglob z
        rw [hK0, zero_mul, sub_zero] at this
        exact this
    have hKa : 0 < |K| := abs_pos.mpr hK0
    have hbound : ∀ z, |qn.eval z| ≤ ((m : ℝ) + 2) / |K|
        * (∑ i ∈ range (m + 2), |(q i).eval z|) * Real.exp (b⁻¹ * z) := by
      intro z
      have h1 := alg_bound (m + 1) (fun i => (q i).eval z) (σ z) (hsum z)
      beta_reduce at h1
      rw [← hqnd] at h1
      have h2 : |qm.eval z| ≤ ∑ i ∈ range (m + 2), |(q i).eval z| := by
        rw [hqmd]
        exact Finset.single_le_sum (f := fun i => |(q i).eval z|) (fun i _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      have h3 : |u z| ≤ ((m : ℝ) + 2) * ∑ i ∈ range (m + 2), |(q i).eval z| := by
        rw [hu]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
        nlinarith [abs_nonneg (qn.eval z * σ z)]
      have h4 : |u z| = |K| * |qn.eval z| * Real.exp (-b⁻¹ * z) := by
        have := hglob z
        rw [sub_eq_zero.mp this, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        ring
      have hE : Real.exp (-b⁻¹ * z) * Real.exp (b⁻¹ * z) = 1 := by
        rw [← Real.exp_add]
        simp
      have h5 : (|K| * |qn.eval z| * Real.exp (-b⁻¹ * z)) * (Real.exp (b⁻¹ * z) / |K|)
          = |qn.eval z| * (Real.exp (-b⁻¹ * z) * Real.exp (b⁻¹ * z)) := by
        field_simp
      rw [hE, mul_one] at h5
      calc |qn.eval z| = (|K| * |qn.eval z| * Real.exp (-b⁻¹ * z))
            * (Real.exp (b⁻¹ * z) / |K|) := h5.symm
        _ ≤ (((m : ℝ) + 2) * ∑ i ∈ range (m + 2), |(q i).eval z|)
            * (Real.exp (b⁻¹ * z) / |K|) :=
          mul_le_mul_of_nonneg_right (h4 ▸ h3) (by positivity)
        _ = _ := by ring
    apply hqn
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · refine poly_exp_bound (k := -b⁻¹) (by
        have := inv_lt_zero.mpr hneg
        linarith) qn (range (m + 2)) q (((m : ℝ) + 2) / |K|) fun z => ?_
      have := hbound z
      rwa [show -(-b⁻¹ * z) = b⁻¹ * z by ring]
    · apply comp_neg_X_eq_zero
      refine poly_exp_bound (k := b⁻¹) (inv_pos.mpr hpos) (qn.comp (-X)) (range (m + 2))
        (fun i => (q i).comp (-X)) (((m : ℝ) + 2) / |K|) fun z => ?_
      have := hbound (-z)
      simp only [eval_comp, eval_neg, eval_X]
      rwa [show b⁻¹ * -z = -(b⁻¹ * z) by ring] at this
  · obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ, z₀ = -b / a := ⟨_, rfl⟩
    have hL : ∀ z, a * z + b = a * (z - z₀) := fun z => by
      rw [hz₀]
      field_simp
      ring
    by_cases hz : ∀ᶠ z in 𝓝 z₀, u z = 0
    · exact hzero fun z => hua.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ z₀) hz (Set.mem_univ z)
    obtain ⟨g, hg, hgdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd qn hqn z₀
    obtain ⟨μ, hμ⟩ : ∃ μ : ℕ, μ = qn.rootMultiplicity z₀ := ⟨_, rfl⟩
    rw [← hμ] at hg
    have hg0 : g.eval z₀ ≠ 0 := fun h => hgdvd (dvd_iff_isRoot.mpr h)
    have hgne : g ≠ 0 := fun h => hg0 (by rw [h, eval_zero])
    have epow : ∀ (t : ℝ) (j : ℕ), t * ((j : ℝ) * t ^ (j - 1)) = j * t ^ j := by
      intro t j
      rcases j with _ | i
      · simp
      · rw [Nat.add_sub_cancel]
        ring
    have hqe : ∀ z, qn.eval z = (z - z₀) ^ μ * g.eval z := fun z => by
      rw [hg]
      simp
    have hq'e : ∀ z, (z - z₀) * (derivative qn).eval z
        = μ * (z - z₀) ^ μ * g.eval z + (z - z₀) ^ (μ + 1) * (derivative g).eval z := by
      intro z
      have h1 : derivative qn = C (μ : ℝ) * (X - C z₀) ^ (μ - 1) * g
          + (X - C z₀) ^ μ * derivative g := by
        rw [hg, derivative_mul, derivative_X_sub_C_pow]
      rw [h1]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
      linear_combination g.eval z * epow (z - z₀) μ
    have hev : ∀ᶠ z in 𝓝[≠] z₀, (P1 * g).eval z ≠ 0 := by
      have hPa := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P1 * g)
      rcases (hPa z₀ trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        have h0 := hPa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ z₀) h
        exact (mul_ne_zero hP1 hgne) (Polynomial.funext fun z => by
          simpa using h0 (Set.mem_univ z))
      · exact h
    obtain ⟨k, hk, -⟩ := order_eq (hua z₀ trivial)
      (H := fun z => ((a * μ - 1) * g.eval z + a * (z - z₀) * (derivative g).eval z)
        / (a * g.eval z))
      (ContinuousAt.div
        ((continuousAt_const.mul g.continuous.continuousAt).add
          ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
            (derivative g).continuous.continuousAt))
        (continuousAt_const.mul g.continuous.continuousAt) (mul_ne_zero ha hg0))
      (by
        filter_upwards [hev, self_mem_nhdsWithin] with z hz1 hz2
        rw [eval_mul] at hz1
        have hA := (mul_ne_zero_iff.mp hz1).1
        have hgz := (mul_ne_zero_iff.mp hz1).2
        have ht : z - z₀ ≠ 0 := sub_ne_zero.mpr hz2
        have h2 := hode z
        rw [hL z, hqe z] at h2
        rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha hgz)]
        apply mul_left_cancel₀ (mul_ne_zero hA (pow_ne_zero μ ht))
        linear_combination h2 + (P1.eval z * u z * a) * hq'e z) hz
    have hk' : a * ((μ : ℝ) - k) = 1 := by
      simp only [sub_self, mul_zero, zero_mul, add_zero] at hk
      rw [div_eq_iff (mul_ne_zero ha hg0)] at hk
      have h1 : (a * μ - 1) * g.eval z₀ = ((k : ℝ) * a) * g.eval z₀ := by linarith
      have h2 := mul_right_cancel₀ hg0 h1
      linarith
    obtain ⟨z₁, hz₁⟩ := exists_eval_ne
      (mul_ne_zero (mul_ne_zero hP1 hqn) (X_sub_C_ne_zero z₀))
    obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne (f := fun z => (P1 * qn * (X - C z₀)).eval z)
      (Polynomial.continuous _) hz₁
    have hY1 : ∀ z, HasDerivAt (fun z => u z * (z - z₀) ^ μ)
        (deriv u z * (z - z₀) ^ μ + u z * ((μ : ℝ) * (z - z₀) ^ (μ - 1) * 1)) z := fun z =>
      (hud z).differentiableAt.hasDerivAt.mul (((hasDerivAt_id' z).sub_const z₀).pow μ)
    have hY2 : ∀ z, HasDerivAt (fun z => qn.eval z * (z - z₀) ^ k)
        ((derivative qn).eval z * (z - z₀) ^ k
          + qn.eval z * ((k : ℝ) * (z - z₀) ^ (k - 1) * 1)) z := fun z =>
      (qn.hasDerivAt z).mul (((hasDerivAt_id' z).sub_const z₀).pow k)
    obtain ⟨K, hK⟩ := wronskian_const (y := fun z => u z * (z - z₀) ^ μ)
      (y₀ := fun z => qn.eval z * (z - z₀) ^ k) (a := α) (b := γ)
      (fun z _ => (hY1 z).differentiableAt) (fun z _ => (hY2 z).differentiableAt)
      (fun z hz => by
        have h1 := hJ z hz
        simp only [eval_mul, eval_sub, eval_X, eval_C] at h1
        exact mul_ne_zero (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1).2
          (pow_ne_zero k (mul_ne_zero_iff.mp h1).2))
      (fun z hz => by
        have h1 := hJ z hz
        simp only [eval_mul, eval_sub, eval_X, eval_C] at h1
        have hA := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1).1
        have ht := (mul_ne_zero_iff.mp h1).2
        have h2 := hode z
        rw [hL z] at h2
        have ode : qn.eval z * (a * (z - z₀)) * deriv u z
            = (a * (z - z₀) * (derivative qn).eval z - qn.eval z) * u z :=
          mul_left_cancel₀ hA (by linear_combination h2)
        rw [(hY1 z).deriv, (hY2 z).deriv]
        apply mul_left_cancel₀ (mul_ne_zero ha ht)
        linear_combination (a * u z * qn.eval z * (z - z₀) ^ k) * epow (z - z₀) μ
          - (a * u z * (z - z₀) ^ μ * qn.eval z) * epow (z - z₀) k
          + ((z - z₀) ^ μ * (z - z₀) ^ k) * ode
          + ((z - z₀) ^ μ * (z - z₀) ^ k * u z * qn.eval z) * hk')
    have hglob := eq_zero_of_Ioo
      (f := fun z => u z * (z - z₀) ^ μ - K * (qn.eval z * (z - z₀) ^ k))
      ((hua.mul ((analyticOnNhd_id.sub analyticOnNhd_const).pow μ)).sub
        (analyticOnNhd_const.mul ((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) qn).mul
          ((analyticOnNhd_id.sub analyticOnNhd_const).pow k)))) hαγ
      (fun z hz => by
        have := hK z hz
        linarith)
    exact hnr (isRat_of_mul_eq hσc (A := C ((m : ℝ) + 1) * qn * (X - C z₀) ^ μ)
      (B := C K * (qn * (X - C z₀) ^ k) - qm * (X - C z₀) ^ μ)
      (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hm1) hqn) (pow_ne_zero μ (X_sub_C_ne_zero z₀)))
      (fun z => by
        have := hglob z
        rw [hu] at this
        simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X]
        linear_combination this))

end Alg

end ConservationLaws
