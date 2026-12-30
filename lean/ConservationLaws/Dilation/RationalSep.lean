/-
Rational activations: separation of the neurons of one layer (Section `an-retained` of
`c2-analytic.tex`, "Nonpolynomial rational `σ` without real poles", the paragraph "Suppose the
next preactivation variation vanishes").
-/
import ConservationLaws.Dilation.Rational

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter

variable {σ : ℝ → ℝ}

/-- The pre-activation of the neuron `k` at the complex point `y`. -/
noncomputable def RatData.zc (D : RatData σ) (P Q : ℝ[X]) (k : ℕ) (y : ℂ) : ℂ :=
  algebraMap ℝ ℂ (D.sc k) * aeval y P / aeval y Q

theorem im_alg {wr ccr t p q : ℝ} {ζ R0 : ℂ}
    (h : algebraMap ℝ ℂ wr - algebraMap ℝ ℂ ccr
        * (algebraMap ℝ ℂ t * algebraMap ℝ ℂ p - ζ * algebraMap ℝ ℂ q) * algebraMap ℝ ℂ q
      = (algebraMap ℝ ℂ t * algebraMap ℝ ℂ p - ζ * algebraMap ℝ ℂ q) ^ 2 * R0) :
    R0.im * ((t * p - ζ.re * q) ^ 2 - ζ.im ^ 2 * q ^ 2)
      - 2 * R0.re * ζ.im * q * (t * p - ζ.re * q) - ccr * ζ.im * q ^ 2 = 0 := by
  simp only [Complex.coe_algebraMap] at h
  have h1 := congrArg Complex.im h
  simp [pow_two] at h1
  first
  | linear_combination h1
  | linear_combination -h1

set_option maxHeartbeats 1000000 in
theorem sep_rat_core (D : RatData σ) {g : ℝ → ℝ} (hgc : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hgn : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) {P Q : ℝ[X]}
    (hnc : ∀ y : ℂ, aeval y P ≠ 0 ∨ aeval y Q ≠ 0)
    (hY : ∀ x ∈ Set.Icc (0 : ℝ) 1, Q.eval (yco x) ≠ 0)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = P.eval (yco x) / Q.eval (yco x))
    {m : ℕ} {c0 : ℝ} {c : ℕ → ℝ} {W : ℕ → ℝ[X]}
    (hΨ : ∀ y : ℂ, aeval y Q ≠ 0 → (∀ j < m, aeval (D.zc P Q j y) D.B ≠ 0) →
      algebraMap ℝ ℂ c0 + ∑ j ∈ range m,
        (algebraMap ℝ ℂ (c j) * (aeval (D.zc P Q j y) D.A / aeval (D.zc P Q j y) D.B)
          + aeval (D.zc P Q j y) D.N / aeval (D.zc P Q j y) D.B ^ 2
            * (aeval y (W j) / aeval y Q ^ 2)) = 0)
    {k : ℕ} (hk : k < m)
    (hbd : ∃ M : ℝ, ∀ᶠ y in atTop, |(W k).eval y / Q.eval y ^ 2| ≤ M) :
    c k = 0 ∧ W k = 0 := by
  have ht : 0 < D.sc k := D.sc_pos k
  have hη : D.ζ.im ≠ 0 := D.hζim
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hQ0 : Q ≠ 0 := fun h => hY 0 h01 (by rw [h, eval_zero])
  obtain ⟨L, hLdef⟩ : ∃ L : ℂ[X], L = C (algebraMap ℝ ℂ (D.sc k)) * P.map (algebraMap ℝ ℂ)
      - C D.ζ * Q.map (algebraMap ℝ ℂ) := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = algebraMap ℝ ℂ (c k) / ((D.κ' : ℂ) + 1) := ⟨_, rfl⟩
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℂ[X], Mt = (W k).map (algebraMap ℝ ℂ)
      - C cc * L * Q.map (algebraMap ℝ ℂ) := ⟨_, rfl⟩
  have hLe : ∀ y, L.eval y = algebraMap ℝ ℂ (D.sc k) * aeval y P - D.ζ * aeval y Q := fun y => by
    rw [hLdef, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_cx, eval_cx]
  have hMe : ∀ y, Mt.eval y = aeval y (W k) - cc * L.eval y * aeval y Q := fun y => by
    rw [hMt, eval_sub, eval_mul, eval_mul, eval_C, eval_cx, eval_cx]
  have hLr : ∀ r : ℝ, (L.eval (algebraMap ℝ ℂ r)).im = -D.ζ.im * Q.eval r := by
    intro r
    rw [hLe, aeval_algMap, aeval_algMap]
    simp
  have hL : L ≠ 0 := by
    intro h
    have h2 : -D.ζ.im * Q.eval (yco 0) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hη) (hY 0 h01)
    exact h2 (by rw [← hLr, h, eval_zero, Complex.zero_im])
  -- the local statement
  have hloc : ∀ x0, L.eval x0 = 0 → ∃ hh : ℂ → ℂ, ContinuousAt hh x0 ∧
      ∀ᶠ y in 𝓝[≠] x0, Mt.eval y = L.eval y ^ 2 * hh y := by
    intro x0 hx0
    rw [hLe] at hx0
    have hq0 : aeval x0 Q ≠ 0 := by
      intro h
      rw [h, mul_zero, sub_zero] at hx0
      have hp : aeval x0 P = 0 := (mul_eq_zero.mp hx0).resolve_left (by simpa using ht.ne')
      exact (hnc x0).elim (fun h' => h' hp) (fun h' => h' h)
    have hu0 : D.zc P Q k x0 = D.ζ := by
      unfold RatData.zc
      rw [div_eq_iff hq0]
      linear_combination hx0
    have hzc : ∀ j, ContinuousAt (D.zc P Q j) x0 := fun j =>
      (continuousAt_const.mul (Polynomial.continuous_aeval P).continuousAt).div
        (Polynomial.continuous_aeval Q).continuousAt hq0
    have hzcw : ∀ j y, D.zc P Q j y
        = algebraMap ℝ ℂ (D.sc j) * (aeval y P / aeval y Q) := fun j y => by
      unfold RatData.zc
      rw [mul_div_assoc]
    have hBj : ∀ j ∈ (range m).erase k, aeval (D.zc P Q j x0) D.B ≠ 0 := by
      intro j hj h
      exact D.g2 (mem_erase.mp hj).1 (aeval x0 P / aeval x0 Q) (by rw [← hzcw]; exact h)
        (by rw [← hzcw, hu0]; exact D.hζB)
    obtain ⟨r, hr⟩ : ∃ r : ℂ → ℂ, ∀ y, r y = algebraMap ℝ ℂ c0 + ∑ j ∈ (range m).erase k,
        (algebraMap ℝ ℂ (c j) * (aeval (D.zc P Q j y) D.A / aeval (D.zc P Q j y) D.B)
          + aeval (D.zc P Q j y) D.N / aeval (D.zc P Q j y) D.B ^ 2
            * (aeval y (W j) / aeval y Q ^ 2)) := ⟨_, fun _ => rfl⟩
    have hrc : ContinuousAt r x0 := by
      have e : r = fun y => algebraMap ℝ ℂ c0 + ∑ j ∈ (range m).erase k,
        (algebraMap ℝ ℂ (c j) * (aeval (D.zc P Q j y) D.A / aeval (D.zc P Q j y) D.B)
          + aeval (D.zc P Q j y) D.N / aeval (D.zc P Q j y) D.B ^ 2
            * (aeval y (W j) / aeval y Q ^ 2)) := funext hr
      have hT : ∀ j ∈ (range m).erase k, ContinuousAt (fun y : ℂ =>
          algebraMap ℝ ℂ (c j) * (aeval (D.zc P Q j y) D.A / aeval (D.zc P Q j y) D.B)
          + aeval (D.zc P Q j y) D.N / aeval (D.zc P Q j y) D.B ^ 2
            * (aeval y (W j) / aeval y Q ^ 2)) x0 := by
        intro j hj
        have t1 : ContinuousAt (fun y : ℂ => aeval (D.zc P Q j y) D.A
            / aeval (D.zc P Q j y) D.B) x0 :=
          (cont_aeval_comp D.A (hzc j)).div (cont_aeval_comp D.B (hzc j)) (hBj j hj)
        have hB2 : aeval (D.zc P Q j x0) D.B ^ 2 ≠ 0 := pow_ne_zero 2 (hBj j hj)
        have hQ2 : aeval x0 Q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
        have tB2 : ContinuousAt (fun y : ℂ => aeval (D.zc P Q j y) D.B ^ 2) x0 :=
          ContinuousAt.pow (cont_aeval_comp D.B (hzc j)) 2
        have t2 : ContinuousAt (fun y : ℂ => aeval (D.zc P Q j y) D.N
            / aeval (D.zc P Q j y) D.B ^ 2) x0 :=
          ContinuousAt.div (f := fun y : ℂ => aeval (D.zc P Q j y) D.N)
            (g := fun y : ℂ => aeval (D.zc P Q j y) D.B ^ 2) (cont_aeval_comp D.N (hzc j)) tB2 hB2
        have tW : ContinuousAt (fun y : ℂ => aeval y (W j)) x0 :=
          (Polynomial.continuous_aeval (W j)).continuousAt
        have tQ : ContinuousAt (fun y : ℂ => aeval y Q) x0 :=
          (Polynomial.continuous_aeval Q).continuousAt
        have tQ2 : ContinuousAt (fun y : ℂ => aeval y Q ^ 2) x0 := ContinuousAt.pow tQ 2
        have t3 : ContinuousAt (fun y : ℂ => aeval y (W j) / aeval y Q ^ 2) x0 :=
          ContinuousAt.div (f := fun y : ℂ => aeval y (W j))
            (g := fun y : ℂ => aeval y Q ^ 2) tW tQ2 hQ2
        exact (continuousAt_const.mul t1).add (t2.mul t3)
      have hS : ContinuousAt (fun y : ℂ => ∑ j ∈ (range m).erase k,
          (algebraMap ℝ ℂ (c j) * (aeval (D.zc P Q j y) D.A / aeval (D.zc P Q j y) D.B)
          + aeval (D.zc P Q j y) D.N / aeval (D.zc P Q j y) D.B ^ 2
            * (aeval y (W j) / aeval y Q ^ 2))) x0 := tendsto_finsetSum _ hT
      rw [e]
      exact continuousAt_const.add hS
    refine ⟨fun y => (-(algebraMap ℝ ℂ (c k) / ((D.κ' : ℂ) + 1)) * D.N₂.eval (D.zc P Q k y)
        - r y * (D.zc P Q k y - D.ζ) ^ D.κ' * D.B₂.eval (D.zc P Q k y) ^ 2)
        / D.Nz.eval (D.zc P Q k y), ?_, ?_⟩
    · have s1 : ContinuousAt (fun y : ℂ => D.N₂.eval (D.zc P Q k y)) x0 :=
        cont_eval_comp _ (hzc k)
      have s2 : ContinuousAt (fun y : ℂ => D.zc P Q k y - D.ζ) x0 :=
        (hzc k).sub continuousAt_const
      have s3 : ContinuousAt (fun y : ℂ => (D.zc P Q k y - D.ζ) ^ D.κ') x0 :=
        ContinuousAt.pow s2 _
      have s4 : ContinuousAt (fun y : ℂ => D.B₂.eval (D.zc P Q k y)) x0 :=
        cont_eval_comp _ (hzc k)
      have s5 : ContinuousAt (fun y : ℂ => D.B₂.eval (D.zc P Q k y) ^ 2) x0 :=
        ContinuousAt.pow s4 2
      have s6 : ContinuousAt (fun y : ℂ => D.Nz.eval (D.zc P Q k y)) x0 :=
        cont_eval_comp _ (hzc k)
      have s7 : ContinuousAt (fun y : ℂ =>
          -(algebraMap ℝ ℂ (c k) / ((D.κ' : ℂ) + 1)) * D.N₂.eval (D.zc P Q k y)
          - r y * (D.zc P Q k y - D.ζ) ^ D.κ' * D.B₂.eval (D.zc P Q k y) ^ 2) x0 :=
        (continuousAt_const.mul s1).sub ((hrc.mul s3).mul s5)
      exact ContinuousAt.div s7 s6 (by rw [hu0]; exact D.Nz_ζ)
    · have ev1 : ∀ᶠ y in 𝓝[≠] x0, aeval y Q ≠ 0 :=
        ((Polynomial.continuous_aeval Q).continuousAt.eventually_ne hq0).filter_mono
          nhdsWithin_le_nhds
      have ev2 : ∀ᶠ y in 𝓝[≠] x0, L.eval y ≠ 0 := by
        have hS : ({y | L.IsRoot y} \ {x0}).Finite :=
          (L.finite_setOfPred_isRoot hL).subset Set.sdiff_subset
        have hSc : ({y | L.IsRoot y} \ {x0})ᶜ ∈ 𝓝 x0 :=
          hS.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds hSc, self_mem_nhdsWithin] with y hy hne h0
        exact hy ⟨h0, hne⟩
      have ev3 : ∀ᶠ y in 𝓝[≠] x0, D.B₂.eval (D.zc P Q k y) ≠ 0 :=
        ((cont_eval_comp D.B₂ (hzc k)).eventually_ne (by rw [hu0]; exact D.hB₂)).filter_mono
          nhdsWithin_le_nhds
      have ev4 : ∀ᶠ y in 𝓝[≠] x0, D.Nz.eval (D.zc P Q k y) ≠ 0 :=
        ((cont_eval_comp D.Nz (hzc k)).eventually_ne (by rw [hu0]; exact D.Nz_ζ)).filter_mono
          nhdsWithin_le_nhds
      have ev5 : ∀ᶠ y in 𝓝[≠] x0, ∀ j ∈ (range m).erase k,
          aeval (D.zc P Q j y) D.B ≠ 0 :=
        (eventually_all_finset _).mpr fun j hj =>
          ((cont_aeval_comp D.B (hzc j)).eventually_ne (hBj j hj)).filter_mono
            nhdsWithin_le_nhds
      filter_upwards [ev1, ev2, ev3, ev4, ev5] with y h1 h2 h3 h4 h5
      have he : D.zc P Q k y - D.ζ = L.eval y / aeval y Q := by
        unfold RatData.zc
        rw [hLe]
        field_simp
      have he0 : D.zc P Q k y - D.ζ ≠ 0 := by
        rw [he]
        exact div_ne_zero h2 h1
      have hBk : aeval (D.zc P Q k y) D.B
          = (D.zc P Q k y - D.ζ) ^ (D.κ' + 1) * D.B₂.eval (D.zc P Q k y) := by
        rw [← eval_cx, D.hfac]
        simp
      have hNk : aeval (D.zc P Q k y) D.N
          = (D.zc P Q k y - D.ζ) ^ D.κ' * D.Nz.eval (D.zc P Q k y) := by
        rw [← eval_cx, D.N_map]
        simp
      have hall : ∀ j < m, aeval (D.zc P Q j y) D.B ≠ 0 := by
        intro j hj
        by_cases hjk : j = k
        · rw [hjk, hBk]
          exact mul_ne_zero (pow_ne_zero _ he0) h3
        · exact h5 j (mem_erase.mpr ⟨hjk, mem_range.mpr hj⟩)
      have hψ := hΨ y h1 hall
      rw [← Finset.add_sum_erase _ _ (mem_range.mpr hk), hBk, hNk] at hψ
      have hNadd : D.Nz.eval (D.zc P Q k y)
          + ((D.κ' : ℂ) + 1) * aeval (D.zc P Q k y) D.A * D.B₂.eval (D.zc P Q k y)
          = (D.zc P Q k y - D.ζ) * D.N₂.eval (D.zc P Q k y) := by
        have h6 := congrArg (eval (D.zc P Q k y)) D.Nz_add
        simpa using h6
      have hl := loc_alg (c := algebraMap ℝ ℂ (c k)) (w := aeval y (W k) / aeval y Q ^ 2)
        (r := r y) hNadd he0 h3 h4 (by linear_combination hψ + hr y)
      have hLq : L.eval y = (D.zc P Q k y - D.ζ) * aeval y Q := by
        rw [he]
        field_simp
      have h7 : aeval y (W k) - cc * L.eval y * aeval y Q = aeval y Q ^ 2
          * (aeval y (W k) / aeval y Q ^ 2
            - algebraMap ℝ ℂ (c k) / ((D.κ' : ℂ) + 1) * (D.zc P Q k y - D.ζ)) := by
        rw [hLq, hcc]
        field_simp
      rw [hMe, h7, hl, hLq]
      ring
  obtain ⟨R, hR⟩ := sq_dvd_of_local hL hloc
  obtain ⟨Mw, hMw⟩ := hbd
  have hRdeg : R.natDegree = 0 := by
    by_contra hne
    have hdeg : 0 < R.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hne)
    have htend := R.tendsto_norm_atTop hdeg (l := atTop) (z := fun y : ℝ => algebraMap ℝ ℂ y)
      (by simpa using tendsto_abs_atTop_atTop)
    have hev : ∀ᶠ y : ℝ in atTop, ‖R.eval (algebraMap ℝ ℂ y)‖
        ≤ Mw / |D.ζ.im| ^ 2 + ‖cc‖ / |D.ζ.im| := by
      filter_upwards [hMw, eventually_eval_ne_zero hQ0] with y hy hq
      have hηp : 0 < |D.ζ.im| := abs_pos.mpr hη
      have hqa : 0 < |Q.eval y| := abs_pos.mpr hq
      have hℓ : |D.ζ.im| * |Q.eval y| ≤ ‖L.eval (algebraMap ℝ ℂ y)‖ := by
        have h1 := Complex.abs_im_le_norm (L.eval (algebraMap ℝ ℂ y))
        rwa [hLr, abs_mul, abs_neg] at h1
      have hℓp : 0 < ‖L.eval (algebraMap ℝ ℂ y)‖ := lt_of_lt_of_le (mul_pos hηp hqa) hℓ
      have hMn : ‖Mt.eval (algebraMap ℝ ℂ y)‖
          ≤ |(W k).eval y| + ‖cc‖ * ‖L.eval (algebraMap ℝ ℂ y)‖ * |Q.eval y| := by
        rw [hMe, aeval_algMap, aeval_algMap]
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_algebraMap', norm_algebraMap', Real.norm_eq_abs,
          Real.norm_eq_abs]
      have hRe : ‖R.eval (algebraMap ℝ ℂ y)‖ * ‖L.eval (algebraMap ℝ ℂ y)‖ ^ 2
          = ‖Mt.eval (algebraMap ℝ ℂ y)‖ := by
        rw [hR, eval_mul, eval_pow, norm_mul, norm_pow, mul_comm]
      have hwa : |(W k).eval y| ≤ Mw * |Q.eval y| ^ 2 := by
        rwa [abs_div, abs_pow, div_le_iff₀ (pow_pos hqa 2)] at hy
      have hMw0 : 0 ≤ Mw := (abs_nonneg _).trans hy
      have hqa' : |Q.eval y| ≤ ‖L.eval (algebraMap ℝ ℂ y)‖ / |D.ζ.im| := by
        rw [le_div_iff₀ hηp]
        linarith [mul_comm |D.ζ.im| |Q.eval y|]
      have a1 : Mw * |Q.eval y| ^ 2 ≤ Mw * (‖L.eval (algebraMap ℝ ℂ y)‖ / |D.ζ.im|) ^ 2 := by
        gcongr
      have a2 : ‖cc‖ * ‖L.eval (algebraMap ℝ ℂ y)‖ * |Q.eval y|
          ≤ ‖cc‖ * ‖L.eval (algebraMap ℝ ℂ y)‖ * (‖L.eval (algebraMap ℝ ℂ y)‖ / |D.ζ.im|) := by
        gcongr
      refine le_of_mul_le_mul_right ?_ (pow_pos hℓp 2)
      have e3 : (Mw / |D.ζ.im| ^ 2 + ‖cc‖ / |D.ζ.im|) * ‖L.eval (algebraMap ℝ ℂ y)‖ ^ 2
          = Mw * (‖L.eval (algebraMap ℝ ℂ y)‖ / |D.ζ.im|) ^ 2
            + ‖cc‖ * ‖L.eval (algebraMap ℝ ℂ y)‖ * (‖L.eval (algebraMap ℝ ℂ y)‖ / |D.ζ.im|) := by
        field_simp
      rw [e3, hRe]
      linarith
    obtain ⟨y, h1, h2⟩ := ((htend.eventually_gt_atTop _).and hev).exists
    exact absurd h2 (not_le.mpr h1)
  have hRC : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hRdeg
  have hcc' : cc = algebraMap ℝ ℂ (c k / ((D.κ' : ℝ) + 1)) := by
    rw [hcc]
    simp
  have hPi : (C (R.coeff 0).im * ((X - C D.ζ.re) ^ 2 - C (D.ζ.im ^ 2))
      - C (2 * (R.coeff 0).re * D.ζ.im) * (X - C D.ζ.re)
      - C (c k / ((D.κ' : ℝ) + 1) * D.ζ.im) : ℝ[X]) = 0 := by
    refine poly_zero_of_vals hgc hgn ht.ne' _ fun x hx => ?_
    have hq := hY x hx
    have h1 := congrArg (eval (algebraMap ℝ ℂ (yco x))) hR
    rw [hMe, eval_mul, eval_pow, hLe, hRC, eval_C, aeval_algMap, aeval_algMap, aeval_algMap,
      hcc'] at h1
    have him := im_alg h1
    rw [hg x hx]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    generalize c k / ((D.κ' : ℝ) + 1) = ccr at him ⊢
    field_simp
    linear_combination him
  have e0 := congrArg (eval D.ζ.re) hPi
  have e1 := congrArg (eval (D.ζ.re + 1)) hPi
  have e2 := congrArg (eval (D.ζ.re - 1)) hPi
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at e0 e1 e2
  have hα : (R.coeff 0).re * D.ζ.im = 0 := by linear_combination (e2 - e1) / 4
  have hβ : (R.coeff 0).im = 0 := by linear_combination e1 - e0 + 2 * hα
  have hc : c k / ((D.κ' : ℝ) + 1) * D.ζ.im = 0 := by
    linear_combination -e0 - D.ζ.im ^ 2 * hβ
  have hα' : (R.coeff 0).re = 0 := (mul_eq_zero.mp hα).resolve_right hη
  have hck : c k = 0 := by
    have h3 := (mul_eq_zero.mp hc).resolve_right hη
    have hk1 : ((D.κ' : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    exact (div_eq_zero_iff.mp h3).resolve_right hk1
  refine ⟨hck, ?_⟩
  have hR0 : R.coeff 0 = 0 := Complex.ext hα' hβ
  rw [hRC, hR0, C_0, mul_zero, hMt, hcc, hck] at hR
  simp only [map_zero, zero_div, zero_mul, sub_zero] at hR
  exact (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hR

end Dilation

end ConservationLaws
