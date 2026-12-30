/-
**Exponential tails** (proof of Corollary `app-s-cor:list`, paragraph "Exponential tails",
sections/appendix/c-no-laws.tex): activations with
`σ(z) = A z + B + ∑_{n ≥ 1} P_n(z) e^{-nκz}` near `+∞`, `P_n` polynomials, have a regular tail
(Definition `app-s-def:tail`) with `p = 1`, `a_n = P_n`, `b_n = P_n' - nκ P_n`.

* `tailHyp_of_polyExp`: (T1)–(T3) from expansions of `σ` and `σ'` with remainders
  `O(z^K e^{-(N+1)κz})`, and two indices `n ≠ m` with `P_n ≠ 0 ≠ P_m` (the paper's condition
  "the series is neither zero nor a single term `c e^{-nκz}`" is used in this form, which is
  what (T3) needs, see the docstring).
* `polyExp_expansions`: both expansions from an exact identity
  `σ(z) = A z + B + ∑_{n=1}^N P_n(z) E^n + E^{N+1} (h₀(E) + z h₁(E))`, `E = e^{-κz}`, with
  `h₀, h₁` analytic at `0`, valid for large `z`. The expansion of `σ'` is obtained by
  differentiating the identity, so its coefficients are automatically `P_n' - nκ P_n`.

The paper's sufficient condition in Corollary `app-s-cor:list` (bounds
`|P_n| + |P_n'| ≤ C^n (1+|z|)^C` and termwise differentiation) is not formalized as such; the
four exponential activations are treated through `polyExp_expansions` (Swish, SiLU, Mish) or
directly (softplus).
-/
import ConservationLaws.DeepKernel.Hyp
import ConservationLaws.ForMathlib.PolyPowTame
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Asymptotics Set Polynomial
open scoped Topology ContDiff

/-! ### Polynomial coefficient algebras are moderate -/

/-- The subalgebra of polynomial functions `ℝ → ℝ`. -/
noncomputable def polyFun : Subalgebra ℝ (ℝ → ℝ) := (aeval (R := ℝ) fun x : ℝ => x).range

theorem eval_mem_polyFun (P : ℝ[X]) : (fun x => P.eval x) ∈ polyFun :=
  ⟨P, by funext x; simp [aeval_fn_apply]⟩

/-- The algebra of polynomial functions is moderate. -/
theorem moderate_polyFun : Moderate polyFun := by
  intro c hc
  obtain ⟨P, rfl⟩ := hc
  convert P.isPowTame_eval using 1
  funext x
  simp [aeval_fn_apply]

/-- **(T2) for polynomial coefficients**: if all `a_n`, `b_n` are polynomial functions, the
algebra `𝒞` is moderate, for every family `(C_ν, D_ν)` (`𝒞 ⊆ ℝ[x]`). -/
theorem moderate_tailAlgebra_poly (P Q : ℕ → ℝ[X]) {S : ℕ} (C D : Fin S → ℝ) :
    Moderate (tailAlgebra (fun n z => (P n).eval z) (fun n z => (Q n).eval z) C D) := by
  refine Moderate.mono (tailAlgebra_le ?_ ?_ ?_) moderate_polyFun
  · simpa using eval_mem_polyFun X
  · intro n _ i ν
    rw [Polynomial.iteratedDeriv_eval]
    convert eval_mem_polyFun ((derivative^[i] (P n)).comp
      (Polynomial.C (C ν) * X + Polynomial.C (D ν))) using 2 with x
    simp [eval_comp]
  · intro n _ i ν
    rw [Polynomial.iteratedDeriv_eval]
    convert eval_mem_polyFun ((derivative^[i] (Q n)).comp
      (Polynomial.C (C ν) * X + Polynomial.C (D ν))) using 2 with x
    simp [eval_comp]

/-! ### Non-resonance for polynomial coefficients -/

/-- The derivative coefficients of an exponential tail: `b_n = P_n' - nκ P_n`. -/
noncomputable def expTailDeriv (κ : ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  derivative (P n) - Polynomial.C ((n : ℝ) * κ) * P n

/-- The degree computation of (T3): if `α P + (γ₁ X + γ₀)(P' - c P) = 0` with `P ≠ 0`, `c ≠ 0`,
then `γ₁ = 0` (top coefficient) and `α = c γ₀` (next coefficient). -/
theorem coeff_relation {P : ℝ[X]} (hP : P ≠ 0) {c α γ₁ γ₀ : ℝ} (hc : c ≠ 0)
    (h : Polynomial.C α * P + (Polynomial.C γ₁ * X + Polynomial.C γ₀) *
      (derivative P - Polynomial.C c * P) = 0) : γ₁ = 0 ∧ α = γ₀ * c := by
  set d := P.natDegree
  have hℓ : P.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have h1 : P.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : P.coeff (d + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  set Q := derivative P - Polynomial.C c * P
  have h' : Polynomial.C α * P + Polynomial.C γ₁ * (X * Q) + Polynomial.C γ₀ * Q = 0 := by
    rw [← h]; ring
  have e1 := congrArg (fun R => R.coeff (d + 1)) h'
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, Q, coeff_sub, coeff_derivative, h1, h2,
    coeff_zero] at e1
  have hγ₁ : γ₁ = 0 := by
    have : γ₁ * (c * P.coeff d) = 0 := by linear_combination -e1
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (mul_ne_zero hc hℓ)
  refine ⟨hγ₁, ?_⟩
  have e0 := congrArg (fun R => R.coeff d) h'
  simp only [coeff_add, coeff_C_mul, Q, coeff_sub, coeff_derivative, h1, hγ₁, zero_mul,
    coeff_zero] at e0
  have : (α - γ₀ * c) * P.coeff d = 0 := by linear_combination e0
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hℓ

/-- A polynomial vanishing at all large `z` is zero. -/
theorem eq_zero_of_eventually_eval {R : ℝ[X]} (h : ∀ᶠ z in atTop, R.eval z = 0) : R = 0 := by
  obtain ⟨z₀, hz₀⟩ := h.exists_forall_of_atTop
  exact eq_zero_of_infinite_isRoot R ((Ici_infinite z₀).mono fun z hz => hz₀ z hz)

/-! ### The exponential bound -/

/-- `z^K e^{-(N+1)κz} = O(e^{-(N+1/2)κz})`. -/
theorem isBigO_pow_mul_exp_tail {κ : ℝ} (hκ : 0 < κ) (N K : ℕ) :
    (fun z : ℝ => z ^ K * Real.exp (-κ * z) ^ (N + 1)) =O[atTop]
      fun z => Real.exp (-((N : ℝ) + 1 / 2) * κ * z) := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop K (show 0 < κ / 2 by positivity)).isBigO
  have h2 := h1.mul (isBigO_refl (fun z : ℝ => Real.exp (-κ * z) ^ (N + 1)) atTop)
  refine h2.congr' (Eventually.of_forall fun z => rfl) (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-! ### The regular tail -/

/-- **Exponential tails have a regular tail** (Corollary `app-s-cor:list`, paragraph
"Exponential tails"). Data: `p = 1`, `a_n = P_n`, `b_n = P_n' - nκ P_n` (`expTailDeriv`).
Hypotheses: `σ ∈ C¹`, `A ≠ 0`, `κ > 0`, for every `N` expansions of `σ` and `σ'` with remainders
`O(z^K e^{-(N+1)κz})`, and two different indices `n, m ≥ 1` with `P_n ≠ 0`, `P_m ≠ 0`.

The paper's (T3) argument assumes that the series is "neither zero nor a single term
`c e^{-nκz}` with a constant `c`"; it shows that a resonance forces every nonzero `P_n` to be a
constant with `n = α/(κγ)`. The hypothesis used here (two nonzero `P_n`) is the case that occurs
for softplus, SiLU, Swish and Mish; a single nonconstant `P_n` would also suffice but is not
needed. -/
theorem tailHyp_of_polyExp {σ : ℝ → ℝ} {A B κ : ℝ} (P : ℕ → ℝ[X])
    (hσ : ContDiff ℝ 1 σ) (hA : A ≠ 0) (hκ : 0 < κ)
    (hexp : ∀ N : ℕ, ∃ K : ℕ, (fun z => σ z - (A * z + B +
        ∑ n ∈ Finset.Icc 1 N, (P n).eval z * Real.exp (-κ * z) ^ n)) =O[atTop]
      fun z => z ^ K * Real.exp (-κ * z) ^ (N + 1))
    (hexp' : ∀ N : ℕ, ∃ K : ℕ, (fun z => deriv σ z - (A +
        ∑ n ∈ Finset.Icc 1 N, (expTailDeriv κ P n).eval z * Real.exp (-κ * z) ^ n)) =O[atTop]
      fun z => z ^ K * Real.exp (-κ * z) ^ (N + 1))
    (hres : ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ P n ≠ 0 ∧ P m ≠ 0) :
    TailHyp σ A B κ 1 (fun n z => (P n).eval z) (fun n z => (expTailDeriv κ P n).eval z) where
  contDiff := hσ
  A_ne := hA
  κ_pos := hκ
  p_mem := Or.inl rfl
  smooth := ⟨0, fun n _ => ⟨by simpa using ((P n).contDiff_aeval (𝕜 := ℝ) ∞).contDiffOn,
    by simpa using ((expTailDeriv κ P n).contDiff_aeval (𝕜 := ℝ) ∞).contDiffOn⟩⟩
  expand N := by
    obtain ⟨K, hK⟩ := hexp N
    simp only [pow_one]
    exact hK.trans (isBigO_pow_mul_exp_tail hκ N K)
  expand_deriv N := by
    obtain ⟨K, hK⟩ := hexp' N
    simp only [pow_one]
    exact hK.trans (isBigO_pow_mul_exp_tail hκ N K)
  moderate S C D _ := moderate_tailAlgebra_poly P (expTailDeriv κ P) C D
  nonres α γ₁ γ₀ h := by
    have key : ∀ k, 1 ≤ k → P k ≠ 0 → γ₁ = 0 ∧ α = γ₀ * ((k : ℝ) * κ) := by
      intro k hk hPk
      refine coeff_relation hPk (mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) hκ.ne') ?_
      refine eq_zero_of_eventually_eval ((h k hk).mono fun z hz => ?_)
      simp only [expTailDeriv] at hz
      simpa using hz
    obtain ⟨n, m, hn, hm, hnm, hPn, hPm⟩ := hres
    obtain ⟨hγ₁, hαn⟩ := key n hn hPn
    obtain ⟨-, hαm⟩ := key m hm hPm
    have hγ₀ : γ₀ = 0 := by
      have : γ₀ * κ * ((n : ℝ) - m) = 0 := by linear_combination hαm - hαn
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact h
        · exact absurd h hκ.ne'
      · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hnm
    refine ⟨?_, hγ₁, hγ₀⟩
    rw [hαn, hγ₀, zero_mul]

/-! ### Expansions from an exact identity -/

theorem hasDerivAt_exp_neg_mul (κ z : ℝ) :
    HasDerivAt (fun z => Real.exp (-κ * z)) (-κ * Real.exp (-κ * z)) z := by
  have h := ((hasDerivAt_id' z).const_mul (-κ)).exp
  convert h using 1
  ring

theorem hasDerivAt_exp_neg_mul_pow (κ : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun z => Real.exp (-κ * z) ^ n) (-((n : ℝ) * κ) * Real.exp (-κ * z) ^ n) z := by
  have e : (fun z => Real.exp (-κ * z) ^ n) = fun z => Real.exp ((n : ℝ) * (-κ * z)) := by
    funext z; rw [Real.exp_natCast_mul]
  rw [e, ← Real.exp_natCast_mul]
  have h := (((hasDerivAt_id' z).const_mul (-κ)).const_mul (n : ℝ)).exp
  convert h using 1
  ring

theorem tendsto_exp_neg_mul_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun z => Real.exp (-κ * z)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by linarith : -κ < 0))

/-- `u₀ + z u₁ = O(z)` if `u₀`, `u₁` converge. -/
theorem isBigO_add_mul_of_tendsto {u₀ u₁ : ℝ → ℝ} {L₀ L₁ : ℝ}
    (h₀ : Tendsto u₀ atTop (𝓝 L₀)) (h₁ : Tendsto u₁ atTop (𝓝 L₁)) :
    (fun z => u₀ z + z * u₁ z) =O[atTop] fun z => z ^ 1 := by
  have hone : (fun _ : ℝ => (1 : ℝ)) =O[atTop] fun z : ℝ => z ^ 1 :=
    IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun z hz => by
      rw [pow_one, norm_one, one_mul, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hz)
  have a := h₀.isBigO_one ℝ |>.trans hone
  have b := (isBigO_refl (fun z : ℝ => z ^ 1) atTop).mul (h₁.isBigO_one ℝ)
  refine a.add (b.congr' (Eventually.of_forall fun z => by simp) (Eventually.of_forall
    fun z => by simp))

/-- **(T1) from an exact identity**: if for large `z`
`σ(z) = A z + B + ∑_{n=1}^N P_n(z) E^n + E^{N+1} (h₀(E) + z h₁(E))`, `E = e^{-κz}`, with `h₀`,
`h₁` analytic at `0`, then the expansions of `σ` and of `σ'` (with the coefficients
`P_n' - nκ P_n`) hold with remainders `O(z E^{N+1})`. -/
theorem polyExp_expansions {σ : ℝ → ℝ} {A B κ : ℝ} (hκ : 0 < κ) (P : ℕ → ℝ[X]) (N : ℕ)
    {h₀ h₁ : ℝ → ℝ} (hh₀ : AnalyticAt ℝ h₀ 0) (hh₁ : AnalyticAt ℝ h₁ 0) (z₀ : ℝ)
    (hrep : ∀ z, z₀ < z → σ z = A * z + B +
      ∑ n ∈ Finset.Icc 1 N, (P n).eval z * Real.exp (-κ * z) ^ n +
      Real.exp (-κ * z) ^ (N + 1) * (h₀ (Real.exp (-κ * z)) + z * h₁ (Real.exp (-κ * z)))) :
    (fun z => σ z - (A * z + B +
        ∑ n ∈ Finset.Icc 1 N, (P n).eval z * Real.exp (-κ * z) ^ n)) =O[atTop]
      (fun z => z ^ 1 * Real.exp (-κ * z) ^ (N + 1)) ∧
    (fun z => deriv σ z - (A +
        ∑ n ∈ Finset.Icc 1 N, (expTailDeriv κ P n).eval z * Real.exp (-κ * z) ^ n)) =O[atTop]
      (fun z => z ^ 1 * Real.exp (-κ * z) ^ (N + 1)) := by
  set E : ℝ → ℝ := fun z => Real.exp (-κ * z) with hE_def
  have hE : Tendsto E atTop (𝓝 0) := tendsto_exp_neg_mul_atTop hκ
  have hc : ∀ {h : ℝ → ℝ}, AnalyticAt ℝ h 0 → Tendsto (fun z => h (E z)) atTop (𝓝 (h 0)) :=
    fun hh => hh.continuousAt.tendsto.comp hE
  have hcd : ∀ {h : ℝ → ℝ}, AnalyticAt ℝ h 0 →
      Tendsto (fun z => deriv h (E z)) atTop (𝓝 (deriv h 0)) :=
    fun hh => hh.deriv.continuousAt.tendsto.comp hE
  have hEc : Tendsto E atTop (𝓝 (E 0 * 0)) := by simpa using hE
  -- a remainder of the form `E^{N+1} (u₀ + z u₁)`
  have rem : ∀ {u₀ u₁ : ℝ → ℝ} {L₀ L₁ : ℝ} {F : ℝ → ℝ}, Tendsto u₀ atTop (𝓝 L₀) →
      Tendsto u₁ atTop (𝓝 L₁) →
      (∀ᶠ z in atTop, F z = E z ^ (N + 1) * (u₀ z + z * u₁ z)) →
      F =O[atTop] fun z => z ^ 1 * E z ^ (N + 1) := by
    intro u₀ u₁ L₀ L₁ F h₀ h₁ hF
    have := (isBigO_refl (fun z => E z ^ (N + 1)) atTop).mul (isBigO_add_mul_of_tendsto h₀ h₁)
    exact this.congr' (hF.mono fun z hz => hz.symm) (Eventually.of_forall fun z => mul_comm _ _)
  constructor
  · refine rem (hc hh₀) (hc hh₁) ?_
    filter_upwards [eventually_gt_atTop z₀] with z hz
    rw [hrep z hz]
    ring
  · have ha₀ := hE.eventually hh₀.eventually_analyticAt
    have ha₁ := hE.eventually hh₁.eventually_analyticAt
    refine rem (u₀ := fun z => -(((N : ℝ) + 1) * κ) * h₀ (E z) + deriv h₀ (E z) * (-κ * E z)
        + h₁ (E z)) (u₁ := fun z => -(((N : ℝ) + 1) * κ) * h₁ (E z) +
          deriv h₁ (E z) * (-κ * E z))
      (L₀ := -(((N : ℝ) + 1) * κ) * h₀ 0 + deriv h₀ 0 * (-κ * 0) + h₁ 0)
      (L₁ := -(((N : ℝ) + 1) * κ) * h₁ 0 + deriv h₁ 0 * (-κ * 0))
      (((hc hh₀).const_mul _).add ((hcd hh₀).mul (hE.const_mul _)) |>.add (hc hh₁))
      (((hc hh₁).const_mul _).add ((hcd hh₁).mul (hE.const_mul _))) ?_
    filter_upwards [eventually_gt_atTop z₀, ha₀, ha₁] with z hz hz₀ hz₁
    -- the derivative of the right-hand side
    have hEd := hasDerivAt_exp_neg_mul κ z
    have hF : HasDerivAt (fun z => A * z + B +
        ∑ n ∈ Finset.Icc 1 N, (P n).eval z * Real.exp (-κ * z) ^ n +
        Real.exp (-κ * z) ^ (N + 1) * (h₀ (Real.exp (-κ * z)) + z * h₁ (Real.exp (-κ * z))))
        (A + ∑ n ∈ Finset.Icc 1 N, ((derivative (P n)).eval z * E z ^ n +
            (P n).eval z * (-((n : ℝ) * κ) * E z ^ n)) +
          (-(((N + 1 : ℕ) : ℝ) * κ) * E z ^ (N + 1) * (h₀ (E z) + z * h₁ (E z)) +
            E z ^ (N + 1) * (deriv h₀ (E z) * (-κ * E z) +
              (1 * h₁ (E z) + z * (deriv h₁ (E z) * (-κ * E z)))))) z := by
      have hlin : HasDerivAt (fun z => A * z + B) A z := by
        simpa using ((hasDerivAt_id' z).const_mul A).add_const B
      have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 N) (A := fun n z =>
        (P n).eval z * Real.exp (-κ * z) ^ n) fun n _ =>
          (Polynomial.hasDerivAt (P n) z).mul (hasDerivAt_exp_neg_mul_pow κ n z)
      have hg₀ := hz₀.differentiableAt.hasDerivAt.comp z hEd
      have hg₁ := hz₁.differentiableAt.hasDerivAt.comp z hEd
      have hrest := (hasDerivAt_exp_neg_mul_pow κ (N + 1) z).mul
        (hg₀.add ((hasDerivAt_id' z).mul hg₁))
      exact (hlin.add hsum).add hrest
    rw [Filter.EventuallyEq.deriv_eq (f := fun z => A * z + B +
        ∑ n ∈ Finset.Icc 1 N, (P n).eval z * Real.exp (-κ * z) ^ n +
        Real.exp (-κ * z) ^ (N + 1) * (h₀ (Real.exp (-κ * z)) + z * h₁ (Real.exp (-κ * z))))
        ((eventually_gt_nhds hz).mono fun y hy => hrep y hy), hF.deriv]
    have hsum : ∑ n ∈ Finset.Icc 1 N, ((derivative (P n)).eval z * E z ^ n +
        (P n).eval z * (-((n : ℝ) * κ) * E z ^ n)) =
        ∑ n ∈ Finset.Icc 1 N, (expTailDeriv κ P n).eval z * Real.exp (-κ * z) ^ n :=
      Finset.sum_congr rfl fun n _ => by simp only [expTailDeriv, eval_sub, eval_mul, eval_C, E]; ring
    rw [← hsum]
    push_cast
    ring

end DeepKernel

end ConservationLaws
