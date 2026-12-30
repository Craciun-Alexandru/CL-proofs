/-
**Lemma `app-s-lem:mills`** (sections/appendix/c-no-laws.tex), in the weak form needed for
(T2): for `C_ν > 0`, every element of `ℝ[x, R(C_1 x + D_1), …, R(C_S x + D_S)]` vanishes near
`+∞` or is bounded above and below by powers of `x` there (`millsModerate_holds`). Hence GELU
has a regular tail (`hasRegularTail_gelu_holds`, Corollary `app-s-cor:list`).

Proof (the paper's, rearranged):
1. Every element `c` has the form `c(x) = P(x) + 𝓛G(x)` for large `x`, with `P ∈ ℂ[x]` and `G`
   in the class `StripExp` (`hasLapRep_of_mem`): the generators are `x` and
   `R(C x + D) = 𝓛g` (`ofReal_millsR_eq_lapC`); sums are clear; products use
   `𝓛G₁ 𝓛G₂ = 𝓛(G₁ ⋆ G₂)` and `x 𝓛G = G(0) + 𝓛G'` (`poly_mul_lapC`).
2. Taking real parts, `c = P_r + 𝓛H` with `P_r ∈ ℝ[x]` and `H = Re G|_ℝ` real-analytic with an
   exponential bound. By `Real.laplace_dichotomy_of_analyticAt`, either `H = 0`, so `c = P_r`
   is a polynomial, or `x^{n+1} 𝓛H(x) → a ≠ 0`; in the second case `c ~ a x^{-n-1}` if
   `P_r = 0`, and `c = P_r + o(1)` otherwise. In each case `c` is power-tame.

The paper concludes with Watson's full asymptotic series and the identity theorem; here only
the leading term `H(s) = s^n h(s)`, `h(0) ≠ 0`, of a nonzero analytic `H` is used, which is the
same argument in its minimal form.
-/
import ConservationLaws.DeepKernel.Tail.MillsLaplace
import ConservationLaws.DeepKernel.Tail.Gelu
import ConservationLaws.ForMathlib.Watson
import ConservationLaws.ForMathlib.PolyPowTame
import Mathlib.Topology.Algebra.Order.Polynomial

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Set MeasureTheory Polynomial Asymptotics
open scoped Topology

/-! ### Step 1: the Laplace representation -/

/-- `c(x) = P(x) + 𝓛G(x)` for all large `x`, with `P ∈ ℂ[x]` and `G ∈ StripExp`. -/
def HasLapRep (c : ℝ → ℝ) : Prop :=
  ∃ (P : ℂ[X]) (G : ℂ → ℂ), StripExp G ∧
    ∀ᶠ x : ℝ in atTop, (c x : ℂ) = P.eval (x : ℂ) + lapC G x

/-- **`P(x) 𝓛G(x) = Q(x) + 𝓛G'(x)`**, from `x 𝓛G = G(0) + 𝓛G'`. -/
theorem poly_mul_lapC (P : ℂ[X]) : ∀ G : ℂ → ℂ, StripExp G →
    ∃ (Q : ℂ[X]) (G' : ℂ → ℂ), StripExp G' ∧
      ∀ᶠ x : ℝ in atTop, P.eval (x : ℂ) * lapC G x = Q.eval (x : ℂ) + lapC G' x := by
  refine Polynomial.induction_on P (fun a G hG => ?_) (fun p q hp hq G hG => ?_)
    (fun n a ih G hG => ?_)
  · exact ⟨0, fun w => a * G w, hG.const_mul a,
      Eventually.of_forall fun x => by simp [lapC_const_mul]⟩
  · obtain ⟨Q₁, G₁, h₁, e₁⟩ := hp G hG
    obtain ⟨Q₂, G₂, h₂, e₂⟩ := hq G hG
    refine ⟨Q₁ + Q₂, G₁ + G₂, h₁.add h₂, ?_⟩
    filter_upwards [e₁, e₂, lapC_add h₁ h₂] with x h1 h2 h3
    rw [eval_add, add_mul, h1, h2, h3, eval_add]
    ring
  · obtain ⟨Q, G', h', e⟩ := ih G hG
    refine ⟨X * Q + C (G' 0), deriv G', h'.deriv, ?_⟩
    filter_upwards [e, ofReal_mul_lapC h'] with x h1 h2
    have : eval (x : ℂ) (C a * X ^ (n + 1)) = x * eval (x : ℂ) (C a * X ^ n) := by
      simp only [eval_mul, eval_C, eval_pow, eval_X, pow_succ]
      ring
    rw [this, mul_assoc, h1, mul_add, h2, eval_add, eval_mul, eval_X, eval_C]
    ring

theorem HasLapRep.add {c₁ c₂ : ℝ → ℝ} (h₁ : HasLapRep c₁) (h₂ : HasLapRep c₂) :
    HasLapRep (c₁ + c₂) := by
  obtain ⟨P₁, G₁, hG₁, e₁⟩ := h₁
  obtain ⟨P₂, G₂, hG₂, e₂⟩ := h₂
  refine ⟨P₁ + P₂, G₁ + G₂, hG₁.add hG₂, ?_⟩
  filter_upwards [e₁, e₂, lapC_add hG₁ hG₂] with x h1 h2 h3
  rw [Pi.add_apply, Complex.ofReal_add, h1, h2, h3, eval_add]
  ring

theorem HasLapRep.mul {c₁ c₂ : ℝ → ℝ} (h₁ : HasLapRep c₁) (h₂ : HasLapRep c₂) :
    HasLapRep (c₁ * c₂) := by
  obtain ⟨P₁, G₁, hG₁, e₁⟩ := h₁
  obtain ⟨P₂, G₂, hG₂, e₂⟩ := h₂
  obtain ⟨Q₁, H₁, hH₁, f₁⟩ := poly_mul_lapC P₁ _ hG₂
  obtain ⟨Q₂, H₂, hH₂, f₂⟩ := poly_mul_lapC P₂ _ hG₁
  have hc := hG₁.conv hG₂
  refine ⟨P₁ * P₂ + Q₁ + Q₂, H₁ + H₂ + conv G₁ G₂, (hH₁.add hH₂).add hc, ?_⟩
  filter_upwards [e₁, e₂, f₁, f₂, lapC_mul_lapC hG₁ hG₂, lapC_add (hH₁.add hH₂) hc,
    lapC_add hH₁ hH₂] with x h1 h2 g1 g2 g3 a1 a2
  rw [Pi.mul_apply, Complex.ofReal_mul, h1, h2, a1, a2, eval_add, eval_add, eval_mul]
  linear_combination g1 + g2 + g3

theorem hasLapRep_algebraMap (r : ℝ) : HasLapRep (algebraMap ℝ (ℝ → ℝ) r) :=
  ⟨C (r : ℂ), 0, StripExp.zero, Eventually.of_forall fun x => by simp [lapC_zero]⟩

theorem hasLapRep_id : HasLapRep fun x => x :=
  ⟨X, 0, StripExp.zero, Eventually.of_forall fun x => by simp [lapC_zero]⟩

theorem hasLapRep_millsR {C : ℝ} (hC : 0 < C) (D : ℝ) :
    HasLapRep fun x => millsR (C * x + D) :=
  ⟨0, millsKernel C D, stripExp_millsKernel hC D,
    Eventually.of_forall fun x => by rw [ofReal_millsR_eq_lapC hC, eval_zero, zero_add]⟩

/-- **Every element of `ℝ[x, R(C_1 x + D_1), …]` has a Laplace representation** (`C_ν > 0`). -/
theorem hasLapRep_of_mem {S : ℕ} {C D : Fin S → ℝ} (hC : ∀ ν, 0 < C ν) {c : ℝ → ℝ}
    (hc : c ∈ millsAlgebra C D) : HasLapRep c := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨ν, rfl⟩
    · exact hasLapRep_id
    · exact hasLapRep_millsR (hC ν) (D ν)
  | algebraMap r => exact hasLapRep_algebraMap r
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-! ### Step 2: power-tameness -/

theorem isPowTame_congr {f g : ℝ → ℝ} (h : IsPowTame atTop (fun x => x) f) (hfg : f =ᶠ[atTop] g) :
    IsPowTame atTop (fun x => x) g := by
  rcases h with h | ⟨K, hK⟩
  · exact Or.inl (hfg.symm.trans h)
  · exact Or.inr ⟨K, (hK.and hfg).mono fun x hx => by rw [← hx.2]; exact hx.1⟩

/-- If `x^m f(x) → a ≠ 0`, then `f` is power-tame. -/
theorem isPowTame_of_tendsto_pow_mul {f : ℝ → ℝ} {m : ℕ} {a : ℝ} (ha : a ≠ 0)
    (h : Tendsto (fun x => x ^ m * f x) atTop (𝓝 a)) : IsPowTame atTop (fun x => x) f := by
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hn := (continuous_abs.tendsto a).comp h
  refine Or.inr ⟨m + 1, ?_⟩
  filter_upwards [hn.eventually (lt_mem_nhds (half_lt_self ha0)),
    hn.eventually (gt_mem_nhds (show |a| < 2 * |a| by linarith)),
    eventually_ge_atTop (max 1 (max (2 / |a|) (2 * |a|)))] with x h1 h2 hx
  simp only [Function.comp, abs_mul] at h1 h2
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hx2 : 2 / |a| ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : 2 * |a| ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxm : 0 < x ^ m := pow_pos hx0 m
  rw [abs_of_pos hxm] at h1 h2
  have hxm1 : 1 ≤ x ^ m := one_le_pow₀ hx1
  constructor
  · rw [pow_succ, mul_inv]
    have hi : x⁻¹ ≤ |a| / 2 := by
      rw [inv_le_comm₀ hx0 (by positivity), inv_div]; exact hx2
    calc (x ^ m)⁻¹ * x⁻¹ ≤ (x ^ m)⁻¹ * (|a| / 2) :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ (x ^ m)⁻¹ * (x ^ m * |f x|) := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = |f x| := by field_simp
  · calc |f x| ≤ x ^ m * |f x| := le_mul_of_one_le_left (abs_nonneg _) hxm1
      _ ≤ 2 * |a| := h2.le
      _ ≤ x := hx3
      _ ≤ x ^ (m + 1) := by
          calc x = x ^ 1 := (pow_one x).symm
            _ ≤ x ^ (m + 1) := pow_le_pow_right₀ hx1 (by omega)

/-- A nonzero real polynomial is eventually at least `δ > 0` in absolute value. -/
theorem exists_pos_le_abs_eval {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ δ > 0, ∀ᶠ x : ℝ in atTop, δ ≤ |p.eval x| := by
  by_cases hd : 0 < p.degree
  · exact ⟨1, one_pos, (p.abs_tendsto_atTop hd).eventually_ge_atTop 1⟩
  · rw [not_lt] at hd
    rw [eq_C_of_degree_le_zero hd] at hp ⊢
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h, C_0])
    exact ⟨|p.coeff 0|, abs_pos.mpr hc, Eventually.of_forall fun x => by simp⟩

/-- A real polynomial is eventually bounded by a power of `x`. -/
theorem exists_abs_eval_le_pow (p : ℝ[X]) : ∃ K : ℕ, ∀ᶠ x : ℝ in atTop, |p.eval x| ≤ x ^ K := by
  rcases p.isPowTame_eval with h | ⟨K, hK⟩
  · exact ⟨0, h.mono fun x hx => by simp only at hx; rw [hx]; simp⟩
  · exact ⟨K, hK.mono fun x hx => hx.2⟩

/-- `p + g` with `p ≠ 0` a polynomial and `g → 0` is power-tame. -/
theorem isPowTame_poly_add {p : ℝ[X]} (hp : p ≠ 0) {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) :
    IsPowTame atTop (fun x => x) fun x => p.eval x + g x := by
  obtain ⟨δ, hδ, hpδ⟩ := exists_pos_le_abs_eval hp
  obtain ⟨K, hK⟩ := exists_abs_eval_le_pow p
  have hg' := (continuous_abs.tendsto 0).comp hg
  rw [abs_zero] at hg'
  refine Or.inr ⟨K + 1, ?_⟩
  filter_upwards [hpδ, hK, hg'.eventually (gt_mem_nhds (half_pos hδ)),
    hg'.eventually (gt_mem_nhds one_pos), eventually_ge_atTop (max 2 (2 / δ))]
    with x h1 h2 h3 h4 hx
  simp only [Function.comp] at h3 h4
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxd : 2 / δ ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hxK : 1 ≤ x ^ K := one_le_pow₀ (by linarith)
  constructor
  · have hlow : δ / 2 ≤ |p.eval x + g x| := by
      have := abs_sub_abs_le_abs_sub (p.eval x) (-g x)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    have hi : x⁻¹ ≤ δ / 2 := by
      rw [inv_le_comm₀ hx0 (by positivity), inv_div]; exact hxd
    calc (x ^ (K + 1))⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 (by
          calc x = x ^ 1 := (pow_one x).symm
            _ ≤ x ^ (K + 1) := pow_le_pow_right₀ (by linarith) (by omega))
      _ ≤ δ / 2 := hi
      _ ≤ _ := hlow
  · calc |p.eval x + g x| ≤ |p.eval x| + |g x| := abs_add_le _ _
      _ ≤ x ^ K + x ^ K := by linarith
      _ ≤ x ^ (K + 1) := by rw [pow_succ]; nlinarith

/-- The real part of `P(x)` for real `x` is a real polynomial in `x`. -/
noncomputable def rePoly (P : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i).re * X ^ i

theorem eval_rePoly (P : ℂ[X]) (x : ℝ) : (rePoly P).eval x = (P.eval (x : ℂ)).re := by
  rw [rePoly, eval_finsetSum, eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- **A function with a Laplace representation is power-tame.** -/
theorem isPowTame_of_hasLapRep {c : ℝ → ℝ} (h : HasLapRep c) : IsPowTame atTop (fun x => x) c := by
  obtain ⟨P, G, hG, hrep⟩ := h
  obtain ⟨M, b, hb⟩ := hG.real_bound
  set H : ℝ → ℝ := fun s => (G s).re with hHdef
  have hHan : ∀ s, AnalyticAt ℝ H s := fun s =>
    (Complex.reCLM.analyticAt _).comp
      (((hG.diff.analyticAt (s : ℂ)).restrictScalars (𝕜 := ℝ)).comp
        (Complex.ofRealCLM.analyticAt s))
  have hHb : ∀ s ∈ Ioi (0 : ℝ), ‖H s‖ ≤ M * Real.exp (b * s) := fun s hs =>
    (by simpa [hHdef] using Complex.abs_re_le_norm (G s) : ‖H s‖ ≤ ‖G s‖).trans (hb s hs)
  -- `c = P_r + 𝓛H` near `+∞`
  have hc : c =ᶠ[atTop] fun x => (rePoly P).eval x + Real.laplace H x := by
    filter_upwards [hrep, eventually_gt_atTop b] with x hx hxb
    have hre : (lapC G x).re = Real.laplace H x := by
      rw [lapC, Real.laplace, Real.laplace, ← RCLike.re_to_complex,
        ← integral_re (Real.integrableOn_exp_smul hG.aestronglyMeasurable hb hxb)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      simp only [hHdef, Complex.real_smul, RCLike.re_to_complex, Complex.re_ofReal_mul,
        smul_eq_mul]
    have := congrArg Complex.re hx
    rw [Complex.ofReal_re, Complex.add_re, hre] at this
    rw [this, eval_rePoly]
  refine isPowTame_congr ?_ hc.symm
  rcases Real.laplace_dichotomy_of_analyticAt hHan hHb with hH0 | ⟨n, a, ha, hT⟩
  · have hL : ∀ x, Real.laplace H x = 0 := fun x => by simp [Real.laplace, hH0]
    simp only [hL, add_zero]
    exact (rePoly P).isPowTame_eval
  · simp only [smul_eq_mul] at hT
    by_cases hP : rePoly P = 0
    · simp only [hP, eval_zero, zero_add]
      exact isPowTame_of_tendsto_pow_mul ha hT
    · refine isPowTame_poly_add hP ?_
      have h0 : Tendsto (fun x : ℝ => (x ^ (n + 1))⁻¹ * (x ^ (n + 1) * Real.laplace H x)) atTop
          (𝓝 (0 * a)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero n))).mul hT
      rw [zero_mul] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx.ne'), one_mul]

/-- **Lemma `app-s-lem:mills`, weak form (the named hypothesis `MillsModerate`), proved**: for
`C_ν > 0`, every element of `ℝ[x, R(C_1 x + D_1), …, R(C_S x + D_S)]` vanishes near `+∞` or is
bounded above and below by powers of `x` there. -/
theorem millsModerate_holds : MillsModerate := fun _ _ _ hC _ hc =>
  isPowTame_of_hasLapRep (hasLapRep_of_mem hC hc)

/-- **GELU has a regular tail** (Corollary `app-s-cor:list`, paragraph "GELU"), unconditionally. -/
theorem hasRegularTail_gelu_holds : HasRegularTail ConservationLaws.Dilation.gelu :=
  hasRegularTail_gelu millsModerate_holds

end DeepKernel

end ConservationLaws
