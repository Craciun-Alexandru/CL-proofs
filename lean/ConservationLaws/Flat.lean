/-
Functions all of whose iterated derivatives along a spanning family of vector fields vanish
at a point.
Paper: proof of Lemma `app-m-lem:transl` (sections/appendix/e-monomial-proof.tex): "We show by
induction on `n` that all partial derivatives of order `n` of `φ` vanish at `v_*` … A polynomial
all of whose derivatives of positive order vanish at a point is constant."

The paper argues with the derivatives `D^n φ(v_*)`. Here the same induction is done with the
order of vanishing, which needs first derivatives only: a function `ψ` is *flat of order `n`*
at `v_*` if `ψ(v) = O(‖v - v_*‖^n)` for `v → v_*`.

* `isBigO_pow_succ_of_fderiv`: if `ψ(v_*) = 0` and `P ψ = O(‖v - v_*‖^n)` for all fields `P` of
  a family whose values at `v_*` span the space, then `ψ = O(‖v - v_*‖^(n+1))`.
* `flat_of_closed`: if a set `Ψ` of functions vanishing at `v_*` is closed under the
  derivations `ψ ↦ P ψ`, then all its elements are flat of every order at `v_*`.
* `eq_const_of_flat`: a real-analytic function `φ` on the whole space for which `φ - φ(v_*)` is
  flat of every order at `v_*` is constant.
* `eq_const_of_closed`: the combination which is used for Lemma `app-m-lem:transl`.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff
open Set Filter Asymptotics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **One step of the induction in the proof of Lemma `app-m-lem:transl`.** Let the values at
`vs` of the vector fields in `Flds` span the space, and let `ψ` be differentiable with
`ψ(vs) = 0`. If `P ψ = O(‖v - vs‖^n)` for all `P ∈ Flds`, then `ψ = O(‖v - vs‖^(n+1))`. -/
theorem isBigO_pow_succ_of_fderiv {Flds : Set (V → V)} {vs : V}
    (hFlds : ∀ P ∈ Flds, ContinuousAt P vs)
    (hspan : Submodule.span ℝ {w | ∃ P ∈ Flds, P vs = w} = ⊤) {ψ : V → ℝ}
    (hψ : Differentiable ℝ ψ) (h0 : ψ vs = 0) {n : ℕ}
    (h : ∀ P ∈ Flds, (fun v => fderiv ℝ ψ v (P v)) =O[𝓝 vs] fun v => ‖v - vs‖ ^ n) :
    ψ =O[𝓝 vs] fun v => ‖v - vs‖ ^ (n + 1) := by
  classical
  -- a basis among the values at `vs`
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ {w | ∃ P ∈ Flds, P vs = w}
  have hfin : b.Finite := hbli.setFinite
  have : Fintype b := hfin.fintype
  have hb_top : ⊤ ≤ Submodule.span ℝ (range (Subtype.val : b → V)) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let bas : Module.Basis b ℝ V := Module.Basis.mk hbli hb_top
  have hbas : ∀ j : b, bas j = (j : V) := fun j => by simp [bas]
  choose Ps hPs hPsv using fun w : b => hbsub w.2
  let c : b → (V →L[ℝ] ℝ) := fun j => LinearMap.toContinuousLinearMap (bas.coord j)
  have hrepr : ∀ w : V, w = ∑ j : b, c j w • Ps j vs := by
    intro w
    conv_lhs => rw [← bas.sum_repr w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hPsv j, hbas j]
    rfl
  -- the two sums
  set S : V → ℝ := fun v => ∑ j : b, ‖c j‖ * ‖fderiv ℝ ψ v (Ps j v)‖ with hS
  set T : V → ℝ := fun v => ∑ j : b, ‖c j‖ * ‖Ps j vs - Ps j v‖ with hT
  have hTcont : ContinuousAt T vs := by
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (continuousAt_const.mul (continuousAt_const.sub (hFlds _ (hPs j))).norm)
  have hT0 : T vs = 0 := by simp [hT]
  have hTsmall : ∀ᶠ v in 𝓝 vs, T v ≤ 1 / 2 := by
    have : ∀ᶠ v in 𝓝 vs, T v < 1 / 2 :=
      hTcont.eventually (gt_mem_nhds (by rw [hT0]; norm_num))
    exact this.mono fun v hv => hv.le
  have hSO : S =O[𝓝 vs] fun v => ‖v - vs‖ ^ n := by
    refine IsBigO.fun_sum fun j _ => ?_
    exact ((h _ (hPs j)).norm_left).const_mul_left _
  obtain ⟨C, hCpos, hC⟩ := hSO.exists_pos
  have hCb := hC.bound
  -- the bound on the derivative
  have hD : ∀ᶠ v in 𝓝 vs, ‖fderiv ℝ ψ v‖ ≤ 2 * C * ‖v - vs‖ ^ n := by
    filter_upwards [hTsmall, hCb] with v hTv hSv
    have hSnn : 0 ≤ S v := Finset.sum_nonneg fun j _ => by positivity
    have hSv' : S v ≤ C * ‖v - vs‖ ^ n := by
      have := hSv
      rwa [Real.norm_of_nonneg hSnn, norm_pow, norm_norm] at this
    have hle : ‖fderiv ℝ ψ v‖ ≤ S v + ‖fderiv ℝ ψ v‖ * T v := by
      refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun w => ?_
      · have hTnn : 0 ≤ T v := Finset.sum_nonneg fun j _ => by positivity
        positivity
      · have e : fderiv ℝ ψ v w = ∑ j : b, c j w * (fderiv ℝ ψ v (Ps j v)
            + fderiv ℝ ψ v (Ps j vs - Ps j v)) := by
          conv_lhs => rw [hrepr w]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, ← map_add]
          congr 2
          abel
        rw [e]
        refine (norm_sum_le _ _).trans ?_
        rw [add_mul, hS, hT, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 : ‖c j w‖ ≤ ‖c j‖ * ‖w‖ := (c j).le_opNorm w
        have h2 : ‖fderiv ℝ ψ v (Ps j v) + fderiv ℝ ψ v (Ps j vs - Ps j v)‖
            ≤ ‖fderiv ℝ ψ v (Ps j v)‖ + ‖fderiv ℝ ψ v‖ * ‖Ps j vs - Ps j v‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl ((fderiv ℝ ψ v).le_opNorm _))
        calc ‖c j w‖ * ‖fderiv ℝ ψ v (Ps j v) + fderiv ℝ ψ v (Ps j vs - Ps j v)‖
            ≤ (‖c j‖ * ‖w‖) * (‖fderiv ℝ ψ v (Ps j v)‖
                + ‖fderiv ℝ ψ v‖ * ‖Ps j vs - Ps j v‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ‖c j‖ * ‖fderiv ℝ ψ v (Ps j v)‖ * ‖w‖
                + ‖fderiv ℝ ψ v‖ * (‖c j‖ * ‖Ps j vs - Ps j v‖) * ‖w‖ := by ring
    have hnn : 0 ≤ ‖fderiv ℝ ψ v‖ := norm_nonneg _
    nlinarith
  -- the mean value inequality on small balls
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hD
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [Metric.ball_mem_nhds vs hρ] with v hv
  have hv' : dist v vs < ρ := hv
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ)
    (s := Metric.closedBall vs ‖v - vs‖) (C := 2 * C * ‖v - vs‖ ^ n) (x := vs) (y := v)
    (fun x _ => hψ x) (fun x hx => ?_) (convex_closedBall vs _)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  · rw [h0, sub_zero] at hmv
    rw [norm_pow, norm_norm, pow_succ]
    calc ‖ψ v‖ ≤ 2 * C * ‖v - vs‖ ^ n * ‖v - vs‖ := hmv
      _ = 2 * C * (‖v - vs‖ ^ n * ‖v - vs‖) := by ring
  · have hx' : dist x vs ≤ ‖v - vs‖ := hx
    have hxρ : dist x vs < ρ := lt_of_le_of_lt hx' (by rwa [dist_eq_norm] at hv')
    refine (hball hxρ).trans ?_
    have : ‖x - vs‖ ^ n ≤ ‖v - vs‖ ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) (by rwa [dist_eq_norm] at hx') n
    have h2C : 0 ≤ 2 * C := by positivity
    exact mul_le_mul_of_nonneg_left this h2C

/-- **Flatness of every order** (proof of Lemma `app-m-lem:transl`). Let the values at `vs` of
the continuous vector fields in `Flds` span the space. Let `Ψ` be a set of differentiable
functions which vanish at `vs` and which is closed under `ψ ↦ P ψ = Dψ · P` for `P ∈ Flds`. Then
every `ψ ∈ Ψ` satisfies `ψ(v) = O(‖v - vs‖^n)` for every `n`. -/
theorem flat_of_closed {Flds : Set (V → V)} {vs : V} (hFlds : ∀ P ∈ Flds, ContinuousAt P vs)
    (hspan : Submodule.span ℝ {w | ∃ P ∈ Flds, P vs = w} = ⊤) {Ψ : Set (V → ℝ)}
    (hΨ : ∀ ψ ∈ Ψ, Differentiable ℝ ψ)
    (hcl : ∀ ψ ∈ Ψ, ∀ P ∈ Flds, (fun v => fderiv ℝ ψ v (P v)) ∈ Ψ)
    (h0 : ∀ ψ ∈ Ψ, ψ vs = 0) (n : ℕ) :
    ∀ ψ ∈ Ψ, ψ =O[𝓝 vs] fun v => ‖v - vs‖ ^ n := by
  induction n with
  | zero =>
    intro ψ hψ
    simp only [pow_zero]
    exact ((hΨ ψ hψ).continuous.continuousAt (x := vs)).isBigO_one ℝ
  | succ n ih =>
    intro ψ hψ
    exact isBigO_pow_succ_of_fderiv hFlds hspan (hΨ ψ hψ) (h0 ψ hψ)
      fun P hP => ih _ (hcl ψ hψ P hP)

omit [FiniteDimensional ℝ V] in
/-- A real-analytic function of one variable which is `O(|s|^n)` at `0` for every `n` vanishes
near `0`. -/
theorem eventually_eq_zero_of_flat {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hflat : ∀ n : ℕ, g =O[𝓝 0] fun s : ℝ => |s| ^ n) : ∀ᶠ s in 𝓝 (0 : ℝ), g s = 0 := by
  by_contra hne
  obtain ⟨n, g', hg'an, hg'0, hgg'⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne
  obtain ⟨C, hCpos, hC⟩ := (hflat (n + 1)).exists_pos
  have hb := hC.bound
  -- `|g' s| ≤ C |s|` for small `s ≠ 0`
  have hle : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖g' s‖ ≤ C * |s| := by
    filter_upwards [nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hgg', self_mem_nhdsWithin]
      with s hs hgs hs0
    have hs0' : s ≠ 0 := hs0
    have hpos : 0 < |s| ^ n := pow_pos (abs_pos.mpr hs0') n
    rw [hgs, sub_zero, smul_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs, norm_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, pow_succ] at hs
    have : |s| ^ n * ‖g' s‖ ≤ |s| ^ n * (C * |s|) := by
      calc |s| ^ n * ‖g' s‖ = |s| ^ n * |g' s| := by rw [Real.norm_eq_abs]
        _ ≤ C * (|s| ^ n * |s|) := hs
        _ = |s| ^ n * (C * |s|) := by ring
    exact le_of_mul_le_mul_left this hpos
  have ht1 : Tendsto (fun s => ‖g' s‖) (𝓝[≠] (0 : ℝ)) (𝓝 ‖g' 0‖) :=
    (hg'an.continuousAt.norm).tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun s : ℝ => C * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C * |s|) (𝓝 (0 : ℝ)) (𝓝 (C * |(0 : ℝ)|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simp only [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have : ‖g' 0‖ ≤ 0 := le_of_tendsto_of_tendsto ht1 ht2 hle
  exact hg'0 (norm_le_zero_iff.mp this)

omit [FiniteDimensional ℝ V] in
/-- **A real-analytic function which is flat of every order at a point is constant** (last
sentence of the proof of Lemma `app-m-lem:transl`, for analytic functions instead of
polynomials). -/
theorem eq_const_of_flat {φ : V → ℝ} (hφ : AnalyticOnNhd ℝ φ univ) {vs : V}
    (hflat : ∀ n : ℕ, (fun v => φ v - φ vs) =O[𝓝 vs] fun v => ‖v - vs‖ ^ n) (v : V) :
    φ v = φ vs := by
  set u : V := v - vs with hu
  set line : ℝ → V := fun s => vs + s • u with hline
  set g : ℝ → ℝ := fun s => φ (line s) - φ vs with hg
  have hline_an : AnalyticOnNhd ℝ line univ := fun s _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hg_an : AnalyticOnNhd ℝ g univ := fun s _ =>
    ((hφ (line s) (mem_univ _)).comp (hline_an s (mem_univ s))).sub analyticAt_const
  have hline0 : line 0 = vs := by simp [hline]
  have htend : Tendsto line (𝓝 0) (𝓝 vs) := by
    have := (hline_an 0 (mem_univ 0)).continuousAt.tendsto
    rwa [hline0] at this
  have hgflat : ∀ n : ℕ, g =O[𝓝 0] fun s : ℝ => |s| ^ n := by
    intro n
    have h1 := (hflat n).comp_tendsto htend
    have h2 : ((fun v => ‖v - vs‖ ^ n) ∘ line) =O[𝓝 (0 : ℝ)] fun s : ℝ => |s| ^ n := by
      refine IsBigO.of_bound (‖u‖ ^ n) (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, hline, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        mul_pow, norm_pow, abs_abs]
      rw [abs_mul, abs_pow, abs_abs, abs_pow, abs_norm]
      exact le_of_eq (mul_comm _ _)
    exact h1.trans h2
  have hev := eventually_eq_zero_of_flat (hg_an 0 (mem_univ 0)) hgflat
  have hzero := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ (0 : ℝ)) hev (mem_univ (1 : ℝ))
  have : φ (vs + (1 : ℝ) • u) - φ vs = 0 := hzero
  rw [one_smul, hu, add_sub_cancel] at this
  exact sub_eq_zero.mp this

/-- **The analytic core of Lemma `app-m-lem:transl`.** Let the values at `vs` of the continuous
vector fields in `Flds` span the space, and let `Ψ` be a set of differentiable functions which
vanish at `vs` and which is closed under `ψ ↦ P ψ` for `P ∈ Flds`. If `φ` is real-analytic and
`P φ ∈ Ψ` for all `P ∈ Flds`, then `φ` is constant.

In the paper: all functions `P_n ⋯ P_1 φ` with `n ≥ 1` vanish at `v_*`, hence all derivatives
of positive order of `φ` vanish at `v_*`, hence the polynomial `φ` is constant. -/
theorem eq_const_of_closed {Flds : Set (V → V)} {vs : V} (hFlds : ∀ P ∈ Flds, ContinuousAt P vs)
    (hspan : Submodule.span ℝ {w | ∃ P ∈ Flds, P vs = w} = ⊤) {Ψ : Set (V → ℝ)}
    (hΨ : ∀ ψ ∈ Ψ, Differentiable ℝ ψ)
    (hcl : ∀ ψ ∈ Ψ, ∀ P ∈ Flds, (fun v => fderiv ℝ ψ v (P v)) ∈ Ψ)
    (h0 : ∀ ψ ∈ Ψ, ψ vs = 0) {φ : V → ℝ} (hφ : AnalyticOnNhd ℝ φ univ)
    (hφΨ : ∀ P ∈ Flds, (fun v => fderiv ℝ φ v (P v)) ∈ Ψ) (v : V) : φ v = φ vs := by
  refine eq_const_of_flat hφ (fun n => ?_) v
  have hφd : Differentiable ℝ φ := fun x => (hφ x (mem_univ x)).differentiableAt
  cases n with
  | zero =>
    simp only [pow_zero]
    exact ((hφd.continuous.sub continuous_const).continuousAt (x := vs)).isBigO_one ℝ
  | succ n =>
    refine isBigO_pow_succ_of_fderiv hFlds hspan (hφd.sub_const _) (by simp) fun P hP => ?_
    have e : (fun v => fderiv ℝ (fun v => φ v - φ vs) v (P v))
        = fun v => fderiv ℝ φ v (P v) := by
      funext x
      rw [fderiv_sub_const]
    rw [e]
    exact flat_of_closed hFlds hspan hΨ hcl h0 n _ (hφΨ P hP)

end ConservationLaws
