/-
Peano's existence theorem.

In a finite-dimensional real normed space, an autonomous differential equation `x' = V(x)`
with `V` continuous on a closed ball `B` around `x₀` has a solution on `[0, T]` with
`x(0) = x₀` and values in `B`, for some `T > 0`
(`exists_forall_mem_Icc_hasDerivAt_of_continuousOn`).

The proof is the classical one by Euler polygons. For a step `h > 0` the nodes are
`y_0 = x₀`, `y_{k+1} = y_k + h V(y_k)`, and the Euler curve is `x₀ + ∫_0^t V(y_{⌊s/h⌋}) ds`.
With `‖V‖ ≤ M` on `B` and `T = r/M`, the curves are `M`-Lipschitz on `[0, T]` with values in
`B`, so by the theorem of Arzelà–Ascoli a subsequence converges uniformly on `[0, T]`. The
integrands converge pointwise, and by dominated convergence the limit `γ` satisfies
`γ(t) = x₀ + ∫_0^t V(γ(s)) ds`.

The statement is independent of the project.
-/
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

open Set Filter MeasureTheory Topology Metric
open scoped BoundedContinuousFunction

namespace PeanoEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The nodes `y_0 = x₀`, `y_{k+1} = y_k + h V(y_k)` of the Euler scheme. -/
noncomputable def node (V : E → E) (x₀ : E) (h : ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 => node V x₀ h k + h • V (node V x₀ h k)

/-- The step function `s ↦ V(y_{⌊s/h⌋})`. -/
noncomputable def step (V : E → E) (x₀ : E) (h : ℝ) (s : ℝ) : E := V (node V x₀ h ⌊s / h⌋₊)

/-- The Euler curve `t ↦ x₀ + ∫_0^t V(y_{⌊s/h⌋}) ds`. -/
noncomputable def euler (V : E → E) (x₀ : E) (h : ℝ) (t : ℝ) : E :=
  x₀ + ∫ s in (0 : ℝ)..t, step V x₀ h s

section estimates

variable {V : E → E} {x₀ : E} {r M h : ℝ} (hr : 0 < r) (hM : 0 < M)
  (hVM : ∀ x ∈ closedBall x₀ r, ‖V x‖ ≤ M) (hh : 0 < h)

omit [CompleteSpace E] in
include hM hVM hh in
theorem norm_node_sub_le (k : ℕ) (hk : k * h ≤ r / M) :
    ‖node V x₀ h k - x₀‖ ≤ k * h * M := by
  induction k with
  | zero => simp [node]
  | succ k ih =>
    push_cast at hk
    have hk' : (k : ℝ) * h ≤ r / M := by nlinarith
    have hmem : node V x₀ h k ∈ closedBall x₀ r := by
      rw [mem_closedBall, dist_eq_norm]
      have : (k : ℝ) * h * M ≤ r := by rwa [le_div_iff₀ hM] at hk'
      linarith [ih hk']
    have hV := hVM _ hmem
    simp only [node]
    calc ‖node V x₀ h k + h • V (node V x₀ h k) - x₀‖
        ≤ ‖node V x₀ h k - x₀‖ + ‖h • V (node V x₀ h k)‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ k * h * M + h * M := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          exact add_le_add (ih hk') (mul_le_mul_of_nonneg_left hV hh.le)
      _ = ((k + 1 : ℕ) : ℝ) * h * M := by push_cast; ring

omit [CompleteSpace E] in
include hM hVM hh in
theorem node_mem (k : ℕ) (hk : k * h ≤ r / M) : node V x₀ h k ∈ closedBall x₀ r := by
  rw [mem_closedBall, dist_eq_norm]
  have : (k : ℝ) * h * M ≤ r := by rwa [le_div_iff₀ hM] at hk
  linarith [norm_node_sub_le hM hVM hh k hk]

include hh in
theorem floor_mul_le {s : ℝ} (hs : 0 ≤ s) : (⌊s / h⌋₊ : ℝ) * h ≤ s := by
  have := Nat.floor_le (div_nonneg hs hh.le)
  rwa [le_div_iff₀ hh] at this

include hh in
theorem sub_floor_mul_lt (s : ℝ) : s - (⌊s / h⌋₊ : ℝ) * h < h := by
  have := Nat.lt_floor_add_one (s / h)
  rw [div_lt_iff₀ hh] at this
  linarith

omit [CompleteSpace E] in
include hM hVM hh in
theorem norm_step_le {s : ℝ} (hs : s ∈ Icc 0 (r / M)) : ‖step V x₀ h s‖ ≤ M :=
  hVM _ (node_mem hM hVM hh _ ((floor_mul_le hh hs.1).trans hs.2))

omit [CompleteSpace E] in
theorem stronglyMeasurable_step (V : E → E) (x₀ : E) (h : ℝ) :
    StronglyMeasurable (step V x₀ h) :=
  (StronglyMeasurable.of_discrete (f := fun k : ℕ => V (node V x₀ h k))).comp_measurable
    (Nat.measurable_floor.comp (measurable_id.div_const h))

omit [CompleteSpace E] in
include hM hVM hh in
theorem intervalIntegrable_step {a b : ℝ} (ha : a ∈ Icc 0 (r / M)) (hb : b ∈ Icc 0 (r / M)) :
    IntervalIntegrable (step V x₀ h) volume a b := by
  have hI : IntegrableOn (step V x₀ h) (Icc 0 (r / M)) volume :=
    Measure.integrableOn_of_bounded (M := M) (by simp)
      (stronglyMeasurable_step V x₀ h).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall
        fun s hs => norm_step_le hM hVM hh hs))
  exact (hI.mono_set (uIcc_subset_Icc ha hb)).intervalIntegrable

omit [CompleteSpace E] in
include hr hM hVM hh in
theorem norm_euler_sub_le {s t : ℝ} (hs : s ∈ Icc 0 (r / M)) (ht : t ∈ Icc 0 (r / M)) :
    ‖euler V x₀ h t - euler V x₀ h s‖ ≤ M * |t - s| := by
  have h0 : (0 : ℝ) ∈ Icc 0 (r / M) := ⟨le_rfl, (div_pos hr hM).le⟩
  have e : euler V x₀ h t - euler V x₀ h s = ∫ u in s..t, step V x₀ h u := by
    rw [euler, euler, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_step hM hVM hh h0 ht)
        (intervalIntegrable_step hM hVM hh h0 hs)]
  rw [e]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  have hu' : u ∈ uIcc s t := uIoc_subset_uIcc hu
  exact norm_step_le hM hVM hh (uIcc_subset_Icc hs ht hu')

omit [CompleteSpace E] in
include hr hM hVM hh in
theorem euler_mem {t : ℝ} (ht : t ∈ Icc 0 (r / M)) : euler V x₀ h t ∈ closedBall x₀ r := by
  have h0 : (0 : ℝ) ∈ Icc 0 (r / M) := ⟨le_rfl, (div_pos hr hM).le⟩
  have := norm_euler_sub_le hr hM hVM hh h0 ht
  have e0 : euler V x₀ h 0 = x₀ := by simp [euler]
  rw [e0, sub_zero, abs_of_nonneg ht.1] at this
  rw [mem_closedBall, dist_eq_norm]
  have : M * t ≤ r := by have := ht.2; rwa [le_div_iff₀ hM, mul_comm] at this
  linarith

include hr hM hVM hh in
/-- The Euler curve passes through the nodes: `euler (k h) = y_k`. -/
theorem euler_node (k : ℕ) (hk : k * h ≤ r / M) : euler V x₀ h (k * h) = node V x₀ h k := by
  induction k with
  | zero => simp [euler, node]
  | succ k ih =>
    push_cast at hk ⊢
    have hk' : (k : ℝ) * h ≤ r / M := by nlinarith
    have hmem : ∀ j : ℕ, (j : ℝ) * h ≤ r / M → (j : ℝ) * h ∈ Icc 0 (r / M) :=
      fun j hj => ⟨by positivity, hj⟩
    have h0 : (0 : ℝ) ∈ Icc 0 (r / M) := ⟨le_rfl, (div_pos hr hM).le⟩
    have hsplit : ∫ s in (0 : ℝ)..(k + 1) * h, step V x₀ h s
        = (∫ s in (0 : ℝ)..k * h, step V x₀ h s)
          + ∫ s in (k * h)..(k + 1) * h, step V x₀ h s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_step hM hVM hh h0 (hmem k hk'))
        (intervalIntegrable_step hM hVM hh (hmem k hk') ⟨by positivity, hk⟩)).symm
    have hconst : ∫ s in (k * h)..(k + 1) * h, step V x₀ h s
        = ∫ s in (k * h)..(k + 1) * h, V (node V x₀ h k) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (k + 1) * h := by
        rw [ae_iff]; simp
      filter_upwards [hne] with s hs hsI
      rw [uIoc_of_le (by nlinarith)] at hsI
      have hlt : s < (k + 1) * h := lt_of_le_of_ne hsI.2 hs
      have hfl : ⌊s / h⌋₊ = k := by
        rw [Nat.floor_eq_iff (div_nonneg (by nlinarith [hsI.1]) hh.le)]
        constructor
        · rw [le_div_iff₀ hh]; exact hsI.1.le
        · rw [div_lt_iff₀ hh]; exact hlt
      simp [step, hfl]
    rw [euler, hsplit, hconst, intervalIntegral.integral_const, ← add_assoc]
    have : x₀ + ∫ s in (0 : ℝ)..k * h, step V x₀ h s = node V x₀ h k := ih hk'
    rw [this]
    simp only [node]
    congr 1
    congr 1
    ring

include hr hM hVM hh in
/-- The node used at time `s` is within `M h` of the Euler curve at `s`. -/
theorem norm_node_floor_sub_le {s : ℝ} (hs : s ∈ Icc 0 (r / M)) :
    ‖node V x₀ h ⌊s / h⌋₊ - euler V x₀ h s‖ ≤ M * h := by
  have hk : (⌊s / h⌋₊ : ℝ) * h ≤ r / M := (floor_mul_le hh hs.1).trans hs.2
  rw [← euler_node hr hM hVM hh _ hk, norm_sub_rev]
  refine (norm_euler_sub_le hr hM hVM hh ⟨by positivity, hk⟩ hs).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (floor_mul_le hh hs.1))]
  exact mul_le_mul_of_nonneg_left (sub_floor_mul_lt hh s).le hM.le

end estimates

end PeanoEuler

open PeanoEuler in
/-- **Peano's existence theorem.** In a finite-dimensional real normed space, let `V` be
continuous on the closed ball `B` of radius `r > 0` around `x₀`. Then for some `T > 0` there is
a curve `γ` with `γ(0) = x₀` and, for all `t ∈ [0, T]`, `γ(t) ∈ B` and `γ'(t) = V(γ(t))`
(a two-sided derivative). -/
theorem exists_forall_mem_Icc_hasDerivAt_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → E} {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hV : ContinuousOn V (closedBall x₀ r)) :
    ∃ T > 0, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, γ t ∈ closedBall x₀ r ∧ HasDerivAt γ (V (γ t)) t := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hV
  set M := max C 1 with hMdef
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hVM : ∀ x ∈ closedBall x₀ r, ‖V x‖ ≤ M := fun x hx => (hC x hx).trans (le_max_left _ _)
  set T := r / M with hTdef
  have hT : 0 < T := div_pos hr hM
  set hs : ℕ → ℝ := fun n => T * (1 / ((n : ℝ) + 1)) with hsdef
  have hhs : ∀ n, 0 < hs n := fun n => mul_pos hT (by positivity)
  have hlipE : ∀ n, ∀ s t : Icc 0 T,
      dist (euler V x₀ (hs n) s) (euler V x₀ (hs n) t) ≤ M * dist s t := by
    intro n s t
    rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
    exact norm_euler_sub_le hr hM hVM (hhs n) t.2 s.2
  have hcont : ∀ n, Continuous (fun t : Icc 0 T => euler V x₀ (hs n) t) := by
    intro n
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M) fun s t => ?_).continuous
    rw [Real.coe_toNNReal _ hM.le]
    exact hlipE n s t
  let u : ℕ → (↥(Icc (0 : ℝ) T) →ᵇ E) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun t => euler V x₀ (hs n) t, hcont n⟩
  have hu : ∀ n t, u n t = euler V x₀ (hs n) t := fun n t => rfl
  have in_s : ∀ (f : ↥(Icc (0 : ℝ) T) →ᵇ E) (t : ↥(Icc (0 : ℝ) T)), f ∈ range u → f t ∈ closedBall x₀ r := by
    rintro f t ⟨n, rfl⟩
    exact euler_mem hr hM hVM (hhs n) t.2
  have hEq : Equicontinuous ((↑) : range u → Icc 0 T → E) := by
    refine (Metric.uniformEquicontinuous_of_continuity_modulus (fun δ => M * δ) ?_ _
      ?_).equicontinuous
    · simpa using ((continuous_const_mul M).tendsto 0)
    · rintro s t ⟨f, ⟨n, rfl⟩⟩
      exact hlipE n s t
  have hcpt := BoundedContinuousFunction.arzela_ascoli (closedBall x₀ r)
    (isCompact_closedBall x₀ r) (range u) in_s hEq
  obtain ⟨a, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  have hpt : ∀ t : Icc 0 T, Tendsto (fun n => euler V x₀ (hs (φ n)) t) atTop (𝓝 (a t)) :=
    fun t => (((BoundedContinuousFunction.lipschitz_eval_const t).continuous).tendsto a).comp hlim
  have ha_mem : ∀ t, a t ∈ closedBall x₀ r := fun t =>
    isClosed_closedBall.mem_of_tendsto (hpt t)
      (Eventually.of_forall fun n => euler_mem hr hM hVM (hhs _) t.2)
  set γ₀ : ℝ → E := fun t => a (projIcc 0 T hT.le t) with hγ₀def
  have hγ₀ : Continuous γ₀ := a.continuous.comp continuous_projIcc
  have hγ₀mem : ∀ t, γ₀ t ∈ closedBall x₀ r := fun t => ha_mem _
  have hγ₀eq : ∀ t (ht : t ∈ Icc 0 T), γ₀ t = a ⟨t, ht⟩ := fun t ht => by
    simp only [hγ₀def, projIcc_of_mem hT.le ht]
  set F : ℝ → E := fun s => V (γ₀ s) with hFdef
  have hF : Continuous F := hV.comp_continuous hγ₀ hγ₀mem
  have hh0 : Tendsto (fun n => hs (φ n)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T).comp hφ.tendsto_atTop
    simpa [hsdef, Function.comp_def] using this
  have key : ∀ t ∈ Icc 0 T, γ₀ t = x₀ + ∫ s in (0 : ℝ)..t, F s := by
    intro t ht
    have h1 : Tendsto (fun n => euler V x₀ (hs (φ n)) t) atTop (𝓝 (γ₀ t)) := by
      rw [hγ₀eq t ht]; exact hpt ⟨t, ht⟩
    have h2 : Tendsto (fun n => euler V x₀ (hs (φ n)) t) atTop
        (𝓝 (x₀ + ∫ s in (0 : ℝ)..t, F s)) := by
      refine tendsto_const_nhds.add ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
        intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n => (stronglyMeasurable_step V x₀ _).aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun s hs' => ?_
        rw [uIoc_of_le ht.1] at hs'
        exact norm_step_le hM hVM (hhs _) ⟨hs'.1.le, hs'.2.trans ht.2⟩
      · refine Eventually.of_forall fun s hs' => ?_
        rw [uIoc_of_le ht.1] at hs'
        have hsI : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
        have hnode : Tendsto (fun n => node V x₀ (hs (φ n)) ⌊s / hs (φ n)⌋₊) atTop
            (𝓝 (γ₀ s)) := by
          have hE := hpt ⟨s, hsI⟩
          rw [hγ₀eq s hsI]
          rw [tendsto_iff_norm_sub_tendsto_zero] at hE ⊢
          refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
            (by simpa using (hh0.const_mul M).add hE)
          calc ‖node V x₀ (hs (φ n)) ⌊s / hs (φ n)⌋₊ - a ⟨s, hsI⟩‖
              ≤ ‖node V x₀ (hs (φ n)) ⌊s / hs (φ n)⌋₊ - euler V x₀ (hs (φ n)) s‖
                + ‖euler V x₀ (hs (φ n)) s - a ⟨s, hsI⟩‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ M * hs (φ n) + ‖euler V x₀ (hs (φ n)) s - a ⟨s, hsI⟩‖ :=
                add_le_add_left (norm_node_floor_sub_le hr hM hVM (hhs _) hsI) _
        have hmemN : ∀ n, node V x₀ (hs (φ n)) ⌊s / hs (φ n)⌋₊ ∈ closedBall x₀ r := fun n =>
          node_mem hM hVM (hhs _) _ ((floor_mul_le (hhs _) hsI.1).trans hsI.2)
        exact (hV _ (hγ₀mem s)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hnode, Eventually.of_forall hmemN⟩)
    exact tendsto_nhds_unique h1 h2
  have hd : ∀ t, HasDerivAt (fun t => x₀ + ∫ s in (0 : ℝ)..t, F s) (F t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add x₀
  refine ⟨T, hT, fun t => x₀ + ∫ s in (0 : ℝ)..t, F s, by simp, fun t ht => ?_⟩
  have e := key t ht
  refine ⟨by simp only; rw [← e]; exact hγ₀mem t, ?_⟩
  have := hd t
  simp only at this ⊢
  rw [← e]
  exact this
