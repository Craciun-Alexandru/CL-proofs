/-
The zero set of a real-analytic function is a null set.

Let `f` be real-analytic on an open set `Ω` of a finite-dimensional real normed space, and assume
that `f` does not vanish identically near any point of `Ω` (for instance, `Ω` is connected and
`f` is not identically zero on `Ω`). Then `{x ∈ Ω | f x = 0}` has measure zero for every
additive Haar measure.

The proof is by induction on the dimension with Fubini's theorem. In `ℝ × E`, near a point of `Ω`
take a box `I ×ˢ B` with `I` an interval and `B` a ball. For a fixed `y ∈ B`, the zeros of
`t ↦ f (t, y)` on `I` are isolated, hence countable, unless this function vanishes on all of `I`;
the set of such `y` is contained in the zero set of `y ↦ f (t, y)` for a suitable `t ∈ I`, which
is a null set by induction.

The statement is independent of the project.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

open MeasureTheory Measure Filter Set Topology

/-- The zeros of a function analytic on a preconnected open subset `U` of `ℝ`, and not
identically zero on `U`, form a countable set. -/
theorem AnalyticOnNhd.countable_setOf_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U)
    (hne : ∃ x ∈ U, f x ≠ 0) : {x ∈ U | f x = 0}.Countable := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hloc : ∀ x ∈ {x ∈ U | f x = 0}, ({x} : Set ℝ) ∈ 𝓝[{x ∈ U | f x = 0}] x := by
    rintro x ⟨hxU, -⟩
    rcases (hf x hxU).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hxU h hx₀) hfx₀
    · rw [mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz hzS
      by_contra hzx
      exact hz hzx hzS.2
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hloc
  refine htc.mono fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
  rw [mem_singleton_iff.mp hxy]
  exact hy

namespace AnalyticNull

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]

omit [NormedSpace ℝ E] in
/-- The zeros in an open set of a function continuous on it form a measurable set. -/
theorem measurableSet_setOf_eq_zero [BorelSpace E] {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContinuousOn f Ω) : MeasurableSet {x ∈ Ω | f x = 0} := by
  have h : {x ∈ Ω | f x = 0} = Ω \ (Ω ∩ f ⁻¹' {0}ᶜ) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [h]
  exact hΩ.measurableSet.diff (hf.isOpen_inter_preimage hΩ isOpen_compl_singleton).measurableSet

/-- The measure `μ` gives measure zero to the zeros of every real function analytic on an open
set `Ω` which does not vanish identically near any point of `Ω`. -/
def ZerosNull (μ : Measure E) : Prop :=
  ∀ (Ω : Set E) (f : E → ℝ), IsOpen Ω → AnalyticOnNhd ℝ f Ω →
    (∀ x ∈ Ω, ¬f =ᶠ[𝓝 x] 0) → μ {x ∈ Ω | f x = 0} = 0

/-- On a space with at most one point, there is no such zero. -/
theorem zerosNull_of_subsingleton [Subsingleton E] (μ : Measure E) : ZerosNull μ := by
  intro Ω f _ _ hloc
  refine measure_mono_null (fun x hx => ?_) measure_empty
  exact (hloc x hx.1 (Eventually.of_forall fun z => by rw [Subsingleton.elim z x]; exact hx.2)).elim

/-- `ZerosNull` is transported along a continuous linear equivalence `L` such that the image of
`μ` is absolutely continuous with respect to `ν`. -/
theorem ZerosNull.of_map [BorelSpace E] [BorelSpace F] {μ : Measure E} {ν : Measure F}
    (hν : ZerosNull ν) (L : E ≃L[ℝ] F) (hL : μ.map L ≪ ν) : ZerosNull μ := by
  intro Ω f hΩ hf hloc
  have hΩ' : IsOpen (L.symm ⁻¹' Ω) := hΩ.preimage L.symm.continuous
  have hf' : AnalyticOnNhd ℝ (f ∘ L.symm) (L.symm ⁻¹' Ω) := fun y hy =>
    (hf _ hy).comp (L.symm.analyticAt y)
  have hloc' : ∀ y ∈ L.symm ⁻¹' Ω, ¬(f ∘ L.symm) =ᶠ[𝓝 y] 0 := by
    intro y hy h
    apply hloc _ hy
    have ht : Tendsto L (𝓝 (L.symm y)) (𝓝 y) := by
      simpa using L.continuous.tendsto (L.symm y)
    filter_upwards [ht.eventually h] with x hx
    simpa using hx
  have h0 := hν _ _ hΩ' hf' hloc'
  have hpre : {x ∈ Ω | f x = 0} = L ⁻¹' {y ∈ L.symm ⁻¹' Ω | (f ∘ L.symm) y = 0} := by
    ext x
    simp
  rw [hpre, ← Measure.map_apply L.continuous.measurable
    (measurableSet_setOf_eq_zero hΩ' hf'.continuousOn)]
  exact hL h0

/-- **The induction step.** If `μ` has `ZerosNull`, so has the product of the Lebesgue measure on
`ℝ` with `μ`. -/
theorem ZerosNull.prod [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    [SigmaFinite μ] (hμ : ZerosNull μ) : ZerosNull ((volume : Measure ℝ).prod μ) := by
  intro Ω f hΩ hf hloc
  refine measure_null_of_locally_null _ ?_
  rintro ⟨t₀, y₀⟩ ⟨hpΩ, -⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ _ hpΩ
  have hIB : Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε ⊆ Ω := by
    rw [ball_prod_same]
    exact hball
  have hIBo : IsOpen (Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε) :=
    Metric.isOpen_ball.prod Metric.isOpen_ball
  have hpIB : (t₀, y₀) ∈ Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε :=
    ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩
  have hfIB : AnalyticOnNhd ℝ f (Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε) := hf.mono hIB
  refine ⟨{x ∈ Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε | f x = 0},
    mem_of_superset (inter_mem_nhdsWithin _ (hIBo.mem_nhds hpIB)) fun x hx => ⟨hx.2, hx.1.2⟩, ?_⟩
  rw [Measure.prod_apply_symm (measurableSet_setOf_eq_zero hIBo hfIB.continuousOn)]
  -- the parameters `y` at which `t ↦ f (t, y)` vanishes on the interval form a null set
  have hY : μ {y ∈ Metric.ball y₀ ε | ∀ t ∈ Metric.ball t₀ ε, f (t, y) = 0} = 0 := by
    by_cases h : ∃ t ∈ Metric.ball t₀ ε, ∃ y ∈ Metric.ball y₀ ε, f (t, y) ≠ 0
    · obtain ⟨t, ht, y, hy, hfty⟩ := h
      have hg : AnalyticOnNhd ℝ (fun y => f (t, y)) (Metric.ball y₀ ε) := fun y' hy' => by
        have hl : AnalyticAt ℝ (fun y => (t, y)) y' := analyticAt_const.prod analyticAt_id
        exact (hfIB (t, y') ⟨ht, hy'⟩).comp hl
      have hloc' : ∀ y' ∈ Metric.ball y₀ ε, ¬(fun y => f (t, y)) =ᶠ[𝓝 y'] 0 :=
        fun y' hy' h0 => hfty (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball y₀ ε).isPreconnected hy' h0 hy)
      refine measure_mono_null (fun y' hy' => ?_) (hμ _ _ Metric.isOpen_ball hg hloc')
      exact ⟨hy'.1, hy'.2 t ht⟩
    · push Not at h
      refine (hloc _ hpΩ ?_).elim
      filter_upwards [hIBo.mem_nhds hpIB] with x hx
      exact h x.1 hx.1 x.2 hx.2
  have hae : ∀ᵐ y ∂μ, volume ((fun t => (t, y)) ⁻¹'
      {x ∈ Metric.ball t₀ ε ×ˢ Metric.ball y₀ ε | f x = 0}) = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hY] with y hy
    by_cases hyB : y ∈ Metric.ball y₀ ε
    · have hne : ∃ t ∈ Metric.ball t₀ ε, f (t, y) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hy ⟨hyB, hcon⟩
      have hg : AnalyticOnNhd ℝ (fun t => f (t, y)) (Metric.ball t₀ ε) := fun t ht => by
        have hl : AnalyticAt ℝ (fun t => (t, y)) t := analyticAt_id.prod analyticAt_const
        exact AnalyticAt.comp (f := fun t => (t, y)) (hfIB (t, y) ⟨ht, hyB⟩) hl
      refine measure_mono_null (fun t ht => ?_)
        ((hg.countable_setOf_eq_zero (convex_ball t₀ ε).isPreconnected hne).measure_zero volume)
      exact ⟨ht.1.1, ht.2⟩
    · exact measure_mono_null (fun t ht => absurd ht.1.2 hyB) measure_empty
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- `ZerosNull` holds for the Lebesgue measure on `Fin n → ℝ`. -/
theorem zerosNull_fin : ∀ n : ℕ, ZerosNull (volume : Measure (Fin n → ℝ))
  | 0 => zerosNull_of_subsingleton _
  | n + 1 => by
    have h : ZerosNull ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (zerosNull_fin n).prod
    refine h.of_map (Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).symm ?_
    have hfun : ⇑(Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ).symm =
        ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) := by
      funext x
      ext <;> rfl
    rw [hfun, (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).map_eq]
    exact AbsolutelyContinuous.rfl

end AnalyticNull

open AnalyticNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The zero set of a real-analytic function is a null set.** If `f` is analytic on an open
set `Ω` of a finite-dimensional real normed space and does not vanish identically near any
point of `Ω`, then the zeros of `f` in `Ω` form a null set for every additive Haar measure. -/
theorem AnalyticOnNhd.addHaar_setOf_eq_zero_of_forall_not_eventuallyEq (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (hloc : ∀ x ∈ Ω, ¬f =ᶠ[𝓝 x] 0) : μ {x ∈ Ω | f x = 0} = 0 := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (zerosNull_fin _).of_map L (absolutelyContinuous_isAddHaarMeasure _ _) Ω f hΩ hf hloc

/-- **The zero set of a real-analytic function is a null set.** If `f` is analytic on a connected
open set `Ω` of a finite-dimensional real normed space and is not identically zero on `Ω`, then
the zeros of `f` in `Ω` form a null set for every additive Haar measure. -/
theorem AnalyticOnNhd.addHaar_setOf_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (hne : ∃ x ∈ Ω, f x ≠ 0) : μ {x ∈ Ω | f x = 0} = 0 := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  exact hf.addHaar_setOf_eq_zero_of_forall_not_eventuallyEq μ hΩ fun x hx h =>
    hfx₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hx₀)

/-- **The zero set of a real-analytic function on `ℝ^ι` is a null set.** -/
theorem AnalyticOnNhd.volume_setOf_eq_zero {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hf : AnalyticOnNhd ℝ f Ω)
    (hne : ∃ x ∈ Ω, f x ≠ 0) : volume {x ∈ Ω | f x = 0} = 0 :=
  hf.addHaar_setOf_eq_zero volume hΩ hc hne

/-- A real-analytic function on a finite-dimensional real normed space which is not identically
zero does not vanish almost everywhere, for every additive Haar measure. -/
theorem AnalyticOnNhd.ae_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ x, f x ≠ 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h := hf.addHaar_setOf_eq_zero μ isOpen_univ isPreconnected_univ ⟨x₀, mem_univ _, hx₀⟩
  rw [measure_eq_zero_iff_ae_notMem] at h
  filter_upwards [h] with x hx hfx
  exact hx ⟨mem_univ x, hfx⟩

/-- A property which holds outside of the zero set of a real-analytic function which is not
identically zero holds almost everywhere, for every additive Haar measure. -/
theorem ae_of_exists_analyticOnNhd_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure] {P : E → Prop}
    (h : ∃ g : E → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ x, g x ≠ 0) ∧ ∀ x, g x ≠ 0 → P x) :
    ∀ᵐ x ∂μ, P x := by
  obtain ⟨g, hg, hne, hP⟩ := h
  filter_upwards [hg.ae_ne_zero μ hne] with x hx
  exact hP x hx
