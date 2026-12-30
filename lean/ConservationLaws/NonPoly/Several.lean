/-
Lemma `na-lem:several` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), in the
form of a statement about the two rows involved.

The paper writes `Q(a₁) a₂ = c + Σ_i (α_i a_i + σ'(u_i) y_i)` with `y_i ∈ V_{k-1}`, applies
Lemma `na-lem:sep` to the row of `u₂`, obtains `Q(σ(u₁)) ∈ ℝ + R(u₂)^{-1} V_{k-1}` for almost
every parameter, and applies the remark on Laurent polynomials to the row of `u₁`. Two points
of this argument are made explicit here.

1. The space `ℝ + R(u₂)^{-1} V_{k-1}` consists of meromorphic functions, while the remark is
   proved by comparing values. We clear the denominator: with `R = -P₂/P₁` (`RelCore`), the
   conclusion of Lemma `na-lem:sep` is `-y₂ P₁(u₂) = (Q(a₁) - α₂) P₂(u₂)`, that is
   `Q(σ(u₁)) P₂(u₂) ∈ ℝ P₂(u₂) + P₁(u₂) V_{k-1}`, and the remark is used with the analytic
   factor `m = P₂(u₂)` (`exists_poly_of_frequently`).
2. The remark needs the membership for the row of `u₁` scaled by `t`, for `t` in a set with an
   accumulation point, with one fixed row of `u₂`. "Almost every parameter" does not give this
   directly. We scale the two rows by `t` and `s`; for each `t` the exceptional scales `s` of
   Lemma `na-lem:sep` form a discrete set (`sepRel_dense`), and by the theorem of Baire there is
   one `s₀` which is good for a sequence `t_n → t₁` (`exists_common_good`).

* `sepRel_dense`: Lemma `na-lem:sep` in case `(na-eq:R)` for all scales `s ≠ s₁` near any
  `s₁`.
* `several_rows`: if `Q(σ(t g₁)) σ(s g₂)` lies in `W₀ + ℝ σ(t g₁) + σ'(t g₁) V + ℝ σ(s g₂) +
  σ'(s g₂) V` for all `(t, s)` in a box, then `Q ∘ σ` is a polynomial.
-/
import ConservationLaws.Kernel.SepRow
import ConservationLaws.NonPoly.Remark

namespace ConservationLaws

namespace NonPoly

open scoped Topology
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

/-! ### Lemma `na-lem:sep` for generic scales -/

/-- **Lemma `na-lem:sep`, case `(na-eq:R)`, for generic scales.** Let `P₂ σ' + P₁ σ + P₀ = 0`
(`RelCore`). Then for all `s ≠ s₁` near any `s₁`, a relation `α σ(s g) + y σ'(s g) + v = 0` on
`[0, 1]` with `α, y, v ∈ V` gives `y P₁(s g) = α P₂(s g)`. -/
theorem sepRel_dense {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelCore σ) {g : ℝ → ℝ}
    (hg : g ∈ An (Icc (0 : ℝ) 1)) (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Icc (0 : ℝ) 1)) (s₁ : ℝ) :
    ∀ᶠ s in 𝓝[≠] s₁, ∀ α ∈ V, ∀ y ∈ V, ∀ v ∈ V,
      (∀ x ∈ Icc (0 : ℝ) 1, α x * σ (s * g x) + y x * deriv σ (s * g x) + v x = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, y x * A.P1.eval (s * g x) = α x * A.P2.eval (s * g x) := by
  set D := max A.P0.natDegree (max A.P1.natDegree A.P2.natDegree)
  have h0D : ∀ s, (scl A.P0 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans (le_max_left _ _)
  have h1D : ∀ s, (scl A.P1 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h2D : ∀ s, (scl A.P2 s).natDegree ≤ D := fun s =>
    (natDegree_scl_le _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hind : Indep2 (deriv σ) := indep2_of_indepOne
    (indepOne_deriv_of_rel (indepOne_of_indep2 (indep2_of_htr A.htr)) A.hrel A.hP1)
  filter_upwards [sep_dense hσ.deriv hind hg hgc (powSpace g V D) (powSpace_le_An hg hV D) s₁]
    with s hs α hα y hy v hv hrelα x hx
  have h0 : (fun x => (scl A.P1 s).eval (g x) * v x - (scl A.P0 s).eval (g x) * α x)
      ∈ powSpace g V D := by
    show (fun x => (scl A.P1 s).eval (g x) * v x) - (fun x => (scl A.P0 s).eval (g x) * α x) ∈ _
    exact Submodule.sub_mem _ (eval_mul_mem_powSpace _ (h1D s) hv)
      (eval_mul_mem_powSpace _ (h0D s) hα)
  have h1 : (fun x => (scl A.P1 s).eval (g x) * y x - (scl A.P2 s).eval (g x) * α x)
      ∈ powSpace g V D := by
    show (fun x => (scl A.P1 s).eval (g x) * y x) - (fun x => (scl A.P2 s).eval (g x) * α x) ∈ _
    exact Submodule.sub_mem _ (eval_mul_mem_powSpace _ (h1D s) hy)
      (eval_mul_mem_powSpace _ (h2D s) hα)
  have h := hs _ h0 _ h1 (fun x hx => by
    have hr := hrelα x hx
    have hR := A.hrel (s * g x)
    simp only [eval_scl]
    linear_combination (A.P1.eval (s * g x)) * hr - α x * hR) x hx
  simp only [eval_scl] at h
  linarith

/-! ### A common generic scale -/

/-- **A common generic scale** (the theorem of Baire): if for each `n` the scales `s ≠ s₁` near
any `s₁` are good, then some `s` in a given nonempty open set is good for all `n`. -/
theorem exists_common_good {P : ℕ → ℝ → Prop} (hP : ∀ n s₁, ∀ᶠ s in 𝓝[≠] s₁, P n s)
    {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) : ∃ s ∈ J, ∀ n, P n s := by
  have hdense : ∀ n, Dense (interior {s | P n s}) := by
    intro n
    rw [dense_iff_inter_open]
    intro U hU ⟨s₁, hs₁⟩
    obtain ⟨u, hu, hs₁u, hsub⟩ := mem_nhdsWithin.mp (hP n s₁)
    have hmem : {s₁}ᶜ ∩ (u ∩ U) ∈ 𝓝[≠] s₁ :=
      inter_mem_nhdsWithin _ (inter_mem (hu.mem_nhds hs₁u) (hU.mem_nhds hs₁))
    obtain ⟨s, hs⟩ := (𝓝[≠] s₁).nonempty_of_mem hmem
    refine ⟨s, hs.2.2, ?_⟩
    refine interior_maximal (t := {s₁}ᶜ ∩ (u ∩ U)) (fun r hr => hsub ⟨hr.2.1, hr.1⟩) ?_ hs
    exact isOpen_compl_singleton.inter (hu.inter hU)
  have hD := dense_iInter_of_isOpen (fun n => isOpen_interior) hdense
  obtain ⟨s, hsJ, hs⟩ := hD.inter_open_nonempty J hJ hJne
  refine ⟨s, hsJ, fun n => ?_⟩
  exact interior_subset (mem_iInter.mp hs n)

/-! ### Nonconstant analytic functions on `[0, 1]` -/

/-- A function analytic near `[0, 1]` and not constant there is not constant on any open
subinterval. -/
theorem exists_ne_of_nonconst {g : ℝ → ℝ} (hg : g ∈ An (Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g x = c) {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (hb : b ≤ 1) : ∃ x ∈ Ioo a b, ∃ x' ∈ Ioo a b, g x ≠ g x' := by
  by_contra hall
  push Not at hall
  apply hgc
  set c := g ((a + b) / 2)
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hev : g =ᶠ[𝓝 ((a + b) / 2)] fun _ => c := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx
    exact hall x hx _ hm
  refine ⟨c, fun x hx => ?_⟩
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg analyticOnNhd_const
    isPreconnected_Icc ⟨by linarith, by linarith⟩ hev) hx

/-- A function continuous on an interval and not constant there has an infinite image. -/
theorem infinite_image_of_ne {g : ℝ → ℝ} {I : Set ℝ} (hI : IsPreconnected I)
    (hg : ContinuousOn g I) {x x' : ℝ} (hx : x ∈ I) (hx' : x' ∈ I) (hne : g x ≠ g x') :
    (g '' I).Infinite := by
  have hpre := hI.image g hg
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact (Icc_infinite hl).mono (hpre.Icc_subset (mem_image_of_mem g hx) (mem_image_of_mem g hx'))
  · exact (Icc_infinite hl).mono (hpre.Icc_subset (mem_image_of_mem g hx') (mem_image_of_mem g hx))

/-- **The infinite image needed in the remark.** If `g₁` and `g₂` are analytic near `[0, 1]` and
not constant there, `P ≠ 0` and `s ≠ 0`, then `g₁` takes infinitely many values on the points
of `[0, 1]` where `P(s g₂) ≠ 0`. -/
theorem infinite_image_ne_zero {g₁ g₂ : ℝ → ℝ} (hg₁ : g₁ ∈ An (Icc (0 : ℝ) 1))
    (hg₁c : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g₁ x = c) (hg₂ : g₂ ∈ An (Icc (0 : ℝ) 1))
    (hg₂c : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g₂ x = c) {P : ℝ[X]} (hP : P ≠ 0) {s : ℝ}
    (hs : s ≠ 0) : (g₁ '' {x | x ∈ Icc (0 : ℝ) 1 ∧ P.eval (s * g₂ x) ≠ 0}).Infinite := by
  have hc₁ : ContinuousOn g₁ (Icc (0 : ℝ) 1) := hg₁.continuousOn
  have hc₂ : ContinuousOn g₂ (Icc (0 : ℝ) 1) := hg₂.continuousOn
  -- a point of `(0, 1)` where `P(s g₂) ≠ 0`
  obtain ⟨x₀, hx₀, hPx₀⟩ : ∃ x₀ ∈ Ioo (0 : ℝ) 1, P.eval (s * g₂ x₀) ≠ 0 := by
    obtain ⟨x, hx, x', hx', hne⟩ := exists_ne_of_nonconst hg₂ hg₂c zero_lt_one le_rfl le_rfl
    have hinf := infinite_image_of_ne (g := fun x => s * g₂ x) isPreconnected_Ioo
      (continuousOn_const.mul (hc₂.mono Ioo_subset_Icc_self)) hx hx'
      (by simpa [hs] using hne)
    by_contra hall
    push Not at hall
    refine hinf ((P.roots.toFinset.finite_toSet).subset ?_)
    rintro _ ⟨y, hy, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hP).mpr (hall y hy)
  -- a neighbourhood of `x₀` in `(0, 1)` where `P(s g₂) ≠ 0`
  have hcont : ContinuousAt (fun x => P.eval (s * g₂ x)) x₀ :=
    (P.continuous.continuousAt).comp
      (continuousAt_const.mul ((hg₂ x₀ (Ioo_subset_Icc_self hx₀)).continuousAt))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont.eventually (isOpen_ne.mem_nhds hPx₀))
  obtain ⟨hx0, hx1⟩ := hx₀
  set a := max 0 (x₀ - ε / 2)
  set b := min 1 (x₀ + ε / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : Ioo a b ⊆ {x | x ∈ Icc (0 : ℝ) 1 ∧ P.eval (s * g₂ x) ≠ 0} := by
    intro x hx
    have h1 : 0 ≤ x := (le_max_left _ _).trans hx.1.le
    have h2 : x ≤ 1 := hx.2.le.trans (min_le_left _ _)
    refine ⟨⟨h1, h2⟩, hball x ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right 0 (x₀ - ε / 2)).trans_lt hx.1]
    · linarith [hx.2.trans_le (min_le_right 1 (x₀ + ε / 2))]
  obtain ⟨y, hy, y', hy', hne⟩ := exists_ne_of_nonconst hg₁ hg₁c hab (le_max_left _ _)
    (min_le_left _ _)
  exact (infinite_image_of_ne isPreconnected_Ioo (hc₁.mono fun x hx =>
    (hsub hx).1) hy hy' hne).mono (image_mono hsub)

/-! ### Lemma `na-lem:several` for two rows -/

/-- The coefficient space for the row of `u₂` at the scale `t` of the row of `u₁`. -/
noncomputable def coefSpace (σ : ℝ → ℝ) (Q : ℝ[X]) (g₁ : ℝ → ℝ) (W₀ V : Submodule ℝ (ℝ → ℝ))
    (t : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  W₀ ⊔ V ⊔ Submodule.span ℝ {fun _ => 1} ⊔ Submodule.span ℝ {fun x => Q.eval (σ (t * g₁ x))}
    ⊔ Submodule.span ℝ {fun x => σ (t * g₁ x)}
    ⊔ V.map (LinearMap.mulLeft ℝ (fun x => deriv σ (t * g₁ x)))

instance coefSpace_finite (σ : ℝ → ℝ) (Q : ℝ[X]) (g₁ : ℝ → ℝ) (W₀ V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ W₀] [Module.Finite ℝ V] (t : ℝ) :
    Module.Finite ℝ (coefSpace σ Q g₁ W₀ V t) := by
  unfold coefSpace
  infer_instance

theorem coefSpace_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (Q : ℝ[X]) {g₁ : ℝ → ℝ}
    (hg₁ : g₁ ∈ An (Icc (0 : ℝ) 1)) {W₀ V : Submodule ℝ (ℝ → ℝ)} (hW₀ : W₀ ≤ An (Icc (0 : ℝ) 1))
    (hV : V ≤ An (Icc (0 : ℝ) 1)) (t : ℝ) : coefSpace σ Q g₁ W₀ V t ≤ An (Icc (0 : ℝ) 1) := by
  refine sup_le (sup_le (sup_le (sup_le (sup_le hW₀ hV) ?_) ?_) ?_) ?_
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun _ _ => analyticAt_const)
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr fun x hx => ?_)
    exact (AnalyticOnNhd.eval_polynomial Q _ (mem_univ _)).comp (comp_mem_An hσ hg₁ t x hx)
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (comp_mem_An hσ hg₁ t))
  · rintro _ ⟨v, hv, rfl⟩
    exact (deriv_comp_mem_An hσ hg₁ _).mul (hV hv)

/-- The target space `ℝ P₂(s g₂) + P₁(s g₂) V`. -/
noncomputable def tgtSpace {σ : ℝ → ℝ} (A : RelCore σ) (g₂ : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ))
    (s : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun x => A.P2.eval (s * g₂ x)}
    ⊔ V.map (LinearMap.mulLeft ℝ (fun x => A.P1.eval (s * g₂ x)))

instance tgtSpace_finite {σ : ℝ → ℝ} (A : RelCore σ) (g₂ : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ V] (s : ℝ) : Module.Finite ℝ (tgtSpace A g₂ V s) := by
  unfold tgtSpace
  infer_instance

/-- **Lemma `na-lem:several` for two rows** (with the repairs described in the module
docstring). Let `P₂ σ' + P₁ σ + P₀ = 0` (`RelCore`, equation `na-eq:R`), let `g₁, g₂` be
analytic near `[0, 1]` and not constant there, and let `W₀, V` be finite-dimensional spaces of
functions analytic near `[0, 1]`. Suppose that for all `(t, s)` in a box
`Q(σ(t g₁)) σ(s g₂) = w + α₁ σ(t g₁) + σ'(t g₁) y₁ + α₂ σ(s g₂) + σ'(s g₂) y₂` on `[0, 1]`
with `w ∈ W₀`, `y₁, y₂ ∈ V` and constants `α₁, α₂`. Then `Q ∘ σ` is a polynomial. -/
theorem several_rows {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelCore σ) (Q : ℝ[X])
    {g₁ g₂ : ℝ → ℝ} (hg₁ : g₁ ∈ An (Icc (0 : ℝ) 1))
    (hg₁c : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g₁ x = c) (hg₂ : g₂ ∈ An (Icc (0 : ℝ) 1))
    (hg₂c : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g₂ x = c) (W₀ V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ W₀] [Module.Finite ℝ V] (hW₀ : W₀ ≤ An (Icc (0 : ℝ) 1))
    (hV : V ≤ An (Icc (0 : ℝ) 1)) {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂) (hs : s₁ < s₂)
    (hmem : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Ioo s₁ s₂, ∃ w ∈ W₀, ∃ y₁ ∈ V, ∃ y₂ ∈ V, ∃ α₁ α₂ : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, Q.eval (σ (t * g₁ x)) * σ (s * g₂ x)
        = w x + α₁ * σ (t * g₁ x) + deriv σ (t * g₁ x) * y₁ x + α₂ * σ (s * g₂ x)
          + deriv σ (s * g₂ x) * y₂ x) :
    ∃ T : ℝ[X], ∀ z, Q.eval (σ z) = T.eval z := by
  -- the scales `t_n → t₁` of the row of `u₁`
  set tn : ℕ → ℝ := fun n => t₁ + (t₂ - t₁) / ((n : ℝ) + 2) with htn
  have htn_mem : ∀ n, tn n ∈ Ioo t₁ t₂ := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 < (t₂ - t₁) / ((n : ℝ) + 2) := div_pos (by linarith) hpos
    have h2 : (t₂ - t₁) / ((n : ℝ) + 2) < t₂ - t₁ := by
      rw [div_lt_iff₀ hpos]
      have : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
      nlinarith
    exact ⟨by simp only [htn]; linarith, by simp only [htn]; linarith⟩
  have htn_tendsto : Tendsto tn atTop (𝓝[≠] t₁) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (t₂ - t₁) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (t₂ - t₁)).comp
          (tendsto_add_atTop_nat 2)
        refine this.congr fun n => ?_
        simp
      simpa using (tendsto_const_nhds (x := t₁)).add h0
    · exact ne_of_gt (htn_mem n).1
  -- the good scales of the row of `u₂`
  set Pn : ℕ → ℝ → Prop := fun n s => ∀ α ∈ coefSpace σ Q g₁ W₀ V (tn n),
    ∀ y ∈ coefSpace σ Q g₁ W₀ V (tn n), ∀ v ∈ coefSpace σ Q g₁ W₀ V (tn n),
      (∀ x ∈ Icc (0 : ℝ) 1, α x * σ (s * g₂ x) + y x * deriv σ (s * g₂ x) + v x = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, y x * A.P1.eval (s * g₂ x) = α x * A.P2.eval (s * g₂ x)
  have hPn : ∀ n s', ∀ᶠ s in 𝓝[≠] s', Pn n s := fun n s' =>
    sepRel_dense hσ A hg₂ hg₂c _ (coefSpace_le_An hσ Q hg₁ hW₀ hV (tn n)) s'
  have hJ : (Ioo s₁ s₂ ∩ {0}ᶜ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : Ioo s₁ s₂ ⊆ {0} := fun r hr => by
      by_contra h0
      exact (hne ▸ (⟨hr, h0⟩ : r ∈ Ioo s₁ s₂ ∩ {0}ᶜ) : r ∈ (∅ : Set ℝ))
    exact (Ioo_infinite hs) ((finite_singleton 0).subset hsub)
  obtain ⟨s₀, ⟨hs₀, hs₀0⟩, hgood⟩ :=
    exists_common_good hPn (isOpen_Ioo.inter isOpen_compl_singleton) hJ
  -- the membership along the row of `u₁`
  have hmemT : ∀ n, MemOn (tgtSpace A g₂ V s₀) (Icc (0 : ℝ) 1)
      (fun x => Q.eval (σ (tn n * g₁ x)) * A.P2.eval (s₀ * g₂ x)) := by
    intro n
    obtain ⟨w, hw, y₁, hy₁, y₂, hy₂, α₁, α₂, hrel⟩ := hmem (tn n) (htn_mem n) s₀ hs₀
    have hα : (fun x => Q.eval (σ (tn n * g₁ x))) - α₂ • (fun _ => (1 : ℝ))
        ∈ coefSpace σ Q g₁ W₀ V (tn n) := by
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _)))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    have hy : -y₂ ∈ coefSpace σ Q g₁ W₀ V (tn n) :=
      Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hy₂)))))
    have hv : -(w + α₁ • (fun x => σ (tn n * g₁ x)) + (fun x => deriv σ (tn n * g₁ x)) * y₁)
        ∈ coefSpace σ Q g₁ W₀ V (tn n) := by
      refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_sup_left (Submodule.mem_sup_left hw))))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _)))
      · exact Submodule.mem_sup_right ⟨y₁, hy₁, rfl⟩
    have hconc := hgood n _ hα _ hy _ hv (fun x hx => by
      have := hrel x hx
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply,
        smul_eq_mul, mul_one]
      linear_combination this)
    refine ⟨α₂ • (fun x => A.P2.eval (s₀ * g₂ x)) - (fun x => A.P1.eval (s₀ * g₂ x)) * y₂,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right ⟨y₂, hy₂, rfl⟩),
      fun x hx => ?_⟩
    have := hconc x hx
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, smul_eq_mul,
      mul_one] at this ⊢
    linear_combination -this
  have hfreq : ∃ᶠ t in 𝓝[≠] t₁, MemOn (tgtSpace A g₂ V s₀) (Icc (0 : ℝ) 1)
      (fun x => (fun z => Q.eval (σ z)) (t * g₁ x) * A.P2.eval (s₀ * g₂ x)) :=
    htn_tendsto.frequently (Frequently.of_forall hmemT)
  have hf : AnalyticOnNhd ℝ (fun z => Q.eval (σ z)) univ := fun z _ =>
    (AnalyticOnNhd.eval_polynomial Q _ (mem_univ _)).comp (hσ z (mem_univ _))
  obtain ⟨T, hT, -⟩ := exists_poly_of_frequently hf hfreq
    (infinite_image_ne_zero hg₁ hg₁c hg₂ hg₂c A.hP2 hs₀0)
  exact ⟨T, hT⟩

end NonPoly

end ConservationLaws
