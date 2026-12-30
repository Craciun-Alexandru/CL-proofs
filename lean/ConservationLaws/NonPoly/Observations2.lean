/-
The first observation of the case "`R ∉ 𝒯` without biases" in the proof of Theorem
`app-thm:nonpoly` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), at depth
`j ≥ 2`.

Let `φ` belong to a pair of constants `(A₀, B₀)` at a neuron `v` of the layer `j = m + 2`, and
let `u_i` be the pre-activations of the layer `j - 1`. The paper applies Lemma `na-lem:sep` to the
identity `F^x φ = A₀ + t B₀` and obtains `F_i^x φ = -R(u_i(x)) ∂_{ω_i} φ / ω_i`, which is
equation `na-eq:lift` with `n_i = ω_i² / 2`; by Lemma `na-lem:lift` the function `φ` is
constant.

* `sep_layer`: Lemma `na-lem:sep` applied to the row of `u_i`. With `R = -P₂/P₁` (`RelData`):
  `ω_i P₁(u_i(x)) F_i^x φ = ∂_{ω_i} φ · P₂(u_i(x))` for all parameters of the open set and all
  inputs, provided `u_i` is not constant in `x`. The paper says "for almost every parameter";
  here the row of `u_i` is scaled by `s → 1`, Lemma `na-lem:sep` holds for all `s ≠ 1` near `1`
  (`sepRel_dense`), and the identity passes to the limit `s = 1` by continuity.
* `lift_row`: the change of variables `n_i = ω_i² / 2` and Lemma `na-lem:lift` (`lift_net`):
  if `R` is not exact at the layer `j - 1`, then `∂_{ω_i} φ = 0`.
* `ExactAt.const_eq_zero_of_layer_succ`: **the first observation for `j ≥ 2`**.
-/
import ConservationLaws.NonPoly.Observations
import ConservationLaws.NonPoly.LiftNet
import ConservationLaws.NonPoly.Several
import ConservationLaws.NonPoly.LawSplit

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Analyticity in the input -/

theorem not_biased_false (v : LayeredVertex d) : ¬ (layered d False).biased v := fun hb => hb.1

/-- A variation of `u_v` is analytic in the input. -/
theorem analyticAt_fderiv_pa_input {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {wb : Prop}
    (θ g : (layered d wb).Param) (v : LayeredVertex d) (x₀ : ℝ) :
    AnalyticAt ℝ (fun x => fderiv ℝ (fun θ' => pa σ θ' x v) θ g) x₀ :=
  Graph.analyticAt_curve_dpre hσ θ (c := fun ξ _ => ξ) (fun _ _ => analyticAt_id) g v x₀

/-- The variation space consists of analytic functions. -/
theorem varSp_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {wb : Prop}
    (θ : (layered d wb).Param) (v : LayeredVertex d) (S : Set ℝ) : varSp σ θ v ≤ An S := by
  rintro w ⟨g, rfl⟩ x _
  exact analyticAt_fderiv_pa_input hσ θ g v x

/-- An analytic function on `ℝ` which vanishes on `[0, 1]` vanishes. -/
theorem eq_zero_of_Icc {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0) (x : ℝ) : f x = 0 := by
  have hev : ∀ᶠ y in 𝓝 (1 / 2 : ℝ), f y = 0 := by
    filter_upwards [Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)] with y hy
    exact h0 y hy
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ _) hev
    (mem_univ x)

/-- Two analytic functions on `ℝ` which agree on a nonempty open set agree. -/
theorem eq_of_isOpen {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) (hfg : ∀ x ∈ J, f x = g x) (x : ℝ) :
    f x = g x := by
  obtain ⟨x₀, hx₀⟩ := hJne
  have hev : f =ᶠ[𝓝 x₀] g := by
    filter_upwards [hJ.mem_nhds hx₀] with y hy using hfg y hy
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ _) hev
    (mem_univ x)

/-- An analytic function on `ℝ` which is not constant is not constant on `[0, 1]`. -/
theorem not_const_Icc {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hnc : ∃ x x', f x ≠ f x') :
    ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, f x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨x, x', hxx⟩ := hnc
  have h0 := eq_zero_of_Icc (f := fun y => f y - c) (hf.sub analyticOnNhd_const)
    (fun y hy => by simp [hc y hy])
  have h1 := h0 x
  have h2 := h0 x'
  exact hxx (by linarith)

/-! ### The expansion of `F^x φ` -/

/-- **`F^x φ` at a neuron of the layer `m + 2`, without biases**:
`F^x φ = ∑_i (∂_{ω_i} φ · σ(u_i(x)) + ω_i σ'(u_i(x)) F_i^x φ)`, with `F_i^x φ = du_i(∇φ)`. -/
theorem fderiv_gradient_pa_expand {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    (φ : (layered d False).Param → ℝ) (θ : (layered d False).Param) (x : ℝ) {m : ℕ}
    (hm : m + 1 + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩)) :
    fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ)
      = ∑ i : Fin (d ⟨m + 1, by omega⟩),
          (Graph.weight (∇ φ θ) ⟨⟨m + 1, by omega⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * σ (pa σ θ x ⟨⟨m + 1, by omega⟩, i⟩)
            + Graph.weight θ ⟨⟨m + 1, by omega⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
              * (deriv σ (pa σ θ x ⟨⟨m + 1, by omega⟩, i⟩)
                * fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨m + 1, by omega⟩, i⟩) θ (∇ φ θ))) := by
  rw [fderiv_gradient_comm, fderiv_pa_succ hσ hd θ (∇ φ θ) x hm j,
    Graph.bias_of_not_biased _ (not_biased_false _), add_zero]
  simp only [show m + 1 ≠ 0 from Nat.succ_ne_zero m, ↓reduceIte]

/-! ### Lemma `na-lem:sep` for the rows of a layer -/

/-- A space of functions of `x` which contains the terms `∂_{ω_k} φ · σ(u_k)` and
`ω_k σ'(u_k) F_k^x φ` of `F^x φ` for all neurons `k` of the layer `L`, the constants, and the
variations of all `u_k`, at every parameter which differs from `θ` only in one row of the layer
`L` and in the layers above it (the row of `u_i` itself enters through its variations only). -/
noncomputable def sepSpace (σ : ℝ → ℝ) (θ : (layered d False).Param) (L : Fin (h + 1)) :
    Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ => (1 : ℝ)} ⊔ ⨆ k : Fin (d L),
    (Submodule.span ℝ {fun x => σ (pa σ θ x ⟨L, k⟩)}
      ⊔ (varSp σ θ ⟨L, k⟩).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pa σ θ x ⟨L, k⟩)))
      ⊔ varSp σ θ ⟨L, k⟩)

instance (σ : ℝ → ℝ) (θ : (layered d False).Param) (L : Fin (h + 1)) :
    Module.Finite ℝ (sepSpace σ θ L) := by
  unfold sepSpace
  infer_instance

theorem sepSpace_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ : (layered d False).Param)
    (L : Fin (h + 1)) (S : Set ℝ) : sepSpace σ θ L ≤ An S := by
  refine sup_le ?_ (iSup_le fun k => sup_le (sup_le ?_ ?_) (varSp_le_An hσ θ _ S))
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun _ _ => analyticAt_const)
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun y _ =>
      (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ y))
  · rintro _ ⟨w, hw, rfl⟩ y hy
    exact ((hσ.deriv _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ y)).mul
      (varSp_le_An hσ θ _ S hw y hy)

/-- A function satisfying a relation `na-eq:R` with `1, σ` independent over the polynomials is
not a polynomial. -/
theorem RelData.not_isPoly {σ : ℝ → ℝ} (A : RelData σ) : ¬ AnalyticStatement.IsPoly σ := by
  rintro ⟨P, rfl⟩
  have h := A.hind ![P, -1] (Eventually.of_forall fun z => by simp [Fin.sum_univ_two, f2])
  have := congrFun h 1
  simp at this

/-- **Third observation** (`PolyComp.lean`): if `R = -P₂/P₁` is a polynomial of degree at least
two and `Q(σ) = T` for polynomials `Q`, `T`, then `Q` is constant. -/
theorem RelData.natDegree_eq_zero_of_eval_comp {σ : ℝ → ℝ} (A : RelData σ)
    (hσ : Differentiable ℝ σ) {R : ℝ[X]} (hR : 2 ≤ R.natDegree) (hRP : A.P2 = -(R * A.P1))
    {Q T : ℝ[X]} (hQT : ∀ z, Q.eval (σ z) = T.eval z) : Q.natDegree = 0 :=
  NonPoly.natDegree_eq_zero_of_eval_comp (P₀ := A.P0) hσ A.not_isPoly A.hP1 hR
    (fun z => by
      have := A.hrel z
      rw [hRP] at this
      simp only [eval_neg, eval_mul] at this
      linear_combination -this) hQT

/-- **Lemma `na-lem:sep` applied to the row of `u_i`**, case `na-eq:R` (`RelData`,
`R = -P₂/P₁`). Let `F^x φ = c(θ)` at a neuron `v` of the layer `m + 2`, for all parameters of an
open set `O` and all inputs, and let `u_i` (a neuron of the layer `m + 1`) be not constant in
`x` at `θ ∈ O`. Then `ω_i F_i^x φ · P₁(u_i(x)) = ∂_{ω_i} φ · P₂(u_i(x))` at `θ`, for all `x`.
That is `F_i^x φ = -R(u_i(x)) ∂_{ω_i} φ / ω_i` where `P₁(u_i(x)) ≠ 0` and `ω_i ≠ 0`. -/
theorem sep_layer {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hm : m + 1 + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩))
    {O : Set (layered d False).Param} (hO : IsOpen O) {φ : (layered d False).Param → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ O) (c : (layered d False).Param → ℝ)
    (hid : ∀ θ ∈ O, ∀ x, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm⟩, j⟩) θ) = c θ)
    (hm1 : m + 1 < h + 1) (i : Fin (d ⟨m + 1, hm1⟩)) {θ : (layered d False).Param} (hθ : θ ∈ O)
    (hnc : ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩)
    (x : ℝ) :
    Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ (∇ φ θ)
        * A.P1.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
      = Graph.weight (∇ φ θ) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        * A.P2.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩) := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  set vi : LayeredVertex d := ⟨⟨m + 1, hm1⟩, i⟩ with hvi
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm⟩, j⟩ with hv
  set F : (layered d False).Param → ℝ → ℝ := fun θ' y =>
    Graph.weight θ' vi v * fderiv ℝ (fun θ'' => pa σ θ'' y vi) θ' (∇ φ θ')
        * A.P1.eval (pa σ θ' y vi)
      - Graph.weight (∇ φ θ') vi v * A.P2.eval (pa σ θ' y vi) with hF
  suffices hFx : F θ x = 0 by
    simp only [hF] at hFx
    linarith
  -- the scaled parameters
  have htend : Tendsto (fun s => scaleRow vi s θ) (𝓝[≠] (1 : ℝ)) (𝓝 θ) := by
    have := (continuous_scaleRow (wb := False) vi θ).tendsto 1
    rw [scaleRow_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  -- continuity of `F` in the parameter
  have hcont : ∀ y, ContinuousAt (fun θ' => F θ' y) θ := by
    intro y
    have hgr : ContinuousAt (fun θ' => ∇ φ θ') θ := by
      have h1 : ContinuousAt (fderiv ℝ φ) θ :=
        (hφ.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hθ)
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp h1
    have hpa : Continuous (fun θ' : (layered d False).Param => pa σ θ' y vi) :=
      Graph.continuous_pre hσs.continuous (fun _ => y) vi
    have hfd : Continuous (fderiv ℝ (fun θ' : (layered d False).Param => pa σ θ' y vi)) :=
      (Graph.contDiff_pre hσs (fun _ => y) vi).continuous_fderiv (by simp)
    have hw : ∀ a b : LayeredVertex d,
        Continuous (fun θ' : (layered d False).Param => Graph.weight θ' a b) :=
      fun a b => (Graph.contDiff_weight (n := 0) a b).continuous
    exact (((hw vi v).continuousAt.mul (hfd.continuousAt.clm_apply hgr)).mul
      ((A.P1.continuous.comp hpa).continuousAt)).sub
      (((hw vi v).continuousAt.comp hgr).mul ((A.P2.continuous.comp hpa).continuousAt))
  -- Lemma `na-lem:sep` for the scales `s ≠ 1` near `1`
  have hg : (fun y => pa σ θ y vi) ∈ An (Icc (0 : ℝ) 1) := fun y _ =>
    analyticAt_pa_input hσ θ vi y
  have hgc := not_const_Icc (fun y _ => analyticAt_pa_input hσ θ vi y) hnc
  have hsep := sepRelI_dense hσ A hg hgc (sepSpace σ θ ⟨m + 1, hm1⟩)
    (sepSpace_le_An hσ θ ⟨m + 1, hm1⟩ _) 1
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow vi s θ ∈ O := htend.eventually (hO.mem_nhds hθ)
  have hs0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1, F (scaleRow vi s θ) y = 0 := by
    filter_upwards [hsep, hO', hs0] with s hs hsO hs0
    set θs := scaleRow vi s θ with hθs
    have hpai : ∀ y, pa σ θs y vi = s * pa σ θ y vi := fun y =>
      pa_scaleRow σ (not_biased_false vi) s θ y
    have hagree : ∀ k, k ≠ i → ∀ idx, InNet (⟨⟨m + 1, hm1⟩, k⟩ : LayeredVertex d) idx →
        θs idx = θ idx := by
      intro k hk idx hidx
      rw [hθs, scaleRow_apply, ite_eq_right_iff]
      intro ht
      exfalso
      rcases hidx with hlt | heq
      · rw [ht] at hlt
        exact lt_irrefl _ hlt
      · rw [ht] at heq
        exact hk (by simpa [hvi] using heq.symm)
    have hwt : ∀ k, Graph.weight θs ⟨⟨m + 1, hm1⟩, k⟩ v = Graph.weight θ ⟨⟨m + 1, hm1⟩, k⟩ v := by
      intro k
      unfold Graph.weight
      split_ifs with hav
      · rw [hθs, scaleRow_apply, ite_eq_right_iff]
        intro ht
        exfalso
        have h1 : v = vi := ht
        have h2 := congrArg (fun w : LayeredVertex d => w.1.val) h1
        simp [hv, hvi] at h2
      · rfl
    have hrel : ∀ y, ∑ k : Fin (d ⟨m + 1, hm1⟩),
        (Graph.weight (∇ φ θs) ⟨⟨m + 1, hm1⟩, k⟩ v * σ (pa σ θs y ⟨⟨m + 1, hm1⟩, k⟩)
        + Graph.weight θs ⟨⟨m + 1, hm1⟩, k⟩ v * (deriv σ (pa σ θs y ⟨⟨m + 1, hm1⟩, k⟩)
          * fderiv ℝ (fun θ' => pa σ θ' y ⟨⟨m + 1, hm1⟩, k⟩) θs (∇ φ θs))) = c θs := by
      intro y
      rw [← fderiv_gradient_pa_expand hσd hd φ θs y hm j]
      exact hid θs hsO y
    set W := Graph.weight (∇ φ θs) vi v with hW
    have hα : (fun _ : ℝ => W) ∈ sepSpace σ θ ⟨m + 1, hm1⟩ := by
      have e : (fun _ : ℝ => W) = W • (fun _ : ℝ => (1 : ℝ)) := by
        funext y
        simp
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    set yy : ℝ → ℝ := fun y =>
      Graph.weight θ vi v * fderiv ℝ (fun θ' => pa σ θ' y vi) θs (∇ φ θs) with hyy
    have hyyS : yy ∈ sepSpace σ θ ⟨m + 1, hm1⟩ := by
      have h1 : yy ∈ varSp σ θs vi :=
        ⟨Graph.weight θ vi v • ∇ φ θs, by
          funext y
          simp [varMap, yy]⟩
      have h2 := varSp_scaleRow_le hσs (not_biased_false vi) hs0 θ h1
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_sup_right h2))
    set vv : ℝ → ℝ := fun y => ∑ k ∈ Finset.univ.erase i,
        (Graph.weight (∇ φ θs) ⟨⟨m + 1, hm1⟩, k⟩ v * σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩)
          + deriv σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩)
            * (Graph.weight θ ⟨⟨m + 1, hm1⟩, k⟩ v
              * fderiv ℝ (fun θ' => pa σ θ' y ⟨⟨m + 1, hm1⟩, k⟩) θ (∇ φ θs)))
        - c θs with hvv
    have hvvS : vv ∈ sepSpace σ θ ⟨m + 1, hm1⟩ := by
      have e : vv = (∑ k ∈ Finset.univ.erase i,
          (Graph.weight (∇ φ θs) ⟨⟨m + 1, hm1⟩, k⟩ v • (fun y => σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩))
            + (LinearMap.mulLeft ℝ (fun y => deriv σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩)))
              (varMap σ θ ⟨⟨m + 1, hm1⟩, k⟩ (Graph.weight θ ⟨⟨m + 1, hm1⟩, k⟩ v • ∇ φ θs))))
          - c θs • (fun _ : ℝ => (1 : ℝ)) := by
        funext y
        simp only [hvv, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          LinearMap.mulLeft_apply, Pi.mul_apply]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp [varMap]
        · ring
      rw [e]
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ => Submodule.add_mem _ ?_ ?_)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_sup_left
          (Submodule.mem_sup_left (Submodule.smul_mem _ _
            (Submodule.mem_span_singleton_self _)))))
      · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_sup_left
          (Submodule.mem_sup_right ⟨_, ⟨_, rfl⟩, rfl⟩)))
    have hrelI : ∀ y ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => W) y * σ (s * pa σ θ y vi)
        + yy y * deriv σ (s * pa σ θ y vi) + vv y = 0 := by
      intro y _
      have h1 := hrel y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have h2 : ∀ k ∈ Finset.univ.erase i,
          (Graph.weight (∇ φ θs) ⟨⟨m + 1, hm1⟩, k⟩ v * σ (pa σ θs y ⟨⟨m + 1, hm1⟩, k⟩)
            + Graph.weight θs ⟨⟨m + 1, hm1⟩, k⟩ v * (deriv σ (pa σ θs y ⟨⟨m + 1, hm1⟩, k⟩)
              * fderiv ℝ (fun θ' => pa σ θ' y ⟨⟨m + 1, hm1⟩, k⟩) θs (∇ φ θs)))
          = (Graph.weight (∇ φ θs) ⟨⟨m + 1, hm1⟩, k⟩ v * σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩)
            + deriv σ (pa σ θ y ⟨⟨m + 1, hm1⟩, k⟩)
              * (Graph.weight θ ⟨⟨m + 1, hm1⟩, k⟩ v
                * fderiv ℝ (fun θ' => pa σ θ' y ⟨⟨m + 1, hm1⟩, k⟩) θ (∇ φ θs))) := by
        intro k hk
        have hk' : k ≠ i := Finset.ne_of_mem_erase hk
        rw [pa_congr σ y _ (hagree k hk'), fderiv_pa_congr σ y _ (hagree k hk'), hwt k]
        ring
      rw [Finset.sum_congr rfl h2, hpai, hwt i] at h1
      simp only [hvv, hyy, hW]
      linear_combination h1
    have hconc := hs _ hα _ hyyS _ hvvS hrelI
    intro y hy
    have h3 := hconc y hy
    simp only [hF, hpai]
    rw [show Graph.weight θs vi v = Graph.weight θ vi v from hwt i]
    simp only [hyy, hW] at h3
    linear_combination h3
  -- the limit `s → 1`
  have hIcc : ∀ y ∈ Icc (0 : ℝ) 1, F θ y = 0 := by
    intro y hy
    have h1 : Tendsto (fun s => F (scaleRow vi s θ) y) (𝓝[≠] (1 : ℝ)) (𝓝 (F θ y)) :=
      (hcont y).tendsto.comp htend
    have h2 : (fun s => F (scaleRow vi s θ) y) =ᶠ[𝓝[≠] (1 : ℝ)] fun _ => 0 := by
      filter_upwards [hev] with s hs using hs y hy
    exact tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  -- analytic continuation in the input
  have han : AnalyticOnNhd ℝ (fun y => F θ y) univ := by
    intro y _
    simp only [hF]
    exact ((analyticAt_const.mul (analyticAt_fderiv_pa_input hσ θ _ vi y)).mul
      ((AnalyticOnNhd.eval_polynomial A.P1 _ (mem_univ _)).comp
        (analyticAt_pa_input hσ θ vi y))).sub
      (analyticAt_const.mul ((AnalyticOnNhd.eval_polynomial A.P2 _ (mem_univ _)).comp
        (analyticAt_pa_input hσ θ vi y)))
  exact eq_zero_of_Icc han hIcc x

/-! ### The change of variables `n_i = ω_i² / 2` -/

/-- The projection onto the parameters of the first `k` weight layers. -/
noncomputable def lowProj (k : ℕ) : (layered d False).Param →L[ℝ] (layered d False).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 fun i => if Low k i then θ i else 0
      map_add' := fun θ θ' => by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c θ => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

theorem lowProj_apply (k : ℕ) (θ : (layered d False).Param) (i : (layered d False).Index) :
    lowProj k θ i = if Low k i then θ i else 0 := by
  simp [lowProj]

section lift

variable {m : ℕ} (hm : m + 1 + 1 < h + 1) (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩))

/-- The coordinate of the weight `ω_i` of the edge from the neuron `i` of the layer `m + 1` to
the neuron `j` of the layer `m + 2`. -/
def obsIdx (i : Fin (d ⟨m + 1, hm1⟩)) : (layered d False).Index :=
  Sum.inl ⟨(⟨⟨m + 1, hm1⟩, i⟩, ⟨⟨m + 1 + 1, hm⟩, j⟩), rfl⟩

theorem eIdx_injective : Function.Injective (obsIdx (d := d) hm hm1 j) := by
  intro i i' h'
  have h1 := congrArg (fun e : (layered d False).Edge => e.1.1) (Sum.inl_injective h')
  simp only at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

theorem not_low_obsIdx (i : Fin (d ⟨m + 1, hm1⟩)) : ¬ Low (m + 1) (obsIdx (d := d) hm hm1 j i) := by
  intro hl
  have : m + 1 + 1 ≤ m + 1 := hl
  omega

theorem weight_eq_obsIdx (θ : (layered d False).Param) (i : Fin (d ⟨m + 1, hm1⟩)) :
    Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ = θ (obsIdx hm hm1 j i) :=
  weight_eq_apply θ ⟨(⟨⟨m + 1, hm1⟩, i⟩, ⟨⟨m + 1 + 1, hm⟩, j⟩), rfl⟩

/-- The parameter with the rows of the first `m + 1` layers of `p.1`, the weights
`ω_i = ε_i √(2 n_i)` into `j`, and all other entries of `c`. -/
noncomputable def psi (c : (layered d False).Param) (ε : Fin (d ⟨m + 1, hm1⟩) → ℝ)
    (p : (layered d False).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩))) :
    (layered d False).Param :=
  lowProj (m + 1) p.1
    + (c - lowProj (m + 1) c
      - ∑ i, c (obsIdx hm hm1 j i) • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ))
    + ∑ i, (ε i * √(2 * p.2 i)) • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)

theorem psi_low (c : (layered d False).Param) (ε : Fin (d ⟨m + 1, hm1⟩) → ℝ)
    (p : (layered d False).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)))
    {k : (layered d False).Index} (hk : Low (m + 1) k) : psi hm hm1 j c ε p k = p.1 k := by
  have hne : ∀ i, k ≠ obsIdx hm hm1 j i := fun i he => not_low_obsIdx hm hm1 j i (he ▸ hk)
  simp [psi, lowProj_apply, hk, hne]

theorem psi_eIdx (c : (layered d False).Param) (ε : Fin (d ⟨m + 1, hm1⟩) → ℝ)
    (p : (layered d False).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)))
    (i : Fin (d ⟨m + 1, hm1⟩)) : psi hm hm1 j c ε p (obsIdx hm hm1 j i) = ε i * √(2 * p.2 i) := by
  have hinj := eIdx_injective (d := d) hm hm1 j
  simp [psi, lowProj_apply, not_low_obsIdx hm hm1 j i, Pi.single_apply, hinj.eq_iff]

theorem psi_self (c : (layered d False).Param) (ε : Fin (d ⟨m + 1, hm1⟩) → ℝ)
    (n : EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)))
    (hn : ∀ i, ε i * √(2 * n i) = c (obsIdx hm hm1 j i)) : psi hm hm1 j c ε (c, n) = c := by
  simp only [psi, hn]
  abel

/-- The derivative of `psi` on the set where all `n_i > 0`. -/
theorem hasFDerivAt_psi (c : (layered d False).Param) (ε : Fin (d ⟨m + 1, hm1⟩) → ℝ)
    (p : (layered d False).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)))
    (hp : ∀ i, 0 < p.2 i) :
    HasFDerivAt (psi hm hm1 j c ε)
      ((lowProj (m + 1)).comp (ContinuousLinearMap.fst ℝ _ _)
        + ∑ i, ((ε i / √(2 * p.2 i)) • ((EuclideanSpace.proj i).comp
          (ContinuousLinearMap.snd ℝ _ _))).smulRight
            (EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ))) p := by
  have h1 : HasFDerivAt (fun p : (layered d False).Param × EuclideanSpace ℝ
      (Fin (d ⟨m + 1, hm1⟩)) => lowProj (m + 1) p.1)
      ((lowProj (m + 1)).comp (ContinuousLinearMap.fst ℝ _ _)) p :=
    (lowProj (m + 1)).hasFDerivAt.comp p hasFDerivAt_fst
  have h3 : ∀ i, HasFDerivAt (fun p : (layered d False).Param × EuclideanSpace ℝ
      (Fin (d ⟨m + 1, hm1⟩)) =>
        (ε i * √(2 * p.2 i)) • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ))
      (((ε i / √(2 * p.2 i)) • ((EuclideanSpace.proj i).comp
          (ContinuousLinearMap.snd ℝ _ _))).smulRight
            (EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ))) p := by
    intro i
    have hq : HasFDerivAt (fun p : (layered d False).Param × EuclideanSpace ℝ
        (Fin (d ⟨m + 1, hm1⟩)) => 2 * p.2 i)
        ((2 : ℝ) • ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _))) p := by
      have := (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (layered d False).Param
          (EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩))))).hasFDerivAt (x := p)).const_mul 2
      simpa using this
    have hne : 2 * p.2 i ≠ 0 := by have := hp i; positivity
    have hs := ((Real.hasDerivAt_sqrt hne).comp_hasFDerivAt p hq).const_mul (ε i)
    refine (hs.smul_const (EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    have hr : √(2 * p.2 i) ≠ 0 := Real.sqrt_ne_zero'.mpr (by have := hp i; positivity)
    simp only [ContinuousLinearMap.smulRight_apply]
    congr 1
    simp
    field_simp
  have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h3 i
  have h2 := hasFDerivAt_const (𝕜 := ℝ) (c - lowProj (m + 1) c
    - ∑ i, c (obsIdx hm hm1 j i) • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)) p
  have h5 := (h1.add h2).add h4
  rw [add_zero] at h5
  exact h5

end lift

theorem low_of_inNet_row {m : ℕ} {hm1 : m + 1 < h + 1} {i : Fin (d ⟨m + 1, hm1⟩)}
    {k : (layered d False).Index} (hk : InNet (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) k) :
    Low (m + 1) k := by
  rcases hk with hk | hk
  · exact le_of_lt hk
  · show (tgt k).1.val ≤ m + 1
    rw [hk]

/-- **Lemma `na-lem:lift` after the change of variables `n_i = ω_i² / 2`.** Let `φ` be smooth on
an open set `O` and satisfy the conclusion of `sep_layer` there, let the induction hypothesis
hold at the neurons of the layer `m + 1`, and let `R = -P₂/P₁` not be exact there in the cleared
form `ExactCl`. Then `∂_{ω_i} φ = 0` at every point of `O` at which all weights `ω_i` into `j`
are nonzero. -/
theorem lift_row {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩)) {O : Set (layered d False).Param}
    (hO : IsOpen O) {φ : (layered d False).Param → ℝ} (hφ : ContDiffOn ℝ ∞ φ O)
    (hlaw : ∀ i, NoLawAt False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d))
    (hR : ∀ i, ¬ ExactCl False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) A.P1 (-A.P2))
    (hsep : ∀ θ ∈ O, ∀ i x,
      Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) θ (∇ φ θ)
          * A.P1.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩)
        = Graph.weight (∇ φ θ) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
          * A.P2.eval (pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩))
    {θ₀ : (layered d False).Param} (hθ₀ : θ₀ ∈ O)
    (hw : ∀ i, Graph.weight θ₀ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0)
    (i : Fin (d ⟨m + 1, hm1⟩)) :
    Graph.weight (∇ φ θ₀) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ = 0 := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact A.not_isPoly ⟨C c, funext fun z => by simp [hc z]⟩
  set ε : Fin (d ⟨m + 1, hm1⟩) → ℝ := fun i => if 0 < θ₀ (obsIdx hm hm1 j i) then 1 else -1
    with hε
  have hε2 : ∀ i, ε i ^ 2 = 1 := fun i => by
    simp only [hε]
    split_ifs <;> norm_num
  set ψ := psi hm hm1 j θ₀ ε with hψ
  set Pos : Set ((layered d False).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩))) :=
    {p | ∀ i, 0 < p.2 i} with hPosdef
  have hPos : IsOpen Pos := by
    have e : Pos = ⋂ i, {p | 0 < p.2 i} := by
      ext p
      simp [Pos]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)
  have hψc : ContDiffOn ℝ ∞ ψ Pos := by
    intro p hp
    have hp' : ∀ i, 0 < p.2 i := hp
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun p : (layered d False).Param
        × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)) => lowProj (m + 1) p.1) p :=
      ((lowProj (m + 1)).contDiff.comp contDiff_fst).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun p : (layered d False).Param
        × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)) =>
          ∑ i, (ε i * √(2 * p.2 i)) • EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)) p := by
      refine ContDiffAt.sum fun i _ => ?_
      have hne : 2 * p.2 i ≠ 0 := by have := hp' i; positivity
      have hq : ContDiffAt ℝ ∞ (fun p : (layered d False).Param
          × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)) => 2 * p.2 i) p :=
        (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
          contDiff_snd)).contDiffAt
      exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt hne).comp p hq)).smul
        (contDiffAt_const (c := EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ)))
    exact (h1.add contDiffAt_const).add h3
  set W := Pos ∩ ψ ⁻¹' O with hWdef
  have hW : IsOpen W := hψc.continuousOn.isOpen_inter_preimage hPos hO
  set Φ := φ ∘ ψ with hΦdef
  have hΦ : ContDiffOn ℝ 1 Φ W :=
    (hφ.comp (hψc.mono inter_subset_left) (fun p hp => hp.2)).of_le (by simp)
  -- the derivative of `Φ`
  have hfd : ∀ p ∈ W, ∀ q, fderiv ℝ Φ p q = fderiv ℝ φ (ψ p)
      (((lowProj (m + 1)).comp (ContinuousLinearMap.fst ℝ (layered d False).Param
          (EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩))))
        + ∑ i, ((ε i / √(2 * p.2 i)) • ((EuclideanSpace.proj i).comp
          (ContinuousLinearMap.snd ℝ (layered d False).Param
            (EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)))))).smulRight
            (EuclideanSpace.single (obsIdx hm hm1 j i) (1 : ℝ))) q) := by
    intro p hp q
    have hφd : DifferentiableAt ℝ φ (ψ p) :=
      (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hp.2)
    rw [(hφd.hasFDerivAt.comp p (hasFDerivAt_psi hm hm1 j θ₀ ε p hp.1)).fderiv]
    rfl
  have hfd1 : ∀ p ∈ W, ∀ g, fderiv ℝ Φ p (g, 0) = fderiv ℝ φ (ψ p) (lowProj (m + 1) g) := by
    intro p hp g
    rw [hfd p hp]
    simp
  have hfd2 : ∀ p ∈ W, ∀ i, fderiv ℝ Φ p (0, EuclideanSpace.single i 1)
      = ε i / √(2 * p.2 i) * fderiv ℝ φ (ψ p) (EuclideanSpace.single (obsIdx hm hm1 j i) 1) := by
    intro p hp i
    rw [hfd p hp]
    simp
  -- the hypotheses of `lift_net`
  have hhigh : ∀ p ∈ W, ∀ k, ¬ Low (m + 1) k →
      fderiv ℝ Φ p (EuclideanSpace.single k 1, 0) = 0 := by
    intro p hp k hk
    rw [hfd1 p hp]
    have e : lowProj (m + 1) (EuclideanSpace.single k (1 : ℝ)) = 0 := by
      ext k'
      rw [lowProj_apply]
      split_ifs with hk'
      · have : k' ≠ k := fun he => hk (he ▸ hk')
        simp [this]
      · rfl
    rw [e, map_zero]
  have hann : ∀ p ∈ W, ∀ i x,
      A.P1.eval (pa σ p.1 x ⟨⟨m + 1, hm1⟩, i⟩)
          * fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) p.1, 0)
        = -((-A.P2).eval (pa σ p.1 x ⟨⟨m + 1, hm1⟩, i⟩)
          * fderiv ℝ Φ p (0, EuclideanSpace.single i 1)) := by
    intro p hp i x
    have hagree : ∀ k, InNet (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) k → ψ p k = p.1 k :=
      fun k hk => psi_low hm hm1 j θ₀ ε p (low_of_inNet_row hk)
    have hpa : pa σ p.1 x ⟨⟨m + 1, hm1⟩, i⟩ = pa σ (ψ p) x ⟨⟨m + 1, hm1⟩, i⟩ :=
      (pa_congr σ x _ hagree).symm
    have hgr : ∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) p.1
        = ∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) (ψ p) :=
      (gradient_pa_congr σ x _ hagree).symm
    have hlow : lowProj (m + 1) (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) (ψ p))
        = ∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) (ψ p) := by
      ext k
      rw [lowProj_apply]
      split_ifs with hk
      · rfl
      · exact (gradient_pa_apply_eq_zero hσd _ x _ fun hin => hk (low_of_inNet_row hin)).symm
    have hr : 0 < √(2 * p.2 i) := Real.sqrt_pos.mpr (by have : 0 < p.2 i := hp.1 i; positivity)
    have hs := hsep (ψ p) hp.2 i x
    rw [weight_eq_obsIdx hm hm1 j, psi_eIdx, fderiv_gradient_comm] at hs
    have hW' : Graph.weight (∇ φ (ψ p)) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩
        = fderiv ℝ φ (ψ p) (EuclideanSpace.single (obsIdx hm hm1 j i) 1) := by
      rw [weight_eq_obsIdx hm hm1 j, fderiv_single_eq]
    rw [hW'] at hs
    rw [hfd1 p hp, hfd2 p hp, hpa, hgr, hlow]
    have he := hε2 i
    set F := fderiv ℝ φ (ψ p) (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, i⟩) (ψ p))
    set a1 := A.P1.eval (pa σ (ψ p) x ⟨⟨m + 1, hm1⟩, i⟩)
    set r := √(2 * p.2 i)
    rw [eval_neg]
    field_simp
    linear_combination (ε i) * hs - a1 * F * r * he
  rcases lift_net hσ hc hd hd0 hm1 A.hP1 (-A.P2) hlaw hW hΦ hhigh hann with hv | ⟨i', hi'⟩
  · set n₀ : EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)) :=
      WithLp.toLp 2 fun i => θ₀ (obsIdx hm hm1 j i) ^ 2 / 2 with hn₀
    have hwi : ∀ i, θ₀ (obsIdx hm hm1 j i) ≠ 0 := fun i => by
      rw [← weight_eq_obsIdx hm hm1 j]
      exact hw i
    have hn : ∀ i, ε i * √(2 * n₀ i) = θ₀ (obsIdx hm hm1 j i) := by
      intro i
      have e : 2 * n₀ i = θ₀ (obsIdx hm hm1 j i) ^ 2 := by
        simp only [hn₀]
        ring
      rw [e, Real.sqrt_sq_eq_abs]
      simp only [hε]
      split_ifs with hpos
      · rw [abs_of_pos hpos, one_mul]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) (hwi i))]
        ring
    have hp₀ : ((θ₀, n₀) : (layered d False).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm1⟩)))
        ∈ W := by
      refine ⟨fun i => ?_, ?_⟩
      · show 0 < n₀ i
        simp only [hn₀]
        have := hwi i
        positivity
      · show ψ (θ₀, n₀) ∈ O
        rw [hψ, psi_self hm hm1 j θ₀ ε n₀ hn]
        exact hθ₀
    have h1 := hv _ hp₀ (EuclideanSpace.single i 1)
    rw [hfd2 _ hp₀, show ψ (θ₀, n₀) = θ₀ from psi_self hm hm1 j θ₀ ε n₀ hn] at h1
    have hne : ε i / √(2 * n₀ i) ≠ 0 := by
      have h2 : ε i ≠ 0 := fun h0 => by simpa [h0] using hε2 i
      have h3 : √(2 * n₀ i) ≠ 0 := by
        rw [Real.sqrt_ne_zero']
        simp only [hn₀]
        have := hwi i
        positivity
      exact div_ne_zero h2 h3
    rw [weight_eq_obsIdx hm hm1 j, ← fderiv_single_eq]
    exact (mul_eq_zero.mp h1).resolve_left hne
  · exact absurd hi' (hR i')

/-! ### The first observation -/

/-- The parameters at which all weights from the layer `m + 1` into `j` are nonzero and all
pre-activations of the layer `m + 1` are nonconstant in `x` form a dense open set. -/
theorem isOpen_dense_good {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩)) :
    IsOpen (⋂ i : Fin (d ⟨m + 1, hm1⟩),
      ({θ : (layered d False).Param |
          Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0}
        ∩ {θ | ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩})) ∧
    Dense (⋂ i : Fin (d ⟨m + 1, hm1⟩),
      ({θ : (layered d False).Param |
          Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0}
        ∩ {θ | ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩})) := by
  have hw : ∀ i : Fin (d ⟨m + 1, hm1⟩), Continuous (fun θ : (layered d False).Param =>
      Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩) :=
    fun i => (Graph.contDiff_weight (n := 0) _ _).continuous
  have h1o : ∀ i : Fin (d ⟨m + 1, hm1⟩), IsOpen {θ : (layered d False).Param |
      Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0} :=
    fun i => isOpen_ne_fun (hw i) continuous_const
  have h2o : ∀ i : Fin (d ⟨m + 1, hm1⟩), IsOpen {θ : (layered d False).Param |
      ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩} :=
    fun i => isOpen_nonconst_comp (Ψ := id) hσ.continuous continuous_id _
  have h1d : ∀ i : Fin (d ⟨m + 1, hm1⟩), Dense {θ : (layered d False).Param |
      Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0} := by
    intro i
    have han : AnalyticOnNhd ℝ (fun θ : (layered d False).Param =>
        Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩) univ := by
      intro θ _
      have e : (fun θ : (layered d False).Param =>
          Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩)
          = ⇑(Graph.weightL (G := layered d False) ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩) := by
        funext θ
        simp
      rw [e]
      exact ContinuousLinearMap.analyticAt _ _
    refine dense_ne_zero han (e₀ := onesParam) ?_
    rw [weight_onesParam, ite_eq_left (show (layered d False).adj ⟨⟨m + 1, hm1⟩, i⟩
      ⟨⟨m + 1 + 1, hm⟩, j⟩ from rfl)]
    exact one_ne_zero
  have h2d : ∀ i : Fin (d ⟨m + 1, hm1⟩), Dense {θ : (layered d False).Param |
      ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩} := fun i =>
    dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i (e₀ := onesParam)
      (fun _ _ => rfl)
  exact ⟨isOpen_iInter_of_finite fun i => (h1o i).inter (h2o i),
    dense_iInter_of_isOpen (fun i => (h1o i).inter (h2o i))
      fun i => (h1d i).inter_of_isOpen_left (h2d i) (h1o i)⟩

/-- **First observation of the case "`R ∉ 𝒯` without biases", depth `j = m + 2 ≥ 2`.** Assume
`na-eq:R` (`RelData`, `R = -P₂/P₁`), let the scalar networks ending at the neurons of the layer
`m + 1` have only constant laws (`NoLawAt`), and let `R` not be exact at these neurons in the
cleared form `ExactCl` (`P₁(u) F^x φ = -P₂(u)`). If a pair of constants `(A₀, B₀)` is exact at a
neuron of the layer `m + 2` of a network without biases, then `A₀ = B₀ = 0`. -/
theorem ExactAt.const_eq_zero_of_layer_succ {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (A : RelData σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1)
    (hlaw : ∀ i, NoLawAt False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d))
    (hR : ∀ i, ¬ ExactCl False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) A.P1 (-A.P2))
    (j : Fin (d ⟨m + 1 + 1, hm⟩)) {A₀ B₀ : ℝ}
    (hex : ExactAt False σ ⟨⟨m + 1 + 1, hm⟩, j⟩ (fun _ => A₀) (fun _ => B₀)) :
    A₀ = 0 ∧ B₀ = 0 := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hσd : Differentiable ℝ σ := hσs.differentiable (by simp)
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact A.not_isPoly ⟨C c, funext fun z => by simp [hc z]⟩
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm⟩, j⟩ with hv
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩ := hex
  obtain ⟨hGo, hGd⟩ := isOpen_dense_good hσ hc hd hd0 hm hm1 j
  set G := ⋂ i : Fin (d ⟨m + 1, hm1⟩),
      ({θ : (layered d False).Param |
          Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ ⟨⟨m + 1 + 1, hm⟩, j⟩ ≠ 0}
        ∩ {θ | ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩}) with hGdef
  have hG : ∀ θ ∈ G, ∀ i, Graph.weight θ ⟨⟨m + 1, hm1⟩, i⟩ v ≠ 0 ∧
      ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, i⟩ := fun θ hθ i =>
    mem_iInter.mp hθ i
  set O' := O ∩ G with hO'def
  have hO'o : IsOpen O' := hO.inter hGo
  have hO'ne : O'.Nonempty := hGd.inter_open_nonempty O hO hOne
  have hφ' : ContDiffOn ℝ ∞ φ O' := hφ.mono inter_subset_left
  -- the identity for all inputs
  have hid' : ∀ θ ∈ O', ∀ x, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)
      = A₀ + tw θ v * B₀ := fun θ hθ x =>
    eq_of_isOpen (f := fun x => fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ))
      (g := fun _ => A₀ + tw θ v * B₀) (fun y _ => analyticAt_fderiv_gradient_pa hσ φ θ v y)
      analyticOnNhd_const hJ hJne (fun x hx => hid θ hθ.1 x hx) x
  -- Lemma `na-lem:sep` and Lemma `na-lem:lift`
  have hsep := fun θ (hθ : θ ∈ O') i x => sep_layer hσ A hd hm j hO'o hφ'
    (fun θ => A₀ + tw θ v * B₀) hid' hm1 i hθ (hG θ hθ.2 i).2 x
  have hzero : ∀ θ ∈ O', ∀ i, Graph.weight (∇ φ θ) ⟨⟨m + 1, hm1⟩, i⟩ v = 0 :=
    fun θ hθ i => lift_row hσ A hd hd0 hm hm1 j hO'o hφ' hlaw hR hsep hθ
      (fun i => (hG θ hθ.2 i).1) i
  -- hence `F^x φ = 0`
  have hF : ∀ θ ∈ O', A₀ + tw θ v * B₀ = 0 := by
    intro θ hθ
    rw [← hid' θ hθ 0, fderiv_gradient_pa_expand hσd hd φ θ 0 hm j]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ∀ y, A.P1.eval (pa σ θ y ⟨⟨m + 1, hm1⟩, i⟩)
        * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' y ⟨⟨m + 1, hm1⟩, i⟩) θ) = 0 := by
      intro y
      have h2 := hsep θ hθ i y
      rw [hzero θ hθ i, zero_mul] at h2
      rw [fderiv_gradient_comm]
      have hw := (hG θ hθ.2 i).1
      rcases mul_eq_zero.mp h2 with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 hw
        · rw [h5, mul_zero]
      · rw [h4, zero_mul]
    have h6 := fderiv_gradient_eq_zero_of_mul hσ A.hP1 φ θ _ (hG θ hθ.2 i).2 h1 0
    rw [fderiv_gradient_comm] at h6
    rw [hzero θ hθ i, h6]
    ring
  -- `t` is not constant on `O'`
  obtain ⟨θ₀, hθ₀⟩ := hO'ne
  have htw : 0 < tw θ₀ v := by
    unfold tw
    have i₀ : Fin (d ⟨m + 1, hm1⟩) := ⟨0, hd _⟩
    have h1 : Graph.weight θ₀ ⟨⟨m + 1, hm1⟩, i₀⟩ v ^ 2
        ≤ ∑ a, Graph.weight θ₀ a v ^ 2 :=
      Finset.single_le_sum (f := fun a => Graph.weight θ₀ a v ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ _)
    have h2 : 0 < Graph.weight θ₀ ⟨⟨m + 1, hm1⟩, i₀⟩ v ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hG θ₀ hθ₀.2 i₀).1))
    linarith
  set I := {s : ℝ | scaleRow v s θ₀ ∈ O'} with hI
  have hIo : IsOpen I := hO'o.preimage (continuous_scaleRow v θ₀)
  have h1I : (1 : ℝ) ∈ I := by
    simp only [hI, mem_ofPred_eq, scaleRow_one]
    exact hθ₀
  obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.mp hIo 1 h1I
  have hsI : 1 + δ / 2 ∈ I := hδI (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith)
  have e0 := hF θ₀ hθ₀
  have e1 := hF _ hsI
  rw [tw_scaleRow] at e1
  have hB : B₀ = 0 := by
    have h1 : ((1 + δ / 2) ^ 2 - 1) * tw θ₀ v * B₀ = 0 := by linear_combination e1 - e0
    have hne : ((1 + δ / 2) ^ 2 - 1) * tw θ₀ v ≠ 0 := by
      have : 0 < (1 + δ / 2) ^ 2 - 1 := by nlinarith
      positivity
    exact (mul_eq_zero.mp h1).resolve_left hne
  refine ⟨?_, hB⟩
  rw [hB, mul_zero, add_zero] at e0
  exact e0

end NonPoly

end ConservationLaws
