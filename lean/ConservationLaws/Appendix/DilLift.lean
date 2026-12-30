/-
Lemma `na-lem:lift` (Lifting) of the subsection on the laws of nonpolynomial activations
(`appendix/c-no-laws.tex`), first case, for the neurons `u_1, …, u_d` of a layer `k ≥ 1` of a
layered network with scalar input.

The equation `na-eq:lift`, `F_i^x Φ = -R(u_i(x)) ∂_{n_i} Φ`, is assumed as in the paper, with
`R = R₁/R₂` and at every input `x` at which `R(u_i(x))` is defined. Exactness of `R` at depth `k`
is `NonPoly.ExactDepth` with the pair `(R, 0)`.

* `cleared_of_lift`: equation `na-eq:lift` with the denominator cleared,
  `R₂(u_i(x)) F_i^x Φ = -R₁(u_i(x)) ∂_{n_i} Φ`, holds for all `x` and all points. First for the
  parameters at which `u_i` is not constant in `x` (the zeros of `R₂(u_i(x))` are isolated), then
  everywhere by density of these parameters and continuity.
* `lift_const_of_not_exactDepth`: the first case of the lemma: if `R` is not exact at depth `k`,
  then `Φ` is constant.
-/
import ConservationLaws.NonPoly.LiftNet
import ConservationLaws.NonPoly.PairsExact
import ConservationLaws.Appendix.DilSep

namespace ConservationLaws

namespace Appendix

namespace DilLift

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial LiftTL NonPoly

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- Equation `na-eq:lift` with `R = R₁ / R₂`, assumed where `R(u_i(x))` is defined, gives the
equation with the denominator cleared at every point and every input. -/
theorem cleared_of_lift {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1)
    {R₁ R₂ : ℝ[X]} (hR₂ : R₂ ≠ 0)
    {W : Set ((layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)))} (hW : IsOpen W)
    {Φ : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ W)
    (hann : ∀ p ∈ W, ∀ i x, R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) ≠ 0 →
      fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
        = -(R₁.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) / R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ Φ p (0, EuclideanSpace.single i 1))) :
    ∀ p ∈ W, ∀ i x,
      R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
        = -(R₁.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ Φ p (0, EuclideanSpace.single i 1)) := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hpa : ∀ x (v : LayeredVertex d),
      ContDiff ℝ ∞ (fun θ : (layered d wb).Param => pa σ θ x v) :=
    fun x v => Graph.contDiff_pre hσs (fun _ => x) v
  -- the defect of the cleared equation
  let G : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) →
      Fin (d ⟨m + 1, hm⟩) → ℝ → ℝ := fun p i x =>
    R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
        * fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
      + R₁.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) * fderiv ℝ Φ p (0, EuclideanSpace.single i 1)
  -- step 1: at parameters at which `u_i` is not constant in `x`
  have hstep1 : ∀ p ∈ W, ∀ i, (∃ x x', pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩ ≠ pa σ p.1 x' ⟨⟨m + 1, hm⟩, i⟩)
      → ∀ x, G p i x = 0 := by
    intro p hp i hnc
    let L : (layered d wb).Param →L[ℝ] ℝ :=
      (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ _ _)
    have hL : ∀ x, fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
        = fderiv ℝ (fun θ => L θ) p.1 (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1) := by
      intro x
      rw [L.fderiv]
      rfl
    have hu : Continuous (fun x => pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) :=
      continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ p.1 _ x).continuousAt
    have hGc : Continuous (G p i) := by
      have h1 : Continuous fun x =>
          fderiv ℝ (fun θ => L θ) p.1 (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1) :=
        continuous_iff_continuousAt.mpr fun x =>
          (analyticAt_fderiv_gradient_pa hσ (fun θ => L θ) p.1 _ x).continuousAt
      have e : G p i = fun x => R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ (fun θ => L θ) p.1 (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1)
          + R₁.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
            * fderiv ℝ Φ p (0, EuclideanSpace.single i 1) := by
        funext x
        simp only [G, hL x]
      rw [e]
      exact ((R₂.continuous.comp hu).mul h1).add ((R₁.continuous.comp hu).mul continuous_const)
    have hfa : AnalyticOnNhd ℝ (fun x => R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)) univ :=
      fun x _ => (AnalyticOnNhd.eval_polynomial R₂ _ (mem_univ _)).comp
        (analyticAt_pa_input hσ p.1 _ x)
    obtain ⟨x₀, hx₀⟩ := NonPoly.exists_eval_ne_zero hR₂ hu hnc
    intro x
    refine DilSep.eq_zero_of_mul_eq_zero isOpen_univ isPreconnected_univ hGc.continuousOn hfa
      ⟨x₀, mem_univ _, hx₀⟩ (fun y _ => ?_) x (mem_univ x)
    by_cases hy : R₂.eval (pa σ p.1 y ⟨⟨m + 1, hm⟩, i⟩) = 0
    · rw [hy, mul_zero]
    · have h1 := hann p hp i y hy
      have h2 : G p i y = 0 := by
        simp only [G, h1]
        field_simp
        ring
      rw [h2, zero_mul]
  -- step 2: everywhere, by density and continuity
  intro p hp i x
  have hGc : ContinuousOn (fun q => G q i x) W := by
    have hfd : ContinuousOn (fderiv ℝ Φ) W := hΦ.continuousOn_fderiv_of_isOpen hW le_rfl
    have hu : Continuous (fun q : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) =>
        pa σ q.1 x ⟨⟨m + 1, hm⟩, i⟩) := (hpa x _).continuous.comp continuous_fst
    have hgr : Continuous (fun q : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩))
        => ((∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) q.1,
          (0 : EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)))))) :=
      ((contDiff_gradient_of_contDiff (hpa x _)).continuous.comp continuous_fst).prodMk
        continuous_const
    exact ((R₂.continuous.comp hu).continuousOn.mul (hfd.clm_apply hgr.continuousOn)).add
      ((R₁.continuous.comp hu).continuousOn.mul (hfd.clm_apply continuousOn_const))
  have hN : Dense {θ : (layered d wb).Param |
      ∃ x x', pa σ θ x ⟨⟨m + 1, hm⟩, i⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm⟩, i⟩} :=
    dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm i
      (e₀ := onesParam) (fun _ _ => rfl)
  have hzero : G p i x = 0 := by
    by_contra hne
    have ho := hGc.isOpen_inter_preimage hW (isOpen_compl_singleton (x := (0 : ℝ)))
    obtain ⟨q, ⟨hqW, hqne⟩, hqN⟩ := (hN.prod dense_univ).inter_open_nonempty _ ho ⟨p, hp, hne⟩
    exact hqne (hstep1 q hqW i hqN.1 x)
  simp only [G] at hzero
  linarith

/-- **Lemma `na-lem:lift`, first case.** Suppose that the scalar networks ending at the neurons
`u_1, …, u_d` of layer `k = m + 1` have only constant laws, and let `R = R₁ / R₂`. Let `Φ(θ', n)`,
`n ∈ ℝ^d`, be a `C¹` function on a connected open set, independent of the parameters above
layer `k`, with `F_i^x Φ = -R(u_i(x)) ∂_{n_i} Φ` for all `i` and all `x` at which `R(u_i(x))` is
defined (equation `na-eq:lift`). If `R` is not exact at depth `k`, then `Φ` is constant. -/
theorem lift_const_of_not_exactDepth {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1)
    (hlaw : ∀ i, NoLawAt wb σ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d))
    {R₁ R₂ : ℝ[X]} (hR₂ : R₂ ≠ 0)
    {W : Set ((layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)))} (hW : IsOpen W)
    (hWc : IsPreconnected W)
    {Φ : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ W)
    (hhigh : ∀ p ∈ W, ∀ j, ¬ Low (m + 1) j → fderiv ℝ Φ p (EuclideanSpace.single j 1, 0) = 0)
    (hann : ∀ p ∈ W, ∀ i x, R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) ≠ 0 →
      fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
        = -(R₁.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩) / R₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ Φ p (0, EuclideanSpace.single i 1)))
    (hnex : ¬ ExactDepth (d := d) wb σ (m + 1) (fun z => R₁.eval z / R₂.eval z) (fun _ => 0)) :
    ∀ p ∈ W, ∀ q ∈ W, Φ p = Φ q := by
  have hcl := cleared_of_lift hσ hc hd hd0 hm hR₂ hW hΦ hann
  have hannT : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p
      (transLift (liftField σ R₂ ⟨m + 1, hm⟩) (liftVert σ R₁ ⟨m + 1, hm⟩) k p) = 0 := by
    rintro p hp (⟨i, x⟩ | ⟨j, hj⟩)
    · simp only [transLift, liftField, liftVert]
      rw [fderiv_prod_smul, hcl p hp i x]
      ring
    · exact hhigh p hp j hj
  rcases lift_net hσ hc hd hd0 hm hR₂ R₁ hlaw hW hΦ hhigh hcl with hv | ⟨i, hex⟩
  · have : Nonempty (LiftIdx d wb ⟨m + 1, hm⟩) := ⟨Sum.inl (⟨0, hd _⟩, 0)⟩
    intro p hp q hq
    exact NonPoly.lift_const (onlyConstLaws_liftField hσ hc hd hd0 hm hR₂ hlaw) hW hWc hΦ hannT hv hp hq
  · refine absurd ⟨hm, i, hex.exactAt hσ hc hd hd0 hm i hR₂ fun z _ hz => ?_⟩ hnex
    field_simp

end DilLift

end Appendix

end ConservationLaws
