/-
Lemma `na-lem:lift` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`) for the
neurons of one layer of a layered network with scalar input.

Let `u_1, …, u_d` be the pre-activations of a layer `k = m + 1 ≥ 1`, and suppose that the
induction hypothesis holds at every neuron of this layer, in the form `NoLawAt`: a `C¹` function
annihilated by the gradients `∇u_i(x)` for all `x` does not depend on the parameters of the
network ending at `u_i`. The rational function `R` of equation `na-eq:R` enters through a
representation `R = P₂ / P₁` with polynomials `P₁ ≠ 0` and `P₂`, and equation `na-eq:lift` is
used with its denominator cleared:

  `P₁(u_i(x)) · F_i^x Φ = -P₂(u_i(x)) · ∂_{n_i} Φ`.

The function `Φ(θ, n)` is defined on the whole parameter space times `ℝ^d`, and it is assumed
not to depend on the parameters of the layers above `k`; in the application these are fixed.

* `onlyConstLaws_liftField`: the fields `P₁(u_i(x)) ∇u_i(x)`, together with the coordinate fields
  of the parameters above layer `k`, have only constant laws.
* `ExactCl`: the cleared form of exactness, `P₁(u(x)) · F^x φ = P₂(u(x))` on a nonempty open set.
* `lift_net`: either `∂_n Φ = 0`, or `P₂ / P₁` is exact at a neuron of layer `k`.
-/
import ConservationLaws.NonPoly.Lift
import ConservationLaws.NonPoly.Generic
import ConservationLaws.Kernel.Var
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial LiftTL

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Smoothness and analyticity -/

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (∇ f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp h1

theorem contDiff_eval (P : ℝ[X]) : ContDiff ℝ ∞ (fun z : ℝ => P.eval z) := by
  have := P.contDiff_aeval (𝕜 := ℝ) ∞
  simpa [coe_aeval_eq_eval] using this

/-- `u_v(θ, x)` is analytic in the input `x`. -/
theorem analyticAt_pa_input {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (θ : (layered d wb).Param) (v : LayeredVertex d) (x₀ : ℝ) :
    AnalyticAt ℝ (fun x => pa σ θ x v) x₀ :=
  (Graph.analyticAt_curve_pre hσ θ (c := fun ξ _ => ξ) (fun _ _ => analyticAt_id) v x₀).1

/-- `F^x Φ = dΦ(∇u_v(x))` is analytic in the input `x`. -/
theorem analyticAt_fderiv_gradient_pa {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (H : (layered d wb).Param → ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) (x₀ : ℝ) :
    AnalyticAt ℝ (fun x => fderiv ℝ H θ (∇ (fun θ' => pa σ θ' x v) θ)) x₀ := by
  have e : (fun x => fderiv ℝ H θ (∇ (fun θ' => pa σ θ' x v) θ))
      = fun x => (layered d wb).dpre σ θ (fun _ => x) (∇ H θ) v := by
    funext x
    rw [fderiv_gradient_comm]
    rfl
  rw [e]
  exact Graph.analyticAt_curve_dpre hσ θ (c := fun ξ _ => ξ) (fun _ _ => analyticAt_id) _ v x₀

/-- A nonzero polynomial does not vanish identically along a continuous nonconstant function
on `ℝ`. -/
theorem exists_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) {g : ℝ → ℝ} (hg : Continuous g)
    (hnc : ∃ x x', g x ≠ g x') : ∃ x, P.eval (g x) ≠ 0 := by
  obtain ⟨x, x', hxx⟩ := hnc
  by_contra hall
  push Not at hall
  have hsub : Icc (min (g x) (g x')) (max (g x) (g x')) ⊆ (P.roots.toFinset : Set ℝ) := by
    intro z hz
    obtain ⟨y, hy⟩ : z ∈ range g := by
      rcases le_total (g x) (g x') with hl | hl
      · exact intermediate_value_univ x x' hg (by simpa [hl] using hz)
      · exact intermediate_value_univ x' x hg (by simpa [hl] using hz)
    rw [← hy]
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hP).mpr (hall y)
  have hlt : min (g x) (g x') < max (g x) (g x') := by
    rcases lt_or_gt_of_ne hxx with hl | hl
    · simp [hl, hl.le]
    · simp [hl, hl.le]
  exact (Icc_infinite hlt) ((P.roots.toFinset.finite_toSet).subset hsub)

/-- **Clearing the denominator.** If `x ↦ u_v(θ, x)` is not constant and
`P(u_v(θ, x)) · F^x H = 0` for all `x`, with `P ≠ 0`, then `F^x H = 0` for all `x`. -/
theorem fderiv_gradient_eq_zero_of_mul {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {P : ℝ[X]}
    (hP : P ≠ 0) (H : (layered d wb).Param → ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d)
    (hnc : ∃ x x', pa σ θ x v ≠ pa σ θ x' v)
    (hann : ∀ x, P.eval (pa σ θ x v) * fderiv ℝ H θ (∇ (fun θ' => pa σ θ' x v) θ) = 0)
    (x : ℝ) : fderiv ℝ H θ (∇ (fun θ' => pa σ θ' x v) θ) = 0 := by
  set g : ℝ → ℝ := fun x => fderiv ℝ H θ (∇ (fun θ' => pa σ θ' x v) θ) with hg
  have hgc : Continuous g :=
    continuous_iff_continuousAt.mpr fun x => (analyticAt_fderiv_gradient_pa hσ H θ v x).continuousAt
  have hfa : AnalyticOnNhd ℝ (fun x => P.eval (pa σ θ x v)) univ := fun x _ =>
    (AnalyticOnNhd.eval_polynomial P _ (mem_univ _)).comp (analyticAt_pa_input hσ θ v x)
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hP
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ v x).continuousAt) hnc
  have hdense := dense_ne_zero hfa hx₀
  have hsub : {x | P.eval (pa σ θ x v) ≠ 0} ⊆ {x | g x = 0} := fun x hx =>
    (mul_eq_zero.mp (hann x)).resolve_left hx
  have hcl : IsClosed {x | g x = 0} := isClosed_eq hgc continuous_const
  have := hcl.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at this
  exact this (mem_univ x)

/-! ### The fields -/

/-- The parameters of the first `k` weight layers. -/
def Low (k : ℕ) (j : (layered d wb).Index) : Prop := (tgt j).1.val ≤ k

/-- The index set of the fields for the layer `k`: a neuron of layer `k` and an input, or a
parameter above layer `k`. -/
abbrev LiftIdx (d : Fin (h + 1) → ℕ) (wb : Prop) (k : Fin (h + 1)) :=
  (Fin (d k) × ℝ) ⊕ {j : (layered d wb).Index // ¬ Low k.val j}

/-- The fields `P₁(u_i(x)) ∇u_i(x)`, and the coordinate fields of the parameters above
layer `k`. -/
noncomputable def liftField (σ : ℝ → ℝ) (P₁ : ℝ[X]) (k : Fin (h + 1)) :
    LiftIdx d wb k → (layered d wb).Param → (layered d wb).Param
  | Sum.inl (i, x) => fun θ => P₁.eval (pa σ θ x ⟨k, i⟩) • ∇ (fun θ' => pa σ θ' x ⟨k, i⟩) θ
  | Sum.inr j => fun _ => EuclideanSpace.single j.1 1

/-- The vertical parts `P₂(u_i(x)) e_i` of the lifted fields. -/
noncomputable def liftVert (σ : ℝ → ℝ) (P₂ : ℝ[X]) (k : Fin (h + 1)) :
    LiftIdx d wb k → (layered d wb).Param → EuclideanSpace ℝ (Fin (d k))
  | Sum.inl (i, x) => fun θ => P₂.eval (pa σ θ x ⟨k, i⟩) • EuclideanSpace.single i 1
  | Sum.inr _ => fun _ => 0

/-- **The induction hypothesis gives only constant laws** for the fields of a layer
`k = m + 1`. -/
theorem onlyConstLaws_liftField {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1)
    {P₁ : ℝ[X]} (hP₁ : P₁ ≠ 0) (hlaw : ∀ i, NoLawAt wb σ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d)) :
    OnlyConstLaws (liftField (d := d) (wb := wb) σ P₁ ⟨m + 1, hm⟩) := by
  intro U hU hUc H hH hann
  have hdiff : DifferentiableOn ℝ H U := hH.differentiableOn one_ne_zero
  have hpart : ∀ θ ∈ U, ∀ j, fderiv ℝ H θ (EuclideanSpace.single j 1) = 0 := by
    intro θ hθ j
    by_cases hj : Low (m + 1) j
    · obtain ⟨i, hi⟩ : ∃ i, InNet (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d) j := by
        rcases lt_or_eq_of_le hj with hlt | heq
        · exact ⟨⟨0, hd _⟩, Or.inl hlt⟩
        · revert heq
          generalize ht : tgt j = t
          obtain ⟨⟨ℓ, hℓ⟩, a⟩ := t
          intro heq
          simp only at heq
          subst heq
          exact ⟨a, Or.inr ht⟩
      set N := {θ' : (layered d wb).Param |
        ∃ x x', pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩ ≠ pa σ θ' x' ⟨⟨m + 1, hm⟩, i⟩} with hN
      have hNo : IsOpen N :=
        isOpen_nonconst_comp (Ψ := id) hσ.continuous continuous_id _
      have hNd : Dense N :=
        dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm i
          (e₀ := onesParam) (fun _ _ => rfl)
      have hannN : ∀ θ' ∈ U ∩ N, ∀ x : ℝ,
          fderiv ℝ H θ' (∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm⟩, i⟩) θ') = 0 := by
        intro θ' hθ' x
        refine fderiv_gradient_eq_zero_of_mul hσ hP₁ H θ' _ hθ'.2 (fun x => ?_) x
        have := hann θ' hθ'.1 (Sum.inl (i, x))
        simp only [liftField] at this
        rwa [map_smul, smul_eq_mul] at this
      have hzero : ∀ θ' ∈ U ∩ N, fderiv ℝ H θ' (EuclideanSpace.single j 1) = 0 :=
        fun θ' hθ' => hlaw i (U ∩ N) (hU.inter hNo) H (hH.mono inter_subset_left) hannN θ' hθ' j hi
      by_contra hne
      have hcont : ContinuousOn (fun θ' => fderiv ℝ H θ' (EuclideanSpace.single j 1)) U :=
        (hH.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
      have ho := hcont.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ)))
      obtain ⟨θ', ⟨hθ'U, hθ'ne⟩, hθ'N⟩ := hNd.inter_open_nonempty _ ho ⟨θ, hθ, hne⟩
      exact hθ'ne (hzero θ' ⟨hθ'U, hθ'N⟩)
    · exact hann θ hθ (Sum.inr ⟨j, hj⟩)
  have hfd : EqOn (fderiv ℝ H) 0 U := fun θ hθ =>
    ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun _ ℝ).toBasis.ext fun j => by
      simpa using hpart θ hθ j)
  exact fun b hb b' hb' => hU.is_const_of_fderiv_eq_zero hUc hdiff hfd hb hb'

/-! ### The lift -/

/-- **Exactness with a cleared denominator**: `P₁(u(x)) · F^x φ = P₂(u(x))` for all `x`, with
`φ` smooth on a nonempty open set. Where `P₁(u(x)) ≠ 0` this says that `P₂ / P₁` is exact at
the neuron `v` in the sense of the paper. -/
def ExactCl (wb : Prop) (σ : ℝ → ℝ) (v : LayeredVertex d) (P₁ P₂ : ℝ[X]) : Prop :=
  ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧ ∃ φ : (layered d wb).Param → ℝ,
    ContDiffOn ℝ ∞ φ O ∧ ∀ θ ∈ O, ∀ x : ℝ,
      P₁.eval (pa σ θ x v) * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ) = P₂.eval (pa σ θ x v)

theorem fderiv_prod_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E × F →L[ℝ] ℝ) (a b : ℝ) (y : E) (z : F) :
    L (a • y, b • z) = a * L (y, 0) + b * L (0, z) := by
  have e : ((a • y, b • z) : E × F) = a • (y, 0) + b • (0, z) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Lemma `na-lem:lift` for one more layer.** Let the induction hypothesis hold at every
neuron of the layer `k = m + 1`, and let `Φ(θ, n)` be `C¹` on an open set `W`, independent of
the parameters above layer `k`, with
`P₁(u_i(x)) · F_i^x Φ = -P₂(u_i(x)) · ∂_{n_i} Φ` for all `i` and `x` (equation `na-eq:lift`
with `R = P₂ / P₁`). Then `∂_n Φ = 0` on `W`, or `P₂ / P₁` is exact at a neuron of layer `k`. -/
theorem lift_net {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1) {P₁ : ℝ[X]} (hP₁ : P₁ ≠ 0)
    (P₂ : ℝ[X]) (hlaw : ∀ i, NoLawAt wb σ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d))
    {W : Set ((layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)))} (hW : IsOpen W)
    {Φ : (layered d wb).Param × EuclideanSpace ℝ (Fin (d ⟨m + 1, hm⟩)) → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ W)
    (hhigh : ∀ p ∈ W, ∀ j, ¬ Low (m + 1) j → fderiv ℝ Φ p (EuclideanSpace.single j 1, 0) = 0)
    (hann : ∀ p ∈ W, ∀ i x,
      P₁.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ Φ p (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) p.1, 0)
        = -(P₂.eval (pa σ p.1 x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ Φ p (0, EuclideanSpace.single i 1))) :
    (∀ p ∈ W, ∀ η, fderiv ℝ Φ p (0, η) = 0) ∨
      ∃ i, ExactCl wb σ (⟨⟨m + 1, hm⟩, i⟩ : LayeredVertex d) P₁ P₂ := by
  have : Nonempty (LiftIdx d wb ⟨m + 1, hm⟩) := ⟨Sum.inl (⟨0, hd _⟩, 0)⟩
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hpa : ∀ x (v : LayeredVertex d),
      ContDiff ℝ ∞ (fun θ : (layered d wb).Param => pa σ θ x v) :=
    fun x v => Graph.contDiff_pre hσs (fun _ => x) v
  have hX : ∀ k, ContDiff ℝ ∞ (liftField (d := d) (wb := wb) σ P₁ ⟨m + 1, hm⟩ k) := by
    rintro (⟨i, x⟩ | j)
    · exact ((contDiff_eval P₁).comp (hpa x _)).smul (contDiff_gradient_of_contDiff (hpa x _))
    · exact contDiff_const
  have hρ : ∀ k, ContDiff ℝ ∞ (liftVert (d := d) (wb := wb) σ P₂ ⟨m + 1, hm⟩ k) := by
    rintro (⟨i, x⟩ | j)
    · exact ((contDiff_eval P₂).comp (hpa x _)).smul contDiff_const
    · exact contDiff_const
  have hannT : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p
      (transLift (liftField σ P₁ ⟨m + 1, hm⟩) (liftVert σ P₂ ⟨m + 1, hm⟩) k p) = 0 := by
    rintro p hp (⟨i, x⟩ | ⟨j, hj⟩)
    · simp only [transLift, liftField, liftVert]
      rw [fderiv_prod_smul, hann p hp i x]
      ring
    · exact hhigh p hp j hj
  rcases lift_vert_eq_zero_or_exact hX hρ
      (onlyConstLaws_liftField hσ hc hd hd0 hm hP₁ hlaw) hW hΦ hannT with
    hv | ⟨O, hO, hOne, l, hl, φ, hφ, hφX⟩
  · exact Or.inl hv
  right
  obtain ⟨i, hi⟩ : ∃ i, l (EuclideanSpace.single i 1) ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hl
    exact ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun _ ℝ).toBasis.ext fun i => by
      simpa using hne i)
  refine ⟨i, O, hO, hOne, fun θ => (l (EuclideanSpace.single i 1))⁻¹ * φ θ,
    contDiffOn_const.mul hφ, fun θ hθ x => ?_⟩
  have h1 := hφX (Sum.inl (i, x)) θ hθ
  simp only [liftField, liftVert, map_smul, smul_eq_mul] at h1
  have hφd : DifferentiableAt ℝ φ θ :=
    (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hθ)
  rw [fderiv_const_mul hφd, smul_apply, smul_eq_mul]
  calc P₁.eval (pa σ θ x ⟨⟨m + 1, hm⟩, i⟩)
        * ((l (EuclideanSpace.single i 1))⁻¹
          * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) θ))
      = (l (EuclideanSpace.single i 1))⁻¹ * (P₁.eval (pa σ θ x ⟨⟨m + 1, hm⟩, i⟩)
          * fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm⟩, i⟩) θ)) := by ring
    _ = (l (EuclideanSpace.single i 1))⁻¹ * (P₂.eval (pa σ θ x ⟨⟨m + 1, hm⟩, i⟩)
          * l (EuclideanSpace.single i 1)) := by rw [h1]
    _ = P₂.eval (pa σ θ x ⟨⟨m + 1, hm⟩, i⟩) := by field_simp

end NonPoly

end ConservationLaws
