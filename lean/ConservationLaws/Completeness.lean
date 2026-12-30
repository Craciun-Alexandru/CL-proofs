/-
Completeness from the kernel.
Paper: Proposition `prop:kernel` (sections/results.tex) = Theorem `app-thm:M`
(sections/appendix/a-setting.tex).

If conservation laws `H_1, …, H_m` have linearly independent gradients which span the kernel
`N(θ)` on a dense set, then every conservation law is locally a `C¹` function of
`H_1, …, H_m`. The proof follows the paper: the gradient of a law lies in the span of the
`∇H_j` everywhere (a closed condition), and in local coordinates `(H_1, …, H_m, y)` given by
the inverse function theorem the law does not depend on `y`.
-/
import ConservationLaws.Abstract
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology
open Set Filter Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- First step of the proof of Theorem `app-thm:M`: membership of `∇G` in the span of
linearly independent continuous vector fields is a closed condition, so it extends from a
dense subset of `U` to `U`. -/
theorem gradient_mem_span_of_dense {U S : Set E} (hU : IsOpen U) {m : ℕ} {H : Fin m → E → ℝ}
    (hH : ∀ j, ContDiffOn ℝ 1 (H j) U)
    (hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ) {G : E → ℝ}
    (hG : ContDiffOn ℝ 1 G U) (hS : U ⊆ closure S)
    (hspan : ∀ θ ∈ S, θ ∈ U → ∇ G θ ∈ Submodule.span ℝ (range fun j => ∇ (H j) θ))
    {θ : E} (hθ : θ ∈ U) : ∇ G θ ∈ Submodule.span ℝ (range fun j => ∇ (H j) θ) := by
  by_contra hne
  have hli' : LinearIndependent ℝ (Fin.cons (∇ G θ) fun j => ∇ (H j) θ : Fin (m + 1) → E) :=
    linearIndependent_finCons.mpr ⟨hli θ hθ, hne⟩
  have hcont : ContinuousAt
      (fun θ' => (Fin.cons (∇ G θ') fun j => ∇ (H j) θ' : Fin (m + 1) → E)) θ := by
    refine continuousAt_pi.mpr (Fin.cases ?_ fun j => ?_)
    · simpa using (Family.continuousOn_gradient hU hG).continuousAt (hU.mem_nhds hθ)
    · simpa using (Family.continuousOn_gradient hU (hH j)).continuousAt (hU.mem_nhds hθ)
  have hev : ∀ᶠ θ' in 𝓝 θ, θ' ∈ U ∧
      LinearIndependent ℝ (Fin.cons (∇ G θ') fun j => ∇ (H j) θ' : Fin (m + 1) → E) :=
    (hU.eventually_mem hθ).and
      (hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli'))
  obtain ⟨θ', hθ'S, hθ'U, hθ'li⟩ :=
    ((mem_closure_iff_frequently.mp (hS hθ)).and_eventually hev).exists
  exact (linearIndependent_finCons.mp hθ'li).2 (hspan θ' hθ'S hθ'U)

/-- Second step of the proof of Theorem `app-thm:M`, a statement of calculus: a `C¹` function
`G` whose gradient lies in the span of the linearly independent gradients of
`H_1, …, H_m` on an open set is locally a `C¹` function of `H_1, …, H_m`. -/
theorem exists_eq_comp_of_gradient_mem_span {U : Set E} (hU : IsOpen U) {m : ℕ}
    {H : Fin m → E → ℝ} (hH : ∀ j, ContDiffOn ℝ 1 (H j) U) {G : E → ℝ}
    (hG : ContDiffOn ℝ 1 G U)
    (hspan : ∀ θ ∈ U, ∇ G θ ∈ Submodule.span ℝ (range fun j => ∇ (H j) θ))
    {θ₀ : E} (hθ₀ : θ₀ ∈ U) (hli : LinearIndependent ℝ fun j => ∇ (H j) θ₀) :
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (Fin m → ℝ), IsOpen W ∧ ∃ Ψ : (Fin m → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun j => H j θ) ∈ W ∧ G θ = Ψ fun j => H j θ := by
  -- the coordinates `Φ = (H_1, …, H_m, π)`, with `π` the projection to `span{∇H_j(θ₀)}ᗮ`
  set L : Submodule ℝ E := Submodule.span ℝ (range fun j => ∇ (H j) θ₀) with hL
  let π : E →L[ℝ] Lᗮ := Lᗮ.orthogonalProjectionOnto
  let Hv : E → Fin m → ℝ := fun θ j => H j θ
  let Φ : E → (Fin m → ℝ) × Lᗮ := fun θ => (Hv θ, π θ)
  let A : E →L[ℝ] Fin m → ℝ := ContinuousLinearMap.pi fun j => fderiv ℝ (H j) θ₀
  let Φ' : E →L[ℝ] (Fin m → ℝ) × Lᗮ := A.prod π
  have hHat : ∀ j, ContDiffAt ℝ 1 (H j) θ₀ := fun j => (hH j).contDiffAt (hU.mem_nhds hθ₀)
  have hHstrict : ∀ j, HasStrictFDerivAt (H j) (fderiv ℝ (H j) θ₀) θ₀ := fun j =>
    (hHat j).hasStrictFDerivAt ((hHat j).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hΦstrict : HasStrictFDerivAt Φ Φ' θ₀ :=
    (hasStrictFDerivAt_pi.mpr hHstrict).prodMk π.hasStrictFDerivAt
  have hfd : ∀ (j : Fin m) (v : E), fderiv ℝ (H j) θ₀ v = ⟪∇ (H j) θ₀, v⟫ := fun j v =>
    (InnerProductSpace.toDual_symm_apply (x := v) (y := fderiv ℝ (H j) θ₀)).symm
  have hinj : Function.Injective Φ' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : A v = 0 := congrArg Prod.fst hv
    have h2 : π v = 0 := congrArg Prod.snd hv
    have hvL : v ∈ Lᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        rw [← hfd j v]
        exact congrFun h1 j
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
    have h3 : π v = ⟨v, hvL⟩ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hvL⟩
    rw [h3] at h2
    exact congrArg Subtype.val h2
  have hdim : finrank ℝ E = finrank ℝ ((Fin m → ℝ) × Lᗮ) := by
    have h1 : finrank ℝ L = m := by simpa using finrank_span_eq_card hli
    have h2 := Submodule.finrank_add_finrank_orthogonal L
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  let Φe : E ≃L[ℝ] (Fin m → ℝ) × Lᗮ :=
    (LinearMap.linearEquivOfInjective (Φ' : E →ₗ[ℝ] (Fin m → ℝ) × Lᗮ) hinj
      hdim).toContinuousLinearEquiv
  have hΦe : (Φe : E →L[ℝ] (Fin m → ℝ) × Lᗮ) = Φ' := by
    ext v <;> rfl
  have hΦstrict' : HasStrictFDerivAt Φ (Φe : E →L[ℝ] (Fin m → ℝ) × Lᗮ) θ₀ := by
    rw [hΦe]; exact hΦstrict
  let e := hΦstrict'.toOpenPartialHomeomorph Φ
  have he : ∀ θ, e θ = Φ θ := fun θ => rfl
  have hsrc : θ₀ ∈ e.source := hΦstrict'.mem_toOpenPartialHomeomorph_source
  have htgt : Φ θ₀ ∈ e.target := hΦstrict'.image_mem_toOpenPartialHomeomorph_target
  have hsymm₀ : e.symm (Φ θ₀) = θ₀ := e.left_inv hsrc
  -- the inverse is `C¹` near `Φ θ₀`
  have hΦcd : ContDiffAt ℝ 1 Φ θ₀ :=
    (contDiffAt_pi.mpr hHat).prodMk π.contDiff.contDiffAt
  have hsymm_cd : ContDiffAt ℝ 1 e.symm (Φ θ₀) := by
    refine e.contDiffAt_symm htgt (f₀' := Φe) ?_ ?_
    · rw [hsymm₀]; exact hΦstrict'.hasFDerivAt
    · rw [hsymm₀]; exact hΦcd
  -- a product neighbourhood in the coordinates
  have hT : ∀ᶠ a in 𝓝 (Φ θ₀), a ∈ e.target ∧ e.symm a ∈ U ∧ ContDiffAt ℝ 1 e.symm a := by
    refine (e.open_target.eventually_mem htgt).and (Filter.Eventually.and ?_ ?_)
    · have : ContinuousAt e.symm (Φ θ₀) := e.continuousAt_symm htgt
      exact this.eventually (by rw [hsymm₀]; exact hU.mem_nhds hθ₀)
    · exact hsymm_cd.eventually (by simp)
  obtain ⟨B₁', hB₁', B₂', hB₂', hprod⟩ := mem_nhds_prod_iff.mp hT
  obtain ⟨B₁, hB₁sub, hB₁open, hB₁mem⟩ := mem_nhds_iff.mp hB₁'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hB₂'
  set y₀ : Lᗮ := π θ₀ with hy₀
  have hmemT : ∀ c ∈ B₁, ∀ y ∈ Metric.ball y₀ ε,
      (c, y) ∈ e.target ∧ e.symm (c, y) ∈ U ∧ ContDiffAt ℝ 1 e.symm (c, y) := fun c hc y hy =>
    hprod (mk_mem_prod (hB₁sub hc) (hball hy))
  -- in the coordinates, `G` does not depend on `y`
  have hGat : ∀ θ ∈ U, DifferentiableAt ℝ G θ := fun θ hθ =>
    ((hG.contDiffAt (hU.mem_nhds hθ)).differentiableAt one_ne_zero)
  have hconst : ∀ c ∈ B₁, ∀ y ∈ Metric.ball y₀ ε, G (e.symm (c, y)) = G (e.symm (c, y₀)) := by
    intro c hc y hy
    have hdiff : ∀ z ∈ Metric.ball y₀ ε,
        HasFDerivAt (fun z : Lᗮ => G (e.symm (c, z))) (0 : Lᗮ →L[ℝ] ℝ) z := by
      intro z hz
      obtain ⟨hzt, hzU, hzcd⟩ := hmemT c hc z hz
      set θ := e.symm (c, z) with hθdef
      have hs : HasFDerivAt e.symm (fderiv ℝ e.symm (c, z)) (c, z) :=
        (hzcd.differentiableAt one_ne_zero).hasFDerivAt
      have hinr : HasFDerivAt (fun z : Lᗮ => ((c, z) : (Fin m → ℝ) × Lᗮ))
          (ContinuousLinearMap.inr ℝ (Fin m → ℝ) Lᗮ) z :=
        (hasFDerivAt_const c z).prodMk (hasFDerivAt_id z)
      have hcomp := ((hGat θ hzU).hasFDerivAt.comp (c, z) hs).comp z hinr
      refine hcomp.congr_fderiv ?_
      ext w
      show fderiv ℝ G θ (fderiv ℝ e.symm (c, z) (0, w)) = 0
      set u : E := fderiv ℝ e.symm (c, z) (0, w) with hu
      -- `H_j ∘ e.symm` is the `j`-th coordinate near `(c, z)`
      have hHj : ∀ j, fderiv ℝ (H j) θ u = 0 := by
        intro j
        have hev : (fun a => H j (e.symm a)) =ᶠ[𝓝 ((c, z) : (Fin m → ℝ) × Lᗮ)]
            fun a => a.1 j := by
          filter_upwards [e.open_target.mem_nhds hzt] with a ha
          have := e.right_inv ha
          rw [he] at this
          exact congrFun (congrArg Prod.fst this) j
        have hHjat : DifferentiableAt ℝ (H j) θ :=
          ((hH j).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
        have h1 : HasFDerivAt (fun a => H j (e.symm a))
            ((fderiv ℝ (H j) θ).comp (fderiv ℝ e.symm (c, z))) (c, z) :=
          hHjat.hasFDerivAt.comp (c, z) hs
        have h2 : HasFDerivAt (fun a : (Fin m → ℝ) × Lᗮ => a.1 j)
            ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) Lᗮ))
            (c, z) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin m → ℝ) Lᗮ)).hasFDerivAt
        have h3 := (h1.congr_of_eventuallyEq hev.symm).unique h2
        have h4 := congrArg (fun T : (Fin m → ℝ) × Lᗮ →L[ℝ] ℝ => T (0, w)) h3
        simpa using h4
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan θ hzU)
      have hGu : fderiv ℝ G θ u = ⟪∇ G θ, u⟫ :=
        (InnerProductSpace.toDual_symm_apply (x := u) (y := fderiv ℝ G θ)).symm
      rw [hGu, ← ha, sum_inner]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [inner_smul_left]
      have : ⟪∇ (H j) θ, u⟫ = fderiv ℝ (H j) θ u :=
        InnerProductSpace.toDual_symm_apply (x := u) (y := fderiv ℝ (H j) θ)
      rw [this, hHj j, mul_zero]
    refine (convex_ball y₀ ε).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hdiff z hz).differentiableAt.differentiableWithinAt) ?_ hy
      (Metric.mem_ball_self hε)
    intro z hz
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
    exact (hdiff z hz).fderiv
  -- the function `Ψ`
  refine ⟨e.source ∩ e ⁻¹' (B₁ ×ˢ Metric.ball y₀ ε), ?_, B₁, hB₁open,
    fun c => G (e.symm (c, y₀)), ?_, ?_⟩
  · refine inter_mem (e.open_source.mem_nhds hsrc) ?_
    refine (e.continuousAt hsrc).preimage_mem_nhds ?_
    rw [he]
    exact prod_mem_nhds (hB₁open.mem_nhds hB₁mem) (Metric.ball_mem_nhds y₀ hε)
  · intro c hc
    obtain ⟨-, hcU, hccd⟩ := hmemT c hc y₀ (Metric.mem_ball_self hε)
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ 1 (fun c : Fin m → ℝ => ((c, y₀) : (Fin m → ℝ) × Lᗮ)) c :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (hG.contDiffAt (hU.mem_nhds hcU)).comp c (hccd.comp c h1)
  · rintro θ ⟨hθsrc, hθpre⟩
    have hθ' : (Hv θ, π θ) ∈ B₁ ×ˢ Metric.ball y₀ ε := hθpre
    refine ⟨hθ'.1, ?_⟩
    have h1 : e.symm (Hv θ, π θ) = θ := e.left_inv hθsrc
    have h2 := hconst (Hv θ) hθ'.1 (π θ) hθ'.2
    rw [h1] at h2
    exact h2

namespace Family

variable {X ι : Type*} {F : Family E X ι}

/-- **Completeness from the kernel** (Proposition `prop:kernel` = Theorem `app-thm:M`).
Let `H_1, …, H_m` be conservation laws on the open set `U` whose gradients are linearly
independent at every point of `U`, and assume that `N(θ) = span{∇H_1(θ), …, ∇H_m(θ)}` for
all `θ` in a dense subset `S` of `U`. Then every conservation law `G` on `U` is locally a
function of `H_1, …, H_m`: every point `θ₀ ∈ U` has a neighbourhood `V` such that
`G = Ψ(H_1, …, H_m)` on `V`, with `Ψ` of class `C¹` on an open set `W ⊆ ℝ^m` which contains
the image of `V`. -/
theorem IsLaw.exists_eq_comp_of_kernel_eq_span {U S : Set E} {m : ℕ} {H : Fin m → E → ℝ}
    (hH : ∀ j, F.IsLaw U (H j)) (hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ)
    (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = Submodule.span ℝ (range fun j => ∇ (H j) θ))
    {G : E → ℝ} (hG : F.IsLaw U G) {θ₀ : E} (hθ₀ : θ₀ ∈ U) :
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (Fin m → ℝ), IsOpen W ∧ ∃ Ψ : (Fin m → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun j => H j θ) ∈ W ∧ G θ = Ψ fun j => H j θ := by
  have hU := hG.isOpen
  refine exists_eq_comp_of_gradient_mem_span hU (fun j => (hH j).contDiffOn) hG.contDiffOn
    (fun θ hθ => ?_) hθ₀ (hli θ₀ hθ₀)
  refine gradient_mem_span_of_dense hU (fun j => (hH j).contDiffOn) hli hG.contDiffOn hS
    (fun θ' h'S h'U => ?_) hθ
  rw [← hN θ' h'S h'U]
  exact hG.gradient_mem_kernel h'U

end Family

end ConservationLaws
