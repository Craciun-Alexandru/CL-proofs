/-
**`C¹` first integrals of two vector fields are first integrals of their Lie bracket.**

Project-independent; a candidate for Mathlib.

Let `A` (`C²`) and `B` (`C¹`) be vector fields on a finite-dimensional real normed space and let
`G` be `C¹` on an open set `U` with `DG(x) (A x) = 0` and `DG(x) (B x) = 0` on `U`. Then
`DG(x) [A, B](x) = 0` on `U`.

For `G` of class `C²` this is a direct computation (`VectorField.fderiv_apply_lieBracket`). For `G`
only `C¹` the second derivative of `G` is not available. The proof here uses the theorem of
Frobenius for one field (a flow box):

* at a point `x₀` with `A x₀ ≠ 0`, take the first integrals `H : E → ℝ^{D-1}` of `A` with the
  plaque property (`Frobenius.exists_firstIntegrals_of_involutive`): `G = g ∘ H` near `x₀` with
  `g = G ∘ σ` of class `C¹`. Put `ℓ = Dg(H x₀)` and `u(x) = DH(x) (B x)`; then `ℓ_x (u x) = 0`
  with `ℓ_x = Dg(H x)`, which equals `ℓ` along the level set `{H = H x₀}`. A curve `c` in this level
  set with `c(0) = x₀`, `c'(0) = A x₀` (implicit function theorem) gives `ℓ (Du(x₀) (A x₀)) = 0`,
  and `DH(x₀) [A, B](x₀) = Du(x₀) (A x₀)` since `DH · A = 0` near `x₀`;
* `x ↦ DG(x) [A, B](x)` is continuous on `U`; if it were nonzero at a point, it would be nonzero on
  an open set on which `A` vanishes identically by the first step, and then `[A, B] = 0` there.
-/
import ConservationLaws.ForMathlib.Frobenius.Complete
import Mathlib.Analysis.Calculus.Implicit

open Set Filter Topology Module VectorField
open scoped ContDiff

namespace Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First step: the statement at a point where `A` does not vanish. -/
theorem fderiv_apply_lieBracket_eq_zero_of_ne_zero {A B : E → E} (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 1 B) {U : Set E} (hU : IsOpen U) {G : E → F}
    (hG : DifferentiableOn ℝ G U)
    (hGA : ∀ x ∈ U, fderiv ℝ G x (A x) = 0) (hGB : ∀ x ∈ U, fderiv ℝ G x (B x) = 0)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hA0 : A x₀ ≠ 0) :
    fderiv ℝ G x₀ (lieBracket ℝ A B x₀) = 0 := by
  classical
  -- the first integrals of `A` near `x₀`
  obtain ⟨H, hHcd, hHA, hsurj, -, -, hloc⟩ := exists_firstIntegrals_of_involutive (F := F)
    (n := 2) (by norm_num) (Z := fun _ : Fin 1 => A) (fun _ => by exact_mod_cast hA) (x₀ := x₀)
    (linearIndependent_unique_iff.2 hA0)
    (Eventually.of_forall fun x i j => by simp)
  have hgoodnhds : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ ContDiffAt ℝ 2 H x ∧ fderiv ℝ H x (A x) = 0 :=
    Filter.Eventually.and (hU.mem_nhds hx₀) (by
      filter_upwards [hHcd, hHA] with x h1 h2
      exact ⟨by exact_mod_cast h1, h2 0⟩)
  obtain ⟨U', hU's, hU'o, hx₀U', σ, hσ, hσH, hGσ⟩ := hloc _ hgoodnhds
  have hU'U : U' ⊆ U := fun x hx => (hU's hx).1
  have hGU' : ∀ x ∈ U', G x = G (σ (H x)) :=
    hGσ G (hG.mono hU'U) (fun x hx _ => hGA x (hU'U hx))
  let g := fun w => G (σ w)
  have hgd : ∀ x ∈ U', DifferentiableAt ℝ g (H x) := by
    intro x hx
    have h1 : DifferentiableAt ℝ G (σ (H x)) :=
      hG.differentiableAt (hU.mem_nhds (hU'U (hσH x hx).1))
    exact h1.comp _ (hσ.differentiable (by simp) _)
  have hHd : ∀ x ∈ U', DifferentiableAt ℝ H x := fun x hx =>
    (hU's hx).2.1.differentiableAt (by simp)
  -- `DG(x) = Dg(H x) ∘ DH(x)` on `U'`
  have hDG : ∀ x ∈ U', fderiv ℝ G x = (fderiv ℝ g (H x)).comp (fderiv ℝ H x) := by
    intro x hx
    have hev : G =ᶠ[𝓝 x] fun y => g (H y) := by
      filter_upwards [hU'o.mem_nhds hx] with y hy
      exact hGU' y hy
    rw [hev.fderiv_eq]
    exact ((hgd x hx).hasFDerivAt.comp x (hHd x hx).hasFDerivAt).fderiv
  set ℓ := fderiv ℝ g (H x₀) with hℓ
  let u := fun y => fderiv ℝ H y (B y)
  -- a curve in the level set of `H` through `x₀` with velocity `A x₀`
  have hHcd0 : ContDiffAt ℝ 2 H x₀ := (hU's hx₀U').2.1
  have hf : HasStrictFDerivAt H (fderiv ℝ H x₀) x₀ :=
    hHcd0.hasStrictFDerivAt (hHd x₀ hx₀U').hasFDerivAt (by simp)
  have hf' : (fderiv ℝ H x₀).range = ⊤ := LinearMap.range_eq_top.2 hsurj.self_of_nhds
  let k : (fderiv ℝ H x₀).ker := ⟨A x₀, (hU's hx₀U').2.2⟩
  let c : ℝ → E := fun t => hf.implicitFunction H (fderiv ℝ H x₀) hf' (H x₀) (t • k)
  have hlin : HasFDerivAt (fun t : ℝ => t • k) (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) k) 0 :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) k).hasFDerivAt
  have hc : HasDerivAt c (A x₀) 0 := by
    have h1 := (hf.to_implicitFunction hf').hasFDerivAt
    have h2 : HasFDerivAt c (((fderiv ℝ H x₀).ker.subtypeL).comp
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) k)) 0 := by
      have h1' : HasFDerivAt (hf.implicitFunction H (fderiv ℝ H x₀) hf' (H x₀))
          (fderiv ℝ H x₀).ker.subtypeL ((0 : ℝ) • k) := by rw [zero_smul]; exact h1
      exact h1'.comp (0 : ℝ) hlin
    simpa [k] using h2.hasDerivAt
  have hc0 : c 0 = x₀ := by simp [c]
  have htk : Tendsto (fun t : ℝ => (H x₀, t • k)) (𝓝 0) (𝓝 (H x₀, 0)) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    have hck : Continuous fun t : ℝ => t • k := continuous_id.smul continuous_const
    have := hck.tendsto 0
    rwa [zero_smul] at this
  have hlevel : ∀ᶠ t in 𝓝 (0 : ℝ), H (c t) = H x₀ :=
    htk.eventually (hf.map_implicitFunction_eq hf')
  have hcU' : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ U' := by
    have := hc.continuousAt.tendsto
    rw [hc0] at this
    exact this.eventually (hU'o.mem_nhds hx₀U')
  -- `ℓ (u (c t)) = 0` near `t = 0`
  have hzero : (fun t => ℓ (u (c t))) =ᶠ[𝓝 0] fun _ => (0 : F) := by
    filter_upwards [hlevel, hcU'] with t ht htU
    have := hGB (c t) (hU'U htU)
    rw [hDG _ htU, ContinuousLinearMap.comp_apply, ht] at this
    exact this
  have hud : DifferentiableAt ℝ u x₀ := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ H) x₀ :=
      (hHcd0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact h1.clm_apply (hB.differentiable (by simp) x₀)
  have hcomp : HasDerivAt (fun t => ℓ (u (c t))) (ℓ (fderiv ℝ u x₀ (A x₀))) 0 := by
    have h1 : HasFDerivAt u (fderiv ℝ u x₀) (c 0) := by rw [hc0]; exact hud.hasFDerivAt
    exact (ℓ.hasFDerivAt.comp (c 0) h1).comp_hasDerivAt (0 : ℝ) hc
  have hℓu : ℓ (fderiv ℝ u x₀ (A x₀)) = 0 := by
    have := hcomp.congr_of_eventuallyEq hzero.symm
    exact this.unique (hasDerivAt_const 0 0)
  -- the bracket formula for `H`
  have hbr := fderiv_apply_lieBracket (V := A) (W := B) hHcd0 (by simp)
    (hA.differentiable (by simp) x₀) (hB.differentiable (by simp) x₀)
  have hHA0 : (fun x => fderiv ℝ H x (A x)) =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [hU'o.mem_nhds hx₀U'] with x hx
    exact (hU's hx).2.2
  rw [hHA0.fderiv_eq, fderiv_const_apply] at hbr
  rw [hDG x₀ hx₀U', ContinuousLinearMap.comp_apply, hbr]
  simpa [u] using hℓu

/-- **`C¹` first integrals of two vector fields are first integrals of their Lie bracket.** Let
`A` be a `C²` and `B` a `C¹` vector field on a finite-dimensional real normed space, and let `G` be
`C¹` on an open set `U` with `DG(x) (A x) = 0` and `DG(x) (B x) = 0` for `x ∈ U`. Then
`DG(x) [A, B](x) = 0` for `x ∈ U`. -/
theorem fderiv_apply_lieBracket_eq_zero {A B : E → E} (hA : ContDiff ℝ 2 A)
    (hB : ContDiff ℝ 1 B) {U : Set E} (hU : IsOpen U) {G : E → F} (hG : ContDiffOn ℝ 1 G U)
    (hGA : ∀ x ∈ U, fderiv ℝ G x (A x) = 0) (hGB : ∀ x ∈ U, fderiv ℝ G x (B x) = 0) :
    ∀ x ∈ U, fderiv ℝ G x (lieBracket ℝ A B x) = 0 := by
  intro x hx
  by_contra hne
  have hGd : DifferentiableOn ℝ G U := hG.differentiableOn (by simp)
  -- continuity of `y ↦ DG(y) [A, B](y)` on `U`
  have hbrc : Continuous (lieBracket ℝ A B) :=
    (hA.of_le (by norm_num)).lieBracket_vectorField hB (m := 0) (by simp) |>.continuous
  have hcont : ContinuousAt (fun y => fderiv ℝ G y (lieBracket ℝ A B y)) x := by
    have h1 : ContinuousAt (fderiv ℝ G) x :=
      (hG.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv (by simp)
    exact h1.clm_apply hbrc.continuousAt
  have hV : ∀ᶠ y in 𝓝 x, y ∈ U ∧ fderiv ℝ G y (lieBracket ℝ A B y) ≠ 0 :=
    Filter.Eventually.and (hU.mem_nhds hx) (hcont.eventually (isOpen_ne.mem_nhds hne))
  -- `A` vanishes near `x`
  have hA0 : A =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hV] with y ⟨hyU, hy⟩
    by_contra hAy
    exact hy (fderiv_apply_lieBracket_eq_zero_of_ne_zero hA hB hU hGd hGA hGB hyU hAy)
  apply hne
  have hDA : fderiv ℝ A x = 0 := by
    rw [hA0.fderiv_eq, fderiv_const_apply]
  simp [lieBracket, hDA, hA0.self_of_nhds]

end Frobenius
