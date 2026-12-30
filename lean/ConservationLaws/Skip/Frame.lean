/-
Smooth right inverses and smooth coordinates in a frame, near a point.

Project-independent. Used in the proof of Theorem `dag-thm:skip` (sections/appendix/h-dag.tex):

* `exists_rightInverse_near`: if `Q(x)` is a smooth family of linear maps and `Q(x₀)` is onto
  a finite-dimensional space, there is a right inverse `R(x)` of `Q(x)` near `x₀`, smooth near
  `x₀`;
* `exists_comb_near`: if the values at `x` of the fields of a set `𝓑` span spaces `ev(x)` whose
  dimension near `x₀` is at most `dim ev(x₀)`, a field `Y` with values in `ev(x)` which is
  smooth near `x₀` is, near `x₀`, a combination `∑ a_i Z_i` of finitely many fields `Z_i ∈ 𝓑`
  with coefficients smooth near `x₀`;
* `IsFlat.deriv_of_mem`: hence the derivative along `Y` preserves flatness along `𝓑`.
-/
import ConservationLaws.Skip.Flat
import ConservationLaws.ForMathlib.Frobenius.Frame

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set Module
open scoped ContDiff

namespace Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse of a smooth family of invertible linear maps is smooth. -/
theorem contDiffAt_inverse_comp {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [CompleteSpace T] {M : E → T →L[ℝ] T} {x : E} (hM : ContDiffAt ℝ ∞ M x)
    (hx : (M x).IsInvertible) : ContDiffAt ℝ ∞ (fun y => (M y).inverse) x := by
  obtain ⟨e, he⟩ := id hx
  have : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (M x) := by
    rw [← he]
    exact contDiffAt_map_inverse e
  exact this.comp x hM

/-- **A smooth right inverse near a point.** -/
theorem exists_rightInverse_near {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {Q : E → E →L[ℝ] T} (hQ : ContDiff ℝ ∞ Q) {x₀ : E}
    (hsurj : Function.Surjective (Q x₀)) :
    ∃ R : E → T →L[ℝ] E, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ R x) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ t, Q x (R x t) = t := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (Q x₀ : E →ₗ[ℝ] T)
    (LinearMap.range_eq_top.mpr hsurj)
  let R0 : T →L[ℝ] E := LinearMap.toContinuousLinearMap g
  have hR0 : ∀ t, Q x₀ (R0 t) = t := fun t => LinearMap.congr_fun hg t
  let M : E → T →L[ℝ] T := fun x => Q x ∘L R0
  have hM : ContDiff ℝ ∞ M := (ContinuousLinearMap.compL ℝ T E T |>.flip R0).contDiff.comp hQ
  have hM0 : M x₀ = ContinuousLinearMap.id ℝ T := ContinuousLinearMap.ext fun t => hR0 t
  have hO : IsOpen {x | (M x).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hM.continuous
  have hx₀ : (M x₀).IsInvertible := by
    rw [hM0]; exact ⟨ContinuousLinearEquiv.refl ℝ T, rfl⟩
  refine ⟨fun x => R0 ∘L (M x).inverse, ?_, ?_⟩
  · filter_upwards [hO.mem_nhds hx₀] with x hx
    exact contDiffAt_const.clm_comp (contDiffAt_inverse_comp hM.contDiffAt hx)
  · filter_upwards [hO.mem_nhds hx₀] with x hx t
    have h := ContinuousLinearMap.IsInvertible.self_comp_inverse (f := M x) hx
    exact DFunLike.congr_fun h t

/-- The span of the values at `x` of the fields of `𝓑`. -/
def evalSpan (𝓑 : (E → E) → Prop) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ {w | ∃ Z, 𝓑 Z ∧ Z x = w}

variable [FiniteDimensional ℝ E]

/-- **Smooth coordinates in a frame.** -/
theorem exists_comb_near {𝓑 : (E → E) → Prop} (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z) {x₀ : E}
    (hdim : ∀ᶠ x in 𝓝 x₀, finrank ℝ (evalSpan 𝓑 x) ≤ finrank ℝ (evalSpan 𝓑 x₀))
    {Y : E → E} (hY : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ Y x)
    (hYmem : ∀ᶠ x in 𝓝 x₀, Y x ∈ evalSpan 𝓑 x) :
    ∃ (b : Set E) (_ : Fintype b) (a : b → E → ℝ) (Z : b → E → E),
      (∀ i, SmoothNear x₀ (a i)) ∧ (∀ i, 𝓑 (Z i)) ∧ ∀ᶠ x in 𝓝 x₀, Y x = ∑ i, a i x • Z i x := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ {w | ∃ Z, 𝓑 Z ∧ Z x₀ = w}
  have hfin : b.Finite := hbli.setFinite
  let _ : Fintype b := hfin.fintype
  choose Z hZ hZw using fun w : b => hbsub w.2
  have hli0 : LinearIndependent ℝ fun w : b => Z w x₀ := by
    have : (fun w : b => Z w x₀) = fun w : b => (w : E) := funext hZw
    rw [this]; exact hbli
  have hcard : finrank ℝ (evalSpan 𝓑 x₀) = Fintype.card b := by
    unfold evalSpan
    rw [← hbspan]
    have := finrank_span_eq_card hbli
    rwa [Subtype.range_coe] at this
  let Zh : E → (b → ℝ) →L[ℝ] E := fun y => Frobenius.frame fun i => Z i y
  have hZh : ContDiff ℝ ∞ Zh := Frobenius.contDiff_frame fun i => h𝓑 _ (hZ i)
  have hZh_apply : ∀ y c, Zh y c = ∑ i, c i • Z i y := fun y c => Frobenius.frame_apply _ c
  have hker : LinearMap.ker (Zh x₀ : (b → ℝ) →ₗ[ℝ] E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h := Fintype.linearIndependent_iff.1 hli0 c (by rw [← hZh_apply]; exact hc)
    funext i
    exact h i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Zh x₀ : (b → ℝ) →ₗ[ℝ] E) hker
  let P : E →L[ℝ] (b → ℝ) := LinearMap.toContinuousLinearMap g
  have hP : ∀ c, P (Zh x₀ c) = c := fun c => LinearMap.congr_fun hg c
  let M : E → (b → ℝ) →L[ℝ] (b → ℝ) := fun y => P ∘L Zh y
  have hM : ContDiff ℝ ∞ M := (ContinuousLinearMap.compL ℝ (b → ℝ) E (b → ℝ) P).contDiff.comp hZh
  have hM0 : M x₀ = ContinuousLinearMap.id ℝ (b → ℝ) :=
    ContinuousLinearMap.ext fun c => hP c
  have hO : IsOpen {y | (M y).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hM.continuous
  have hx₀ : (M x₀).IsInvertible := by
    rw [hM0]; exact ⟨ContinuousLinearEquiv.refl ℝ (b → ℝ), rfl⟩
  have hPY : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ ∞ (fun y => (M y).inverse (P (Y y))) y := by
    filter_upwards [hO.mem_nhds hx₀, hY] with y hy hYy
    exact (contDiffAt_inverse_comp hM.contDiffAt hy).clm_apply
      ((P.contDiff.contDiffAt).comp y hYy)
  refine ⟨b, inferInstance, fun i y => (M y).inverse (P (Y y)) i, Z, fun i => ?_, hZ, ?_⟩
  · exact hPY.mono fun y hy =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : b => ℝ) i).contDiff.contDiffAt.comp y hy :)
  · filter_upwards [hO.mem_nhds hx₀, hdim, hYmem] with y hy hdy hYy
    -- the range of the frame at `y` is the span of the values
    have hrange : LinearMap.range (Zh y : (b → ℝ) →ₗ[ℝ] E) = evalSpan 𝓑 y := by
      have hle : LinearMap.range (Zh y : (b → ℝ) →ₗ[ℝ] E) ≤ evalSpan 𝓑 y := by
        rintro _ ⟨c, rfl⟩
        show Zh y c ∈ _
        rw [hZh_apply]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z i, hZ i, rfl⟩)
      have hinj : Function.Injective (Zh y) := fun c d hcd => by
        have h1 : M y c = M y d := by simp only [M, ContinuousLinearMap.comp_apply, hcd]
        obtain ⟨e, he⟩ := id hy
        have : (e : (b → ℝ) →L[ℝ] (b → ℝ)) c = (e : (b → ℝ) →L[ℝ] (b → ℝ)) d := by
          rw [he]; exact h1
        exact e.injective this
      have hdimr : finrank ℝ (LinearMap.range (Zh y : (b → ℝ) →ₗ[ℝ] E)) = Fintype.card b := by
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
      exact Submodule.eq_of_le_of_finrank_le hle (by omega)
    rw [← hrange] at hYy
    obtain ⟨c, hc⟩ := hYy
    have hcY : (M y).inverse (P (Y y)) = c := by
      rw [← hc]
      have h := ContinuousLinearMap.IsInvertible.inverse_comp_self (f := M y) hy
      exact DFunLike.congr_fun h c
    rw [hcY, ← hc]
    exact hZh_apply y c

/-- **The derivative along a field with values in `ev(x)` preserves flatness.** -/
theorem IsFlat.deriv_of_mem {𝓑 : (E → E) → Prop} (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z) {x₀ : E}
    (hdim : ∀ᶠ x in 𝓝 x₀, finrank ℝ (evalSpan 𝓑 x) ≤ finrank ℝ (evalSpan 𝓑 x₀))
    {Y : E → E} (hY : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ Y x)
    (hYmem : ∀ᶠ x in 𝓝 x₀, Y x ∈ evalSpan 𝓑 x) {H : E → ℝ} (hH : IsFlat 𝓑 x₀ H)
    (hHs : SmoothNear x₀ H) : IsFlat 𝓑 x₀ (fun x => fderiv ℝ H x (Y x)) := by
  obtain ⟨b, _, a, Z, ha, hZ, hYc⟩ := exists_comb_near h𝓑 hdim hY hYmem
  exact hH.fderiv_comb hHs h𝓑 ha hZ hYc

end Flat

end ConservationLaws
