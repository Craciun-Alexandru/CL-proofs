/-
**Theorem `app-thm:two-count`** (sections/appendix/g-other.tex) when the activation is `C¹`.

In the paper the admissible inputs are those at which no pre-activation is a kink, and a `C¹`
activation has no kinks (Appendix A). Some activations of class (P) are `C¹` at `z₀`, for instance
`max(0, z)^2` and `|z|^{3/2}`. `TwoCount.kernel_eq_zetaSpan_multi` and
`TwoCount.two_count_multi` use the kink set `{z₀}` for every `σ`. For a differentiable `σ` the
kernel over all inputs is the same space: it lies in the kernel over the inputs off the
hyperplanes, which is the span of the generators, and the generators lie in the kernel over all
inputs. For the laws the kink set `{z₀}` already gives the stronger statement (a law tested at
all inputs is a law tested off the hyperplanes, `Kinks.isLaw_of_isLaw_empty`), and the `Λ_k`
are laws for the kink set `∅` (`Kinks.isLaw_Lambda_C1`).
-/
import ConservationLaws.TwoCount.MultiMain

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Kinks

open scoped Classical
open TwoCount TwoLayer

variable {d : Fin 3 → ℕ} {wb : Prop} {cp cm r z0 : ℝ}

/-- The kernel over all inputs lies in the kernel over any smaller set of inputs. -/
theorem kernel_empty_le {h : ℕ} {e : Fin (h + 1) → ℕ} (σ : ℝ → ℝ) (K : Set ℝ)
    (θ : (layered e wb).Param) :
    ((layered e wb).family σ ∅).kernel θ ≤ ((layered e wb).family σ K).kernel θ :=
  fun _ hξ x _ o => hξ x (fun _ _ => Set.notMem_empty _) o

/-- A law tested at all inputs is a law tested off the kinks. -/
theorem isLaw_of_isLaw_empty {h : ℕ} {e : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} (K : Set ℝ)
    {U : Set (layered e wb).Param} {H : (layered e wb).Param → ℝ}
    (hH : ((layered e wb).family σ ∅).IsLaw U H) : ((layered e wb).family σ K).IsLaw U H :=
  ⟨hH.isOpen, hH.contDiffOn, fun θ hθ x _ o => hH.orth θ hθ x (fun _ _ => Set.notMem_empty _) o⟩

theorem biased_or (hd : ∀ ℓ, 0 < d ℓ) (hbias : wb ∨ z0 = 0) (v : LayeredVertex d)
    (hv : (layered d wb).IsHidden v) : (layered d wb).biased v ∨ -z0 = 0 := by
  rcases hbias with hwb | hz
  · left
    have := (layered.isHidden_iff hd v).mp hv
    exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
  · right; simp [hz]

/-- **Theorem `app-thm:two-count`, kernel part, for a differentiable `σ`**: with all inputs
admissible, `N(θ) = span {ζ_1(θ), …, ζ_m(θ)}` under the hypotheses of (a) / (b). -/
theorem kernel_eq_zetaSpan_multi_C1 (hd : ∀ ℓ, 0 < d ℓ) (hr0 : 0 < r)
    (hcls : ClassPNonPoly cp cm r) (hbias : wb ∨ z0 = 0)
    (hdiff : Differentiable ℝ (powerAbout cp cm z0 r)) (θ : (layered d wb).Param)
    (ha : ∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      (∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) ∨
        Graph.bias θ ⟨1, j⟩ - z0 ≠ s * (Graph.bias θ ⟨1, k⟩ - z0)) :
    ((layered d wb).family (powerAbout cp cm z0 r) ∅).kernel θ =
      layered.zetaSpan 1 (-z0) r θ := by
  apply le_antisymm
  · rw [← kernel_eq_zetaSpan_multi hd hr0 hcls hbias θ ha hw hpar]
    exact kernel_empty_le _ _ θ
  · refine Submodule.span_le.mpr ?_
    rintro ξ ⟨v, hv, rfl⟩
    exact Graph.zeta_mem_kernel (propertyH_powerAbout cp cm z0 hr0) (fun z _ => hdiff z) hv
      (biased_or hd hbias v hv) θ

/-- For a differentiable `σ = c_± |z - z₀|^r`, the `Λ_k` are conservation laws with all inputs
admissible. -/
theorem isLaw_Lambda_C1 (hd : ∀ ℓ, 0 < d ℓ) (hr0 : 0 < r) (hbias : wb ∨ z0 = 0)
    (hdiff : Differentiable ℝ (powerAbout cp cm z0 r)) (v : (layered d wb).Hidden) :
    ((layered d wb).family (powerAbout cp cm z0 r) ∅).IsLaw Set.univ
      (Graph.Lambda 1 (-z0) r v.1) :=
  Graph.isLaw_Lambda (propertyH_powerAbout cp cm z0 hr0) (fun z _ => hdiff z) v.2
    (biased_or hd hbias v.1 v.2)

end Kinks

end ConservationLaws
