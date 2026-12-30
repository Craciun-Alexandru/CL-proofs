/-
**Any `D - K` independent laws are complete** (Appendix A, "Counting laws"; the "dimension count"
in the proof of Lemma `app-lem:balances`).

If `K(θ) = K(θ₀)` near `θ₀` and `δ_1, …, δ_{D-K(θ₀)}` are `C¹` laws with linearly independent
gradients at `θ₀`, then their gradients span `(ev_θ 𝔏)^⊥` near `θ₀`, and every `C¹` law is near
`θ₀` a `C¹` function of `δ_1, …, δ_{D-K(θ₀)}` (`Family.exists_eq_comp_of_laws`). This is how the
paper passes from "`K = D - S`" to "every law is a function of the balances".
-/
import ConservationLaws.LawCount
import ConservationLaws.Completeness

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter Module

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- The gradient of a `C¹` law is orthogonal to `ev_θ 𝔏`. -/
theorem gradient_mem_orthogonal_lieEval (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) {θ : E} (hθ : θ ∈ U) :
    ∇ H θ ∈ (F.lieEval θ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨Y, hY, rfl⟩ := hw
    rw [real_inner_comm]
    exact hY.inner_gradient_eq_zero_of_contDiffOn_one hF hU hH horth θ hθ
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

/-- **`D - K` independent laws are complete.** Let the fields be smooth, `K(θ) = K(θ₀)` near
`θ₀`, and let `δ_j`, `j ∈ κ`, be `C¹` laws on an open set `U ∋ θ₀` with linearly independent
gradients at `θ₀` and `K(θ₀) + |κ| = D`. Then every `C¹` law `G` on `U` is near `θ₀` a `C¹`
function of the `δ_j`. -/
theorem exists_eq_comp_of_laws (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i) {θ₀ : E}
    (hK : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀) {U : Set E} (hU : IsOpen U) (hθ₀ : θ₀ ∈ U)
    {κ : Type*} [Fintype κ] {δ : κ → E → ℝ} (hδ : ∀ j, ContDiffOn ℝ 1 (δ j) U)
    (hδorth : ∀ j, ∀ θ ∈ U, ∀ x i, ⟪∇ (δ j) θ, F.field θ x i⟫ = 0)
    (hli : LinearIndependent ℝ fun j => ∇ (δ j) θ₀)
    (hcard : F.lieRank θ₀ + Fintype.card κ = finrank ℝ E)
    {G : E → ℝ} (hG : ContDiffOn ℝ 1 G U) (hGorth : ∀ θ ∈ U, ∀ x i, ⟪∇ G θ, F.field θ x i⟫ = 0) :
    ∃ V ∈ 𝓝 θ₀, ∃ W : Set (κ → ℝ), IsOpen W ∧ ∃ Ψ : (κ → ℝ) → ℝ,
      ContDiffOn ℝ 1 Ψ W ∧ ∀ θ ∈ V, (fun j => δ j θ) ∈ W ∧ G θ = Ψ fun j => δ j θ := by
  classical
  -- independence near `θ₀`
  have hcont : ContinuousAt (fun θ => fun j => ∇ (δ j) θ) θ₀ :=
    continuousAt_pi.2 fun j => (continuousOn_gradient hU (hδ j)).continuousAt (hU.mem_nhds hθ₀)
  have hliev : ∀ᶠ θ in 𝓝 θ₀, LinearIndependent ℝ fun j => ∇ (δ j) θ :=
    hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  obtain ⟨t, hts, hto, hθt⟩ := mem_nhds_iff.1
    (Filter.inter_mem (hU.mem_nhds hθ₀) (hK.and hliev))
  have htU : t ⊆ U := fun θ hθ => (hts hθ).1
  -- the gradients of the `δ_j` span `(ev_θ 𝔏)^⊥` on `t`
  have hspanδ : ∀ θ ∈ t, Submodule.span ℝ (range fun j => ∇ (δ j) θ) = (F.lieEval θ)ᗮ := by
    intro θ hθ
    obtain ⟨hθU, hθK, hθli⟩ := hts hθ
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact gradient_mem_orthogonal_lieEval hF hU (hδ j) (hδorth j) hθU
    · rw [finrank_span_eq_card hθli]
      have h1 := (F.lieEval θ).finrank_add_finrank_orthogonal
      unfold lieRank at hθK hcard
      omega
  -- reindex by `Fin n`
  let e := Fintype.equivFin κ
  let δ' : Fin (Fintype.card κ) → E → ℝ := fun j => δ (e.symm j)
  have hrange : ∀ θ, range (fun j => ∇ (δ' j) θ) = range fun j => ∇ (δ j) θ := fun θ =>
    e.symm.surjective.range_comp (fun j => ∇ (δ j) θ)
  have hspan : ∀ θ ∈ t, ∇ G θ ∈ Submodule.span ℝ (range fun j => ∇ (δ' j) θ) := by
    intro θ hθ
    rw [hrange, hspanδ θ hθ]
    exact gradient_mem_orthogonal_lieEval hF hU hG hGorth (htU hθ)
  have hli' : LinearIndependent ℝ fun j => ∇ (δ' j) θ₀ := hli.comp e.symm e.symm.injective
  obtain ⟨V, hV, W, hWo, Ψ, hΨ, hVW⟩ := exists_eq_comp_of_gradient_mem_span hto
    (fun j => (hδ (e.symm j)).mono htU) (hG.mono htU) hspan hθt hli'
  let ρ : (κ → ℝ) → Fin (Fintype.card κ) → ℝ := fun w j => w (e.symm j)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_pi.2 fun j =>
    contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (e.symm j)
  refine ⟨V, hV, ρ ⁻¹' W, hWo.preimage hρ.continuous, fun w => Ψ (ρ w),
    hΨ.comp (hρ.of_le (by exact_mod_cast le_top)).contDiffOn fun w hw => hw, fun θ hθ => ?_⟩
  exact hVW θ hθ

end Family

end ConservationLaws
