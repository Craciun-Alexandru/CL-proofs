/-
Theorem `app-thm:M` (Completeness from the kernel, Appendix A), with its last sentence and the
remark after it.

Let `H_1, …, H_m` be conservation laws on an open set `U` with linearly independent gradients on
`U`, and let `N(θ) = span{∇H_1(θ), …, ∇H_m(θ)}` on a dense subset `S` of `U`. Then
* the `H_j` are complete near every point of `U`;
* there are exactly `m` independent conservation laws on `U`: laws on an open subset of `U` whose
  gradients are linearly independent at one point are at most `m` in number;
* at the spanning points the vectors `X^i_x(θ)` span a space of dimension `D - m`, and, if the
  fields are smooth and all inputs are admissible, `K(θ) = D - m` there.
-/
import ConservationLaws.Completeness
import ConservationLaws.LawCount
import ConservationLaws.MainText.Basic

namespace ConservationLaws.Appendix.KernelCount

open Set Module
open scoped RealInnerProductSpace Gradient ContDiff

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- **Theorem `app-thm:M`** (Completeness from the kernel). Let `U` be open and let
`H_1, …, H_m` be conservation laws on `U` with linearly independent gradients everywhere on `U`.
If `N(θ) = span{∇H_1(θ), …, ∇H_m(θ)}` on a dense subset `S` of `U`, then:
(1) the `H_j` are complete near every point of `U`;
(2) there are exactly `m` independent conservation laws on `U`: any conservation laws `G_k`,
`k ∈ κ`, on an open subset of `U` whose gradients are linearly independent at one point satisfy
`|κ| ≤ m`;
(3) at every `θ ∈ S ∩ U` the vectors `X^i_x(θ)` span a space of dimension `D - m`;
(4) if the fields `X^i_x` are smooth and every input is admissible at every parameter, then
`K(θ) = D - m` at every `θ ∈ S ∩ U`. -/
theorem complete_and_count {U S : Set E} (hU : IsOpen U) {m : ℕ} {H : Fin m → E → ℝ}
    (hH : ∀ j, F.IsLaw U (H j)) (hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ)
    (hS : U ⊆ closure S)
    (hN : ∀ θ ∈ S, θ ∈ U → F.kernel θ = Submodule.span ℝ (range fun j => ∇ (H j) θ)) :
    (∀ θ₀ ∈ U, MainText.CompleteNear F H θ₀) ∧
    (∀ (Ω : Set E), IsOpen Ω → Ω ⊆ U → ∀ (κ : Type*) [Fintype κ] (G : κ → E → ℝ),
      (∀ k, F.IsLaw Ω (G k)) → ∀ θ ∈ Ω, LinearIndependent ℝ (fun k => ∇ (G k) θ) →
        Fintype.card κ ≤ m) ∧
    (∀ θ ∈ S, θ ∈ U → finrank ℝ (Submodule.span ℝ (F.fields θ)) = finrank ℝ E - m) ∧
    ((∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i) → (∀ θ x, x ∈ F.dom θ) →
      ∀ θ ∈ S, θ ∈ U → F.lieRank θ = finrank ℝ E - m) := by
  have hdimN : ∀ θ ∈ S, θ ∈ U → finrank ℝ (F.kernel θ) = m := fun θ h1 h2 => by
    rw [hN θ h1 h2, finrank_span_eq_card (hli θ h2), Fintype.card_fin]
  have hfields : ∀ θ ∈ S, θ ∈ U →
      finrank ℝ (Submodule.span ℝ (F.fields θ)) = finrank ℝ E - m := fun θ h1 h2 => by
    have h3 := (Submodule.span ℝ (F.fields θ)).finrank_add_finrank_orthogonal
    rw [← Family.kernel_eq_orthogonal, hdimN θ h1 h2] at h3
    omega
  refine ⟨fun θ₀ hθ₀ Ω G hG hΩ => ?_, fun Ω hΩ hΩU κ _ G hG θ hθ hliG => ?_, hfields,
    fun hF hdom θ h1 h2 => ?_⟩
  · -- (1): Theorem `app-thm:M` on `Ω ∩ U`
    have hO : IsOpen (Ω ∩ U) := hG.isOpen.inter hU
    exact Family.IsLaw.exists_eq_comp_of_kernel_eq_span
      (fun j => (hH j).mono hO inter_subset_right) (fun θ hθ => hli θ hθ.2)
      (fun θ hθ => hS hθ.2) (fun θ h1 h2 => hN θ h1 h2.2) (hG.mono hO inter_subset_left)
      ⟨hΩ, hθ₀⟩
  · -- (2): every `∇G_k(θ)` lies in the `m`-dimensional span of the `∇H_j(θ)`
    have hmem : ∀ k, ∇ (G k) θ ∈ Submodule.span ℝ (range fun j => ∇ (H j) θ) := fun k =>
      gradient_mem_span_of_dense hΩ (fun j => ((hH j).mono hΩ hΩU).contDiffOn)
        (fun θ' h' => hli θ' (hΩU h')) (hG k).contDiffOn (hΩU.trans hS)
        (fun θ' h1 h2 => hN θ' h1 (hΩU h2) ▸ (hG k).gradient_mem_kernel h2) hθ
    have hle : Submodule.span ℝ (range fun k => ∇ (G k) θ)
        ≤ Submodule.span ℝ (range fun j => ∇ (H j) θ) :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmem k)
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hliG] at h1
    rw [finrank_span_eq_card (hli θ (hΩU hθ)), Fintype.card_fin] at h1
    exact h1
  · -- (4): `K ≥ D - dim N` because the fields lie in the Lie algebra, and `K ≤ D - m` because
    -- the gradients of the `m` laws annihilate the Lie algebra
    have hge : finrank ℝ (Submodule.span ℝ (F.fields θ)) ≤ F.lieRank θ := by
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨x, _, i, rfl⟩
      exact (Family.LieGen.field x i).mem_lieEval θ
    have hup := Family.lieRank_add_finrank_le (F := F) (θ := θ)
      (W := Submodule.span ℝ (range fun j => ∇ (H j) θ)) (fun w hw Y hY => by
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨j, rfl⟩ := hw
          exact Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one hF hU (hH j).contDiffOn
            (fun θ' hθ' x i => (hH j).orth θ' hθ' x (hdom θ' x) i) hY θ h2
        | zero => exact inner_zero_left _
        | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_left, ha, mul_zero])
    rw [finrank_span_eq_card (hli θ h2), Fintype.card_fin] at hup
    have := hfields θ h1 h2
    omega

end ConservationLaws.Appendix.KernelCount
