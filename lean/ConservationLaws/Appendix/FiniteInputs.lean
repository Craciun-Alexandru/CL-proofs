/-
Proposition `arch-prop:finite` (Appendix J), form about laws: for a family `f_θ(x)` analytic in
`θ`, there is a finite set `X₀` of inputs such that every `C¹` function `H` on an open set `U`
with `⟨∇H, ∇_θ f^i_θ(x)⟩ = 0` on `U` for all `x ∈ X₀` and all `i` is a conservation law on `U`;
if the maximal rank `K` of the Lie algebra is `D`, such an `H` is constant on every connected
component of `U`.

The route of the paper: at a parameter `θ₀` of maximal rank, finitely many inputs give `K`
independent brackets (`Family.exists_finset_analytic_le_lieRank_restrict`), and the same holds
off the zero set of an analytic `g ≢ 0`. A function as in the statement annihilates the Lie
algebra of the inputs `X₀` (`Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one`), which is
the whole Lie algebra where `g ≠ 0`; it is therefore orthogonal to every `∇_θ f^i_θ(x)` on a
dense subset of `U`, and on `U` by continuity.
-/
import ConservationLaws.Finite.Inputs
import ConservationLaws.Kernel.Power
import ConservationLaws.NoLawC1

namespace ConservationLaws.Appendix.FiniteInputs

open Set Module
open scoped RealInnerProductSpace Gradient ContDiff

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

/-- The Lie algebra of the family with restricted inputs lies in the Lie algebra of the family. -/
theorem lieGen_of_restrictInputs {S : Set X} {Y : E → E} (hY : (F.restrictInputs S).LieGen Y) :
    F.LieGen Y := by
  induction hY with
  | field x i => exact Family.LieGen.field x.1 i
  | add _ _ h1 h2 => exact Family.LieGen.add h1 h2
  | smul c _ h => exact Family.LieGen.smul c h
  | bracket _ _ h1 h2 => exact Family.LieGen.bracket h1 h2

/-- **Proposition `arch-prop:finite`.** Let `f_θ(x)` be a family of functions that is analytic in
`θ`. There is a finite set `X₀` of inputs with the following property. If a `C¹` function `H` on
an open set `U` satisfies `⟨∇H, ∇_θ f^i_θ(x)⟩ = 0` on `U` for all `x ∈ X₀` and all `i`, then `H`
is a conservation law of the family on `U`, and `⟨∇H, ∇_θ f^i_θ(x)⟩ = 0` on `U` for every input
`x`. If moreover `K = D`, that is, `K(θ₁) = D` at some parameter `θ₁`, then `H` is constant on
every connected component of `U`. -/
theorem finite_inputs (hF : ∀ x i, AnalyticOnNhd ℝ (fun θ => F.f θ x i) univ) :
    ∃ X₀ : Finset X, ∀ (U : Set E) (H : E → ℝ), IsOpen U → ContDiffOn ℝ 1 H U →
      (∀ θ ∈ U, ∀ x ∈ X₀, ∀ i, ⟪∇ H θ, F.field θ x i⟫ = 0) →
        F.IsLaw U H ∧ (∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) ∧
        ((∃ θ₁, F.lieRank θ₁ = finrank ℝ E) →
          ∀ θ ∈ U, ∀ θ' ∈ connectedComponentIn U θ, H θ' = H θ) := by
  classical
  have hfa : ∀ x i, AnalyticOnNhd ℝ (fun θ => F.field θ x i) univ := fun x i =>
    Graph.analyticOnNhd_gradient_of_analyticOnNhd (hF x i)
  have hfs : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i := fun x i => (hfa x i).contDiff
  -- a parameter of maximal rank
  obtain ⟨θ₀, hθ₀⟩ := exists_forall_lieDim_le F.gens
  have hmax : ∀ θ, F.lieRank θ ≤ F.lieRank θ₀ := fun θ => by
    rw [Family.lieRank_eq, Family.lieRank_eq]; exact hθ₀ θ
  obtain ⟨S, g, hg, hg0, hle⟩ := F.exists_finset_analytic_le_lieRank_restrict hfa θ₀
  have hdense : Dense {θ | g θ ≠ 0} := Family.dense_ne_zero_of_analytic hg hg0
  -- where `g ≠ 0` the inputs of `S` give the whole Lie algebra
  have heval : ∀ θ, g θ ≠ 0 → (F.restrictInputs S).lieEval θ = F.lieEval θ := fun θ hθ => by
    have hsub : (F.restrictInputs S).lieEval θ ≤ F.lieEval θ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨Y, hY, rfl⟩
      exact (lieGen_of_restrictInputs hY).mem_lieEval θ
    refine Submodule.eq_of_le_of_finrank_le hsub ?_
    have := hle θ hθ
    have := hmax θ
    unfold Family.lieRank at *
    omega
  refine ⟨S, fun U H hU hH horth => ?_⟩
  have hfs' : ∀ (x : (S : Set X)) i, ContDiff ℝ ∞ fun θ => (F.restrictInputs S).field θ x i :=
    fun x i => hfs x.1 i
  -- `∇H` annihilates the Lie algebra of the inputs of `S`
  have hann : ∀ θ ∈ U, ∀ w ∈ (F.restrictInputs S).lieEval θ, ⟪∇ H θ, w⟫ = 0 := by
    intro θ hθ w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨Y, hY, rfl⟩ := hw
      exact Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one hfs' hU hH
        (fun θ' hθ' x i => horth θ' hθ' x.1 x.2 i) hY θ hθ
    | zero => exact inner_zero_right _
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  -- orthogonality to every field, first where `g ≠ 0`, then on `U` by continuity
  have hall : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0 := by
    intro θ hθ x i
    have hcont : ContinuousOn (fun θ => ⟪∇ H θ, F.field θ x i⟫) U :=
      (Family.continuousOn_gradient hU hH).inner (hfs x i).continuous.continuousOn
    refine Set.EqOn.of_subset_closure (s := U ∩ {θ | g θ ≠ 0}) (g := fun _ => (0 : ℝ))
      (fun θ' hθ' => ?_) hcont continuousOn_const inter_subset_left
      (hdense.open_subset_closure_inter hU) hθ
    refine hann θ' hθ'.1 _ ?_
    rw [heval θ' hθ'.2]
    exact (Family.LieGen.field x i).mem_lieEval θ'
  refine ⟨⟨hU, hH, fun θ hθ x _ i => hall θ hθ x i⟩, hall, fun ⟨θ₁, hθ₁⟩ θ hθ θ' hθ' => ?_⟩
  -- `K = D`: the maximal rank is `D`, hence `K(θ) = D` where `g ≠ 0`
  have hD : ∀ θ, g θ ≠ 0 → F.lieRank θ = finrank ℝ E := fun θ hθ' => by
    have h1 := hle θ hθ'
    have h2 := F.lieRank_restrictInputs_le S θ
    have h3 := hmax θ₁
    have h4 : F.lieRank θ ≤ finrank ℝ E := Submodule.finrank_le _
    omega
  have hCo : IsOpen (connectedComponentIn U θ) := hU.connectedComponentIn
  have hCU : connectedComponentIn U θ ⊆ U := connectedComponentIn_subset U θ
  exact Family.eq_of_lieRank_eq_finrank_one (S := {θ | g θ ≠ 0}) hfs hCo
    (isPreconnected_connectedComponentIn) (hH.mono hCU)
    (fun θ₂ h₂ x i => hall θ₂ (hCU h₂) x i) (by rw [hdense.closure_eq]; exact subset_univ _)
    (fun θ₂ h₂ _ => hD θ₂ h₂) hθ' (mem_connectedComponentIn hθ)

end ConservationLaws.Appendix.FiniteInputs
