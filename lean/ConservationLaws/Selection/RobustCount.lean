/-
**Corollary `cor:robustcount`**: exactly `D - K` independent quantities on `ℳ` are insensitive to
the reweightings (sections/selection.tex, subsection "The Symmetry–Conservation Law Gap").

Setting (the paragraph before Theorem `thm:gap`): a family with smooth fields `X^i_x`, whose Lie
rank `K(θ)` is locally constant at `θ_*`; `m` scalar observations `F_j(θ) = f^{i_j}_θ(x_j)` whose
gradients `∇F_j = X^{i_j}_{x_j}` span the space `W(θ) = span {X^i_x(θ)}` for all `θ` in an open set
`U ∋ θ_*` (the paper: "These gradients continue to span `W` on a neighborhood. Thus the laws for
`F` are precisely the laws of the architecture there").

By Theorem `thm:weights` (`Selection.weights_iff`, `Selection/Weights.lean`) the quantities on
`ℳ = F⁻¹(y)` insensitive to the reweightings are the restrictions to `ℳ` of the laws for `F`; their
independence at `θ_*` is the linear independence of the restricted differentials
`dH_i(θ_*)|_{T_{θ_*}ℳ}` with `T_{θ_*}ℳ = (span ∇F_j(θ_*))^⊥` (as in
`Selection.linearIndependent_restrict`). The statement proved here:

* `Selection.robustcount`: (i) there are laws `H_1, …, H_{D-K}` for `F` on an open neighbourhood
  of `θ_*` (as small as wanted) whose restricted differentials at `θ_*` are linearly independent;
  (ii) any laws `H_1, …, H_n` for `F` on an open neighbourhood of `θ_*` inside `U` with linearly
  independent restricted differentials at `θ_*` have `n ≤ D - K`.

Part (ii) uses that `C¹` laws are annihilated by the whole Lie algebra
(`Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one`), part (i) Theorem `app-thm:MGP`
(`Family.exists_complete_laws`).
-/
import ConservationLaws.LawCount
import ConservationLaws.Selection.Gap

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Selection

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter Module Submodule

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The observations `F_j(θ) = f^{i_j}_θ(x_j)` of a family. -/
def obs (Fam : Family E X ι) {m : ℕ} (xs : Fin m → X) (is : Fin m → ι) : Fin m → E → ℝ :=
  fun j θ => Fam.f θ (xs j) (is j)

theorem gradient_obs (Fam : Family E X ι) {m : ℕ} (xs : Fin m → X) (is : Fin m → ι) (j : Fin m)
    (θ : E) : ∇ (obs Fam xs is j) θ = Fam.field θ (xs j) (is j) := rfl

/-- The differential at `θ_*` of `H`, restricted to `T_{θ_*}ℳ = (span ∇F_j(θ_*))^⊥`. -/
noncomputable def restrictDiff {m : ℕ} (F : Fin m → E → ℝ) (θs : E) (H : E → ℝ) :
    (span ℝ (range fun j => ∇ (F j) θs))ᗮ →L[ℝ] ℝ :=
  (innerSL ℝ (∇ H θs)).comp ((span ℝ (range fun j => ∇ (F j) θs))ᗮ).subtypeL

/-- Independent restricted differentials come from independent gradients. -/
theorem linearIndependent_of_restrictDiff {m n : ℕ} {F : Fin m → E → ℝ} {θs : E}
    {H : Fin n → E → ℝ} (h : LinearIndependent ℝ fun i => restrictDiff F θs (H i)) :
    LinearIndependent ℝ fun i => ∇ (H i) θs := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  refine h c (ContinuousLinearMap.ext fun v => ?_)
  have : ∑ i, c i * ⟪∇ (H i) θs, (v : E)⟫ = 0 := by
    have := congrArg (fun w => ⟪w, (v : E)⟫) hc
    simpa [sum_inner, inner_smul_left] using this
  simpa [restrictDiff] using this

/-- **Corollary `cor:robustcount`** (in the setting of Theorem `thm:gap`): exactly `D - K`
independent quantities on `ℳ` are insensitive to the reweightings. Let the fields of `Fam` be
smooth, let `K(θ) = K(θ_*)` near `θ_*`, and let the gradients of the observations
`F_j = f^{i_j}(x_j)` span all fields `X^i_x(θ)` for `θ` in the open set `U ∋ θ_*`. Then

(i) every neighbourhood of `θ_*` contains an open neighbourhood `V ⊆ U` of `θ_*` with
`D - K(θ_*)` laws for `F` on `V` whose differentials restricted to `T_{θ_*}ℳ` are linearly
independent;

(ii) if `H_1, …, H_n` are laws for `F` on an open set `V` with `θ_* ∈ V ⊆ U` whose
restricted differentials at `θ_*` are linearly independent, then `n ≤ D - K(θ_*)`.

(The identification of the insensitive quantities with restrictions of laws for `F` is Theorem
`thm:weights`, `Selection.weights_iff`.) -/
theorem robustcount {Fam : Family E X ι} (hFam : ∀ x i, ContDiff ℝ ∞ fun θ => Fam.field θ x i)
    {m : ℕ} (xs : Fin m → X) (is : Fin m → ι) {U : Set E} (hU : IsOpen U)
    (hspanW : ∀ θ ∈ U, ∀ x i,
      Fam.field θ x i ∈ span ℝ (range fun j => ∇ (obs Fam xs is j) θ))
    {θs : E} (hθs : θs ∈ U) (hK : ∀ᶠ θ in 𝓝 θs, Fam.lieRank θ = Fam.lieRank θs) :
    (∀ s ∈ 𝓝 θs, ∃ V ⊆ s, IsOpen V ∧ θs ∈ V ∧ V ⊆ U ∧
      ∃ H : Fin (finrank ℝ E - Fam.lieRank θs) → E → ℝ,
        (∀ i, IsLawFor (obs Fam xs is) V (H i)) ∧
        LinearIndependent ℝ fun i => restrictDiff (obs Fam xs is) θs (H i)) ∧
    ∀ (V : Set E), IsOpen V → θs ∈ V → V ⊆ U → ∀ (n : ℕ) (H : Fin n → E → ℝ),
      (∀ i, IsLawFor (obs Fam xs is) V (H i)) →
      LinearIndependent ℝ (fun i => restrictDiff (obs Fam xs is) θs (H i)) →
      n ≤ finrank ℝ E - Fam.lieRank θs := by
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨V, hVs, hVo, hθV, H, hH, horth, hli, -, -⟩ :=
      Family.exists_complete_laws hFam hK (Filter.inter_mem hs (hU.mem_nhds hθs))
    have hlaw : ∀ i, IsLawFor (obs Fam xs is) V (H i) := fun i =>
      ⟨(hH i).of_le (by exact_mod_cast le_top), fun θ hθ j => by
        rw [gradient_obs]; exact horth i θ hθ _ _⟩
    refine ⟨V, fun θ hθ => (hVs hθ).1, hVo, hθV, fun θ hθ => (hVs hθ).2, H, hlaw, ?_⟩
    exact linearIndependent_restrict hlaw hθV (hli θs hθV)
  · intro V hVo hθV hVU n H hH hli
    -- laws for `F` are laws of the family on `V`
    have horth : ∀ i, ∀ θ ∈ V, ∀ x k, ⟪∇ (H i) θ, Fam.field θ x k⟫ = 0 := by
      intro i θ hθ x k
      have hmem := hspanW θ (hVU hθ) x k
      have h1 : ∇ (H i) θ ∈ (span ℝ (range fun j => ∇ (obs Fam xs is j) θ))ᗮ :=
        (mem_orthogonal_span_range _ _).2 fun j => by
          rw [real_inner_comm]; exact (hH i).orth θ hθ j
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hmem h1
    have := Family.lieRank_add_card_le_of_laws_of_contDiffOn_one hFam hVo
      (fun i => (hH i).contDiffOn) horth hθV (linearIndependent_of_restrictDiff hli)
    rw [Fintype.card_fin] at this
    omega

end Selection

end ConservationLaws
