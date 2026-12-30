/-
**Counting the conservation laws with the theorem of Frobenius**: Theorem `app-thm:MGP`.

Paper: `sections/appendix/d-monomial.tex`, Theorem `app-thm:MGP` (quoted there from Marcotte,
Gribonval, Peyré 2023, Theorem 3.3), and Appendix A, "Counting laws"
(`sections/appendix/a-setting.tex`): "near a parameter at which `K(θ)` is locally constant there
are exactly `D - K(θ)` independent conservation laws".

For an abstract family with smooth fields `X^i_x` (all inputs `x`, as in `Family.LieGen`):

* `Family.LieGen.inner_gradient_eq_zero_of_contDiffOn_one`: a conservation law of class `C¹` is
  annihilated by every element of the Lie algebra `𝔏` (the paper's argument, "composing the local
  flows for times `t, t, -t, -t`", is replaced by `Frobenius.fderiv_apply_lieBracket_eq_zero`,
  a flow box argument). The earlier version `Family.LieGen.inner_gradient_eq_zero` needed `C²`.
* `Family.lieRank_add_card_le_of_laws_of_contDiffOn_one`: `m` laws of class `C¹` with independent
  gradients at `θ` give `K(θ) + m ≤ D` (no more than `D - K` independent laws).
* `Family.exists_complete_laws`: **Theorem `app-thm:MGP`**: if `K(θ) = K(θ₀)` near `θ₀`, then in
  arbitrarily small open neighbourhoods `U` of `θ₀` there are `D - K(θ₀)` smooth laws on `U` with
  linearly independent gradients at every point of `U`, whose gradients span `(ev_θ 𝔏)^⊥`, and
  every `C^r` law (`r ≥ 1`) on `U` is a `C^r` function of them on all of `U`.
* `Family.exists_complete_laws_of_isMax`: the same at a point where `K` attains its maximum.
* `Family.mgp_count`: "exactly `D - K` independent laws": existence and the upper bound together.
-/
import ConservationLaws.Frobenius
import ConservationLaws.ForMathlib.Frobenius.BracketC1

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter Module VectorField

namespace Family

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Family E X ι}

theorem fderiv_eq_inner_gradient (f : E → ℝ) (θ v : E) : fderiv ℝ f θ v = ⟪∇ f θ, v⟫ :=
  (InnerProductSpace.toDual_symm_apply (x := v) (y := fderiv ℝ f θ)).symm

/-- Gradients are linearly independent iff the differentials are. -/
theorem linearIndependent_gradient_iff {κ : Type*} [Fintype κ] {H : κ → E → ℝ} {θ : E} :
    LinearIndependent ℝ (fun j => ∇ (H j) θ) ↔ LinearIndependent ℝ fun j => fderiv ℝ (H j) θ := by
  have hv : ∀ (c : κ → ℝ) (v : E),
      (∑ j, c j • fderiv ℝ (H j) θ) v = ⟪∑ j, c j • ∇ (H j) θ, v⟫ := by
    intro c v
    simp only [sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply, inner_smul_left, fderiv_eq_inner_gradient, smul_eq_mul]
    simp
  have key : ∀ c : κ → ℝ, (∑ j, c j • ∇ (H j) θ = 0) ↔ ∑ j, c j • fderiv ℝ (H j) θ = 0 := by
    intro c
    constructor
    · intro h
      ext v
      rw [hv, h, inner_zero_left]
      rfl
    · intro h
      have := hv c (∑ j, c j • ∇ (H j) θ)
      rw [h] at this
      exact inner_self_eq_zero.1 this.symm
  simp only [Fintype.linearIndependent_iff]
  exact forall_congr' fun c => imp_congr_left (key c)

/-- **A conservation law of class `C¹` is annihilated by all elements of the Lie algebra**
(Appendix A, "Counting laws": "For `C¹` laws this follows by composing the local flows for times
`t, t, -t, -t`"). Let the fields `X^i_x` be smooth and let `H` be `C¹` on the open set `U` with
`⟨∇H(θ), X^i_x(θ)⟩ = 0` on `U`. Then `⟨∇H(θ), Z(θ)⟩ = 0` for all `Z ∈ 𝔏` and `θ ∈ U`. -/
theorem LieGen.inner_gradient_eq_zero_of_contDiffOn_one
    (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0) {Y : E → E} (hY : F.LieGen Y) :
    ∀ θ ∈ U, ⟪∇ H θ, Y θ⟫ = 0 := by
  induction hY with
  | field x i => exact fun θ hθ => horth θ hθ x i
  | add _ _ ihY ihZ =>
    intro θ hθ
    rw [Pi.add_apply, inner_add_right, ihY θ hθ, ihZ θ hθ, add_zero]
  | smul c _ ih =>
    intro θ hθ
    rw [Pi.smul_apply, inner_smul_right, ih θ hθ, mul_zero]
  | @bracket Y Z hY hZ ihY ihZ =>
    intro θ hθ
    have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have := Frobenius.fderiv_apply_lieBracket_eq_zero ((hY.contDiff hF).of_le h2)
      ((hZ.contDiff hF).of_le (by exact_mod_cast le_top)) hU hH
      (fun θ hθ => by rw [fderiv_eq_inner_gradient]; exact ihY θ hθ)
      (fun θ hθ => by rw [fderiv_eq_inner_gradient]; exact ihZ θ hθ) θ hθ
    rwa [fderiv_eq_inner_gradient] at this

/-- **No more than `D - K(θ)` independent laws** (Appendix A, "Counting laws"), for laws of class
`C¹`: if `H_j`, `j ∈ κ`, are `C¹` on the open set `U` with `⟨∇H_j, X^i_x⟩ = 0` on `U`, then at every
`θ ∈ U` where the `∇H_j(θ)` are linearly independent, `K(θ) + |κ| ≤ D`. -/
theorem lieRank_add_card_le_of_laws_of_contDiffOn_one
    (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    {U : Set E} (hU : IsOpen U) {κ : Type*} [Fintype κ] {H : κ → E → ℝ}
    (hH : ∀ j, ContDiffOn ℝ 1 (H j) U)
    (horth : ∀ j, ∀ θ ∈ U, ∀ x i, ⟪∇ (H j) θ, F.field θ x i⟫ = 0) {θ : E} (hθ : θ ∈ U)
    (hli : LinearIndependent ℝ fun j => ∇ (H j) θ) :
    F.lieRank θ + Fintype.card κ ≤ finrank ℝ E := by
  have h := lieRank_add_finrank_le (F := F) (θ := θ)
    (W := Submodule.span ℝ (range fun j => ∇ (H j) θ)) ?_
  · rwa [finrank_span_eq_card hli] at h
  · intro w hw Y hY
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact hY.inner_gradient_eq_zero_of_contDiffOn_one hF hU (hH j) (horth j) θ hθ
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

/-- **Theorem `app-thm:MGP`** (Marcotte, Gribonval, Peyré 2023, Theorem 3.3; a consequence of the
theorem of Frobenius). Let the fields `X^i_x` be smooth and let `K(θ) = K(θ₀)` for all `θ` near
`θ₀`. Then every neighbourhood `s` of `θ₀` contains an open neighbourhood `U` of `θ₀` with smooth
conservation laws `H_1, …, H_{D-K(θ₀)}` on `U` whose gradients are linearly independent at every
point of `U` and span `(ev_θ 𝔏)^⊥` there, such that every conservation law `G` of class `C^r`
(`r ≥ 1`) on `U` is a `C^r` function of `H_1, …, H_{D-K(θ₀)}` on all of `U`:
`G = Ψ(H_1, …, H_{D-K(θ₀)})` on `U` with `Ψ` of class `C^r` on an open set `W` containing the image
of `U`. -/
theorem exists_complete_laws (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i) {θ₀ : E}
    (hK : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀) {s : Set E} (hs : s ∈ 𝓝 θ₀) :
    ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧ ∃ H : Fin (finrank ℝ E - F.lieRank θ₀) → E → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (H j) U) ∧
      (∀ j, ∀ θ ∈ U, ∀ x i, ⟪∇ (H j) θ, F.field θ x i⟫ = 0) ∧
      (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ) ∧
      (∀ θ ∈ U, Submodule.span ℝ (range fun j => ∇ (H j) θ) = (F.lieEval θ)ᗮ) ∧
      ∀ {r : ℕ∞}, 1 ≤ r → ∀ G : E → ℝ, ContDiffOn ℝ r G U →
        (∀ θ ∈ U, ∀ x i, ⟪∇ G θ, F.field θ x i⟫ = 0) →
        ∃ W : Set (Fin (finrank ℝ E - F.lieRank θ₀) → ℝ), IsOpen W ∧
          ∃ Ψ : (Fin (finrank ℝ E - F.lieRank θ₀) → ℝ) → ℝ, ContDiffOn ℝ r Ψ W ∧
            ∀ θ ∈ U, (fun j => H j θ) ∈ W ∧ G θ = Ψ fun j => H j θ := by
  classical
  -- Lie elements whose values at `θ₀` form a basis of `ev_{θ₀} 𝔏`
  obtain ⟨b, hbsub, hbspan, hbli⟩ :=
    exists_linearIndependent ℝ {w | ∃ Y, F.LieGen Y ∧ Y θ₀ = w}
  have : Fintype b := hbli.setFinite.fintype
  choose Z hZ hZw using fun w : b => hbsub w.2
  have hli0 : LinearIndependent ℝ fun w : b => Z w θ₀ := by
    have : (fun w : b => Z w θ₀) = fun w : b => (w : E) := funext hZw
    rw [this]
    exact hbli
  have hcard : F.lieRank θ₀ = Fintype.card b := by
    unfold lieRank lieEval
    rw [← hbspan]
    have := finrank_span_eq_card hbli
    rwa [Subtype.range_coe] at this
  have hZcd : ∀ w, ContDiff ℝ ∞ (Z w) := fun w => (hZ w).contDiff hF
  have hcont : ContinuousAt (fun θ => fun w : b => Z w θ) θ₀ :=
    continuousAt_pi.mpr fun w => (hZcd w).continuous.continuousAt
  have hli : ∀ᶠ θ in 𝓝 θ₀, LinearIndependent ℝ fun w : b => Z w θ :=
    hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli0)
  have hspan : ∀ᶠ θ in 𝓝 θ₀,
      Submodule.span ℝ (range fun w : b => Z w θ) = F.lieEval θ := by
    filter_upwards [hli, hK] with θ hθli hθK
    have hle : Submodule.span ℝ (range fun w : b => Z w θ) ≤ F.lieEval θ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact (hZ w).mem_lieEval θ
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hθli]
    unfold lieRank at hθK hcard
    omega
  have hinv : ∀ᶠ θ in 𝓝 θ₀, ∀ v w, lieBracket ℝ (Z v) (Z w) θ ∈
      Submodule.span ℝ (range fun u : b => Z u θ) := by
    filter_upwards [hspan] with θ hθ v w
    rw [hθ]
    exact (LieGen.bracket (hZ v) (hZ w)).mem_lieEval θ
  -- the first integrals of the frame
  obtain ⟨Hv, hHcd, -, -, hHli, hker, hloc⟩ := Frobenius.exists_firstIntegrals_of_involutive
    (F := ℝ) (n := ⊤) (by simp) hZcd hli0 hinv
  obtain ⟨U, hUs, hUo, hθ₀U, σ, hσ, hσH, hGσ⟩ :=
    hloc _ (Filter.inter_mem hs (hHcd.and (hHli.and (hker.and (hspan.and hK)))))
  have hUs' : U ⊆ s := fun θ hθ => (hUs hθ).1
  -- reindexing `D - K(θ₀) = D - card b`
  let e : Fin (finrank ℝ E - F.lieRank θ₀) ≃ Fin (finrank ℝ E - Fintype.card b) :=
    finCongr (by rw [hcard])
  let H : Fin (finrank ℝ E - F.lieRank θ₀) → E → ℝ := fun j θ => Hv θ (e j)
  have hHj : ∀ θ ∈ U, ∀ j, HasFDerivAt (H j)
      ((ContinuousLinearMap.proj (e j) : (Fin (finrank ℝ E - Fintype.card b) → ℝ) →L[ℝ] ℝ).comp
        (fderiv ℝ Hv θ)) θ := fun θ hθ j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ E - Fintype.card b) => ℝ)
      (e j)).hasFDerivAt.comp θ ((hUs hθ).2.1.differentiableAt (by simp)).hasFDerivAt
  have hHann : ∀ θ ∈ U, ∀ j, ∀ v ∈ F.lieEval θ, fderiv ℝ (H j) θ v = 0 := by
    intro θ hθ j v hv
    obtain ⟨-, -, -, hθker, hθspan, -⟩ := hUs hθ
    rw [(hHj θ hθ j).fderiv, ContinuousLinearMap.comp_apply]
    have : v ∈ LinearMap.ker
        (fderiv ℝ Hv θ : E →ₗ[ℝ] Fin (finrank ℝ E - Fintype.card b) → ℝ) := by
      rw [hθker, hθspan]; exact hv
    have h0 : fderiv ℝ Hv θ v = 0 := this
    simp [h0]
  have hHli' : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ := by
    intro θ hθ
    rw [linearIndependent_gradient_iff]
    exact (hUs hθ).2.2.1.comp e e.injective
  refine ⟨U, hUs', hUo, hθ₀U, H, ?_, ?_, hHli', ?_, ?_⟩
  · intro j θ hθ
    exact ((contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (e j)).contDiffAt.comp θ
      (hUs hθ).2.1).contDiffWithinAt
  · intro j θ hθ x i
    rw [← fderiv_eq_inner_gradient]
    exact hHann θ hθ j _ ((LieGen.field x i).mem_lieEval θ)
  · intro θ hθ
    have hle : Submodule.span ℝ (range fun j => ∇ (H j) θ) ≤ (F.lieEval θ)ᗮ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
      rw [real_inner_comm, ← fderiv_eq_inner_gradient]
      exact hHann θ hθ j u hu
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card (hHli' θ hθ), Fintype.card_fin]
    have h1 := (F.lieEval θ).finrank_add_finrank_orthogonal
    have h2 := (hUs hθ).2.2.2.2.2
    have h3 := Submodule.finrank_le (F.lieEval θ₀)
    unfold lieRank at h2 ⊢
    omega
  · intro r hr G hG hGorth
    -- `G` is killed by the frame on `U`
    have hG1 : ContDiffOn ℝ 1 G U := hG.of_le (by exact_mod_cast hr)
    have hGZ : ∀ θ ∈ U, ∀ w, fderiv ℝ G θ (Z w θ) = 0 := by
      intro θ hθ w
      rw [fderiv_eq_inner_gradient]
      exact (hZ w).inner_gradient_eq_zero_of_contDiffOn_one hF hUo hG1 hGorth θ hθ
    have hGeq := hGσ G (hG1.differentiableOn (by simp)) hGZ
    let ρ : (Fin (finrank ℝ E - F.lieRank θ₀) → ℝ) → Fin (finrank ℝ E - Fintype.card b) → ℝ :=
      fun w j' => w (e.symm j')
    have hρ : ContDiff ℝ ∞ ρ := contDiff_pi.2 fun j' =>
      contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (e.symm j')
    have hρH : ∀ θ, ρ (fun j => H j θ) = Hv θ := fun θ => by
      funext j'
      simp [ρ, H]
    have hσρ : ContDiff ℝ ∞ fun w => σ (ρ w) := hσ.comp hρ
    refine ⟨(fun w => σ (ρ w)) ⁻¹' U, hUo.preimage hσρ.continuous, fun w => G (σ (ρ w)),
      hG.comp (hσρ.of_le (by exact_mod_cast le_top)).contDiffOn fun w hw => hw, fun θ hθ => ?_⟩
    simp only [mem_preimage, hρH]
    exact ⟨(hσH θ hθ).1, hGeq θ hθ⟩

/-- **Theorem `app-thm:MGP` at a parameter of maximal Lie rank**: if `K(θ₀) ≥ K(θ)` for all `θ`
(the generic value `K` of the paper), then `K` is locally constant at `θ₀`
(lower semicontinuity) and the conclusion of `Family.exists_complete_laws` holds. -/
theorem lieRank_eventually_eq_of_isMax (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    {θ₀ : E} (hmax : ∀ θ, F.lieRank θ ≤ F.lieRank θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀ := by
  filter_upwards [(isOpen_setOf_le_lieRank hF (F.lieRank θ₀)).mem_nhds
    (show F.lieRank θ₀ ≤ F.lieRank θ₀ from le_rfl)] with θ hθ
  exact le_antisymm (hmax θ) hθ

/-- **"There are exactly `D - K` independent conservation laws"** (Appendix A, "Counting laws";
Theorem `app-thm:MGP` and the sentence after it). Let the fields be smooth and `K(θ) = K(θ₀)` near
`θ₀`. Then (i) every neighbourhood of `θ₀` contains an open neighbourhood `U` of `θ₀` carrying
`D - K(θ₀)` smooth laws with linearly independent gradients at every point of `U`; and (ii) on every
open set `V`, `C¹` laws `H_j`, `j ∈ κ`, with independent gradients at a point `θ ∈ V` near `θ₀`
number at most `D - K(θ₀)`. -/
theorem mgp_count (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i) {θ₀ : E}
    (hK : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀) :
    (∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
      ∃ H : Fin (finrank ℝ E - F.lieRank θ₀) → E → ℝ, (∀ j, ContDiffOn ℝ ∞ (H j) U) ∧
        (∀ j, ∀ θ ∈ U, ∀ x i, ⟪∇ (H j) θ, F.field θ x i⟫ = 0) ∧
        ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (H j) θ) ∧
    ∀ᶠ θ in 𝓝 θ₀, ∀ (V : Set E), IsOpen V → θ ∈ V → ∀ (κ : Type*) [Fintype κ] (H : κ → E → ℝ),
      (∀ j, ContDiffOn ℝ 1 (H j) V) → (∀ j, ∀ θ' ∈ V, ∀ x i, ⟪∇ (H j) θ', F.field θ' x i⟫ = 0) →
      LinearIndependent ℝ (fun j => ∇ (H j) θ) → Fintype.card κ ≤ finrank ℝ E - F.lieRank θ₀ := by
  refine ⟨fun s hs => ?_, ?_⟩
  · obtain ⟨U, hUs, hUo, hθ₀U, H, hH, horth, hli, -, -⟩ := exists_complete_laws hF hK hs
    exact ⟨U, hUs, hUo, hθ₀U, H, hH, horth, hli⟩
  · filter_upwards [hK] with θ hθ V hV hθV κ _ H hH horth hli
    have := lieRank_add_card_le_of_laws_of_contDiffOn_one hF hV hH horth hθV hli
    omega

end Family

end ConservationLaws
