/-
**Theorem `thm:complete` without hypothesis, and Theorem `app-thm:exp`**
(sections/results.tex, sections/appendix/g-other.tex).

`ExpKernelStatement` is proved (`expKernelStatement_holds`, `ExpKernel/Main.lean`), so the
statements of `Complete.lean` and `BalanceCount.lean` hold without it:
* `complete_main`: rank form of `thm:complete` (`K(θ) + S = D` off the zero set of a real-analytic
  `g ≢ 0`);
* `complete_laws_main`: every `C¹` law is locally a `C¹` function of the `S` laws `Λ_{ℓ,k}`.

Theorem `app-thm:exp` for `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, any architecture `h ≥ 1`:
* (a) with biases: `expThm_a_kernel` (`N(θ) = span{ζ_{ℓ,k}(θ)}` and `dim N(θ) = S` off the zero set
  of a real-analytic `g ≢ 0`), `expThm_a_rank` (`K(θ) + S = D` there), `expThm_a_laws` (every
  conservation law is locally a function of the `S` laws `Λ_{ℓ,k} = b_{ℓ,k} − (γ/2)‖W_{ℓ+1}[:,k]‖²`);
* (b) without biases: `expThm_b_kernel` (`N(θ) = 0` off the zero set of a real-analytic `g ≢ 0`),
  `expThm_b_noLaw` (no nonconstant `C¹` law on a connected open set).
-/
import ConservationLaws.ExpKernel.NoBias
import ConservationLaws.BalanceCount
import ConservationLaws.NoLawC1

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Module Set

/-- **Theorem `thm:complete`, rank form** (no hypothesis). Let `σ` be real-analytic, not affine,
with property (H). For every architecture `d = (d_0, …, d_h)`, `h ≥ 1`, with biases there is a
real-analytic `g ≢ 0` on the parameter space with `K(θ) + S = D` whenever `g(θ) ≠ 0`. -/
theorem complete_main {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) (hH : ∃ p q r : ℝ, PropertyH σ p q r) {h : ℕ}
    (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family σ ∅).lieRank θ + Fintype.card (layered d True).Hidden
          = finrank ℝ (layered d True).Param :=
  complete_of_exp expKernelStatement_holds hσ hna hH hh d hd

/-- **Theorem `thm:complete`** (Completeness, no hypothesis), the form "every conservation law is
locally `H(θ) = Ψ((Λ_{ℓ,k}(θ))_{ℓ,k})` with `Ψ` of class `C¹`", near every parameter `θ₀` with
`g(θ₀) ≠ 0` and no zero coordinate. -/
theorem complete_laws_main {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ univ) (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {p q r : ℝ}
    (hH : PropertyH σ p q r) {h : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
        ∀ (U : Set (layered d True).Param), IsOpen U → θ₀ ∈ U →
        ∀ H : (layered d True).Param → ℝ, ContDiffOn ℝ 1 H U →
          (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0) →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d True).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d True).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d True).Hidden => Graph.Lambda p q r v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d True).Hidden => Graph.Lambda p q r v.1 θ :=
  complete_laws_of_exp expKernelStatement_holds hσ hna hH hh d hd

/-- `c e^{γ z}` is real-analytic. -/
theorem analyticOnNhd_cexp (c γ : ℝ) : AnalyticOnNhd ℝ (fun z => c * Real.exp (γ * z)) univ :=
  fun _ _ => analyticAt_const.mul (AnalyticAt.rexp' (analyticAt_const.mul analyticAt_id))

/-- `c e^{γ z}` is not affine for `c, γ ≠ 0`. -/
theorem cexp_not_affine {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ¬ ∃ a b : ℝ, (fun z => c * Real.exp (γ * z)) = fun z => a * z + b := by
  rintro ⟨a, b, hab⟩
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  have h2 := congrFun hab (-1)
  simp only [mul_zero, Real.exp_zero, mul_one, zero_add, mul_neg, mul_one] at h0 h1 h2
  have e1 := Real.add_one_lt_exp hγ
  have e2 := Real.add_one_lt_exp (neg_ne_zero.mpr hγ)
  have hsum : c * (Real.exp γ + Real.exp (-γ) - 2) = 0 := by linarith
  have := (mul_eq_zero.mp hsum).resolve_left hc
  linarith

/-- **Theorem `app-thm:exp` (a), kernel part.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, and every
architecture with biases, `h ≥ 1`: there is a real-analytic `g ≢ 0` (nonzero at `θexp`) such that
`N(θ) = span{ζ_{ℓ,k}(θ)}` and `dim N(θ) = S` whenever `g(θ) ≠ 0` ("for generic `θ`"). -/
theorem expThm_a_kernel {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ g (ExpNet.θexp c γ) ≠ 0 ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).kernel θ
            = layered.zetaSpan 0 1 γ θ ∧
          finrank ℝ (((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
            = Fintype.card (layered d True).Hidden := by
  have h0 : finrank ℝ (((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).kernel
      (ExpNet.θexp c γ)) ≤ Fintype.card (layered d True).Hidden := by
    rw [ExpNet.kernel_eq_zetaSpan hd (by omega) hc hγ]
    exact ExpNet.finrank_zetaSpan_le _ _ _ _
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d True).exists_analytic_finrank_kernel_le
    (analyticOnNhd_cexp c γ) h0
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  have hnd : ∀ v, (layered d True).IsHidden v →
      (∃ a, (layered d True).adj a v ∧ 0 * Graph.weight θ a v ≠ 0) ∨
        ((layered d True).biased v ∧ 0 * Graph.bias θ v + 1 ≠ 0) :=
    fun v hv => Or.inr ⟨layered.biased_of_isHidden d v hv, by simp⟩
  have hli := Graph.linearIndependent_zeta 0 1 γ θ hnd
  have hset : layered.zetaSpan 0 1 γ θ
      = Submodule.span ℝ (Set.range fun v : (layered d True).Hidden => Graph.zeta 0 1 γ v.1 θ) := by
    unfold layered.zetaSpan
    congr 1
    ext ξ
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨v.1, v.2, rfl⟩
  have hle : layered.zetaSpan 0 1 γ θ
      ≤ ((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).kernel θ := by
    rw [hset]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    exact Graph.zeta_mem_kernel (propertyH_exp c hγ) (ExpNet.hK_σe c γ) v.2
      (Or.inl (layered.biased_of_isHidden d v.1 v.2)) θ
  have hdim : finrank ℝ (layered.zetaSpan 0 1 γ θ) = Fintype.card (layered d True).Hidden := by
    rw [hset, finrank_span_eq_card hli]
  have hK := hgK θ hθ
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨heq.symm, by rw [← heq, hdim]⟩

/-- **Theorem `app-thm:exp` (a), rank form**: `K(θ) + S = D` off the zero set of a real-analytic
`g ≢ 0`, for `σ(z) = c e^{γ z}` with biases. -/
theorem expThm_a_rank {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).lieRank θ
            + Fintype.card (layered d True).Hidden = finrank ℝ (layered d True).Param :=
  complete_main (analyticOnNhd_cexp c γ) (cexp_not_affine hc hγ) ⟨0, 1, γ, propertyH_exp c hγ⟩
    hh d hd

/-- **Theorem `app-thm:exp` (a), laws**: every conservation law on an open set is locally a `C¹`
function of the `S` laws `Λ_{ℓ,k}` (`Graph.Lambda 0 1 γ`, i.e. `b_{ℓ,k} − (γ/2)‖W_{ℓ+1}[:,k]‖²`),
near every parameter `θ₀` with `g(θ₀) ≠ 0` and no zero coordinate. -/
theorem expThm_a_laws {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 → (∀ i, θ₀ i ≠ 0) →
        ∀ (U : Set (layered d True).Param), IsOpen U → θ₀ ∈ U →
        ∀ H : (layered d True).Param → ℝ, ContDiffOn ℝ 1 H U →
          (∀ θ ∈ U, ∀ x o, ⟪∇ H θ,
            ((layered d True).family (fun z => c * Real.exp (γ * z)) ∅).field θ x o⟫ = 0) →
          ∃ V' ∈ 𝓝 θ₀, ∃ W : Set ((layered d True).Hidden → ℝ), IsOpen W ∧
            ∃ Ψ : ((layered d True).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
              ∀ θ ∈ V', (fun v : (layered d True).Hidden => Graph.Lambda 0 1 γ v.1 θ) ∈ W ∧
                H θ = Ψ fun v : (layered d True).Hidden => Graph.Lambda 0 1 γ v.1 θ :=
  complete_laws_main (analyticOnNhd_cexp c γ) (cexp_not_affine hc hγ) (propertyH_exp c hγ) hh d hd

/-- **Theorem `app-thm:exp` (b), kernel part.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, and every
architecture without biases, `h ≥ 1`: there is a real-analytic `g ≢ 0` (nonzero at `θexp`) with
`N(θ) = 0` whenever `g(θ) ≠ 0`. -/
theorem expThm_b_kernel {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ g (ExpNet.θexp c γ) ≠ 0 ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => c * Real.exp (γ * z)) ∅).kernel θ = ⊥ := by
  have h0 : finrank ℝ (((layered d False).family (fun z => c * Real.exp (γ * z)) ∅).kernel
      (ExpNet.θexp c γ)) ≤ 0 := by
    rw [ExpNet.kernel_eq_bot_noBias hd (by omega) hc hγ, finrank_bot]
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_finrank_kernel_le
    (analyticOnNhd_cexp c γ) h0
  exact ⟨g, hg, hg0, fun θ hθ => Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgK θ hθ))⟩

/-- **Theorem `app-thm:exp` (b), laws**: without biases there is no nonconstant `C¹` conservation
law on any connected open set of parameters. -/
theorem expThm_b_noLaw {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) {h : ℕ} (hh : 1 ≤ h)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ,
      ((layered d False).family (fun z => c * Real.exp (γ * z)) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have h1 := (layered d False).finrank_le_lieRank_add_kernel (fun z => c * Real.exp (γ * z))
    (ExpNet.θexp c γ)
  rw [ExpNet.kernel_eq_bot_noBias hd (by omega) hc hγ, finrank_bot, add_zero] at h1
  have h2 : ((layered d False).family (fun z => c * Real.exp (γ * z)) ∅).lieRank
      (ExpNet.θexp c γ) ≤ finrank ℝ (layered d False).Param := Submodule.finrank_le _
  exact (layered d False).eq_of_lieRank_eq_finrank_one (analyticOnNhd_cexp c γ) (le_antisymm h2 h1)
    hU hconn hH1 horth hθ hθ'

end ConservationLaws
