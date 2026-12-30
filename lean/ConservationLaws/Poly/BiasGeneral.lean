/-
Theorem `app-bias-thm` (Appendix E, networks with biases), the case where `σ` is not of the form
`a (z - z₀)^n + c`: full Lie rank at some parameter of every layered architecture
`(1, d_1, …, d_{h-1}, 1)` with biases, `h ≥ 2`, by the steps of the proof of the theorem in
Section `app-bias-sec`.

* Lemma `app-bias-lem:krylov`: the Krylov condition (`PolyRead.Kry`) holds at the slow point of
  the witness `app-bias-eq:chain` (`PolyWitness.exists_witness`, which also gives the
  nondegeneracy `G_i ≢ 0`, `G_i + G_j ≢ 0` of the proof of Lemma `app-bias-lem:E`), and it gives
  the fields `V_i` (`PolyRead.frm_of_kry`).
* Lemma `app-bias-lem:E`, first claim: a vector `λ = (β, κ)` orthogonal to `E_F(y)` has `β = 0`
  and `⟨κ, ∇_θ G(A; θ)⟩ = 0` (`PolyRead.lam_targets`: Lemma `app-bias-lem:freeze` (b) gives the
  symmetric matrix `M` and the identity `app-bias-eq:id`, and `Reading.reading` compares
  coefficients). So the constant fields `∂_{b_i}` and the fields `∇_θ G(A; θ)` have values in
  `E_F` (`PolyStep.mem_vertSp_Tf`).
* These fields generate a Lie algebra of rank `m + K_G` (`PolyStep.lieDim_Tf`), and
  `K_G = D_G` by the theorem for the tail `G` (induction on the depth, with the reduction to one
  input and one output `layered.exists_fullRank_of_scalar`; a tail with one layer of weights has
  full rank by `PolyBase.lieRank_one_layer`). This is the claim `app-bias-eq:claim`
  (`exists_claim_notShifted`).
* `app-bias-eq:lower` (`exists_le_lieRank_of_vert`) gives `K ≥ m + dim y = D`
  (`fullRankScalar_notShifted`).

With the case of the shifted powers `a (z - z₀)^n + c`, `c ≠ 0`
(`AnalyticStatement.polyShiftedPowerBiased_unified`) this gives the class statement for
polynomial activations with biases (`AnalyticStatement.polyBiased_unified`) and Theorem `an-main`
with biases (`AnalyticStatement.withBiases_polyUnified`).
-/
import ConservationLaws.Poly.BiasMain
import ConservationLaws.Poly.Witness
import ConservationLaws.Poly.Base
import ConservationLaws.ScalarReduction

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set Filter AnalyticStatement
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section claim

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X]) (hwb : wb)

include hd0 hh hwb in
/-- **Claim `app-bias-eq:claim`** for `σ` not of the form `a (z - z₀)^n + c` (proof of Theorem
`app-bias-thm`), with biases. If the tail `G = (d_1, …, d_h, 1)` has full rank at some
parameter, then the constant fields `∂_{b_i}` and the fields `∇_θ G(A; θ)` have values in `E_F`
on an open set of Krylov points (Lemma `app-bias-lem:E`), and they generate everything at some
point of it. -/
theorem exists_claim_notShifted (hdl : d (Fin.last (h + 1)) = 1) (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀))
    (htail : ∃ ϑ : (layered (dt d) wb).Param,
      ((layered (dt d) wb).family (σP P) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) wb).Param) :
    ∃ U : Set (Yt d wb), IsOpen U ∧
      (∀ y ∈ U, Kry hd hd0 hh P y ∧ ∀ j, Tf P j y ∈ EF hd hd0 hh P y) ∧
        ∃ y ∈ U, finrank ℝ (Yt d wb) ≤ lieDim (Tf P) y := by
  have hσa := analyticOnNhd_poly P
  have hg := contDiff_gN (wb := wb) hd hd0 hh P
  -- Lemma `app-bias-lem:krylov` and the nondegeneracy hold on a nonempty open set
  set U := {y : Yt d wb | Kry hd hd0 hh P y ∧ Gne hd P y.2} with hUdef
  have hU : IsOpen U := (isOpen_krylov hg).inter (isOpen_Gne hd P)
  obtain ⟨y₁, hy₁⟩ := PolyWitness.exists_witness hd hd0 hh P hwb hn2
  -- `K_G = D_G` on a dense open set of tail parameters
  obtain ⟨ϑ₁, hϑ₁⟩ := htail
  obtain ⟨G0, hG0a, hG0, hG0le⟩ := (layered (dt d) wb).exists_analytic_le_lieRank hσa ϑ₁
  have hG2a : AnalyticOnNhd ℝ (fun y : Yt d wb => G0 y.2) univ := fun y _ =>
    (hG0a y.2 (mem_univ _)).comp analyticAt_snd
  have hdense := dense_setOf_ne_zero_of_analytic hG2a (θ₀ := ((0 : FB d wb → ℝ), ϑ₁)) hG0
  obtain ⟨y₂, hy₂U, hy₂G⟩ := hdense.inter_open_nonempty U hU ⟨y₁, hy₁⟩
  refine ⟨U, hU, fun y hy => ⟨hy.1, fun j => ?_⟩, y₂, hy₂U, ?_⟩
  · -- Lemma `app-bias-lem:E`, first claim
    exact mem_vertSp_Tf hd hd0 hh P hdl hn2 (fun z₀ _ => hnot z₀) y
      (frm_of_kry hd hd0 hh P y hy.1) hy.2 j
  · -- the rank `m + K_G = m + D_G`
    have hfull : ((layered (dt d) wb).family (σP P) ∅).lieRank y₂.2
        = finrank ℝ (layered (dt d) wb).Param :=
      le_antisymm (Submodule.finrank_le _) (hϑ₁ ▸ hG0le y₂.2 hy₂G)
    rw [lieDim_Tf P y₂ hfull]

end claim

/-- **Theorem `app-bias-thm`, the case where `σ` is not of the form `a (z - z₀)^n + c`**, by the
route of Section `app-bias-sec`: Lemma `app-bias-lem:E` (first claim), the claim
`app-bias-eq:claim` from `K_G = D_G` for the tail (induction on the depth), and
`app-bias-eq:lower`. The statement is that of `PolyMain.fullRankScalar_biased`. -/
theorem fullRankScalar_notShifted (P : ℝ[X]) (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀)) :
    FullRankScalar True (fun z => P.eval z) := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
  intro d hH hd hd0 hdl
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
  have hh : 0 < h := by omega
  -- `K_G = D_G` for the tail `G`
  have htail : ∃ ϑ : (layered (dt d) True).Param,
      ((layered (dt d) True).family (σP P) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) True).Param := by
    by_cases h1 : h = 1
    · subst h1
      exact ⟨0, PolyBase.lieRank_one_layer (dt_pos hd) _ (Polynomial.differentiable P) 0⟩
    · obtain ⟨θ', hθ'⟩ := ih h (by omega) (layered.sc (dt d)) (by omega)
        (layered.sc_pos (dt_pos hd)) (layered.sc_zero _) (layered.sc_last _)
      exact layered.exists_fullRank_of_scalar (dt d) (dt_pos hd) hh True (analyticOnNhd_poly P)
        θ' hθ'
  -- the claim `app-bias-eq:claim`
  obtain ⟨U, hU, hgood, y, hyU, hy⟩ :=
    exists_claim_notShifted hd hd0 hh P trivial hdl hn2 hnot htail
  -- `app-bias-eq:lower`: `K ≥ m + dim y = D`
  obtain ⟨θ, hθ⟩ := exists_le_lieRank_of_vert hd hd0 hh P hdl (contDiff_Tf P) hU
    (fun y hy => ⟨frm_of_kry hd hd0 hh P y (hgood y hy).1, (hgood y hy).2⟩) ⟨y, hyU, hy⟩
  refine ⟨θ, le_antisymm (Submodule.finrank_le _) ?_⟩
  have e1 := finrank_param_eq (wb := True) hd hd0
  have eσ : (fun z : ℝ => P.eval z) = σP P := rfl
  rw [eσ]
  omega

end PolyBias

namespace AnalyticStatement

open PolyNet Polynomial Set

/-- **Polynomial activations with biases** (Theorem `app-bias-thm`, the statement `polyBiased`),
by the route of Section `app-bias-sec`: the shifted powers `a (z - z₀)^n + c`, `c ≠ 0`, by
`polyShiftedPowerBiased_unified`, all other polynomials of degree `≥ 2` by
`PolyBias.fullRankScalar_notShifted`. Affine activations and `a (z - z₀)^n` have property (H). -/
theorem polyBiased_unified : polyBiased := by
  rintro σ ⟨P, rfl⟩ hc hH
  have hσa : AnalyticOnNhd ℝ (fun z => P.eval z) univ := PolyNet.analyticOnNhd_poly P
  have h0 : (fun z : ℝ => P.eval z) ≠ 0 := fun e => hc ⟨0, e⟩
  have hHc : ∀ (c z₀ : ℝ) (n : ℕ), c ≠ 0 → n ≠ 0 →
      (fun z => P.eval z) ≠ fun z => c * (z - z₀) ^ n := fun c z₀ n hc0 hn e =>
    hH ((analytic_propertyH_iff hσa h0).mpr (Or.inl ⟨c, z₀, n, hc0, hn, e⟩))
  by_cases hn : 2 ≤ P.natDegree
  · have hP0 : P ≠ 0 := fun e => by simp [e] at hn
    have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    by_cases hs : ∃ z₀, P = C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀)
    · obtain ⟨z₀, hz⟩ := hs
      have hfun : (fun z => P.eval z)
          = fun z => P.leadingCoeff * (z - z₀) ^ P.natDegree + P.eval z₀ := by
        funext z
        conv_lhs => rw [hz]
        simp
      by_cases hc0 : P.eval z₀ = 0
      · exfalso
        refine hHc P.leadingCoeff z₀ P.natDegree hlc (by omega) ?_
        rw [hfun, hc0]
        simp
      · rw [hfun]
        exact polyShiftedPowerBiased_unified _ _ _ _ hlc hc0 hn
    · simp only [not_exists] at hs
      exact PolyBias.fullRankScalar_notShifted P hn hs
  · exfalso
    have h1 : P.natDegree ≤ 1 := by omega
    have hP := eq_X_add_C_of_natDegree_le_one h1
    by_cases ha : P.coeff 1 = 0
    · refine hc ⟨P.coeff 0, funext fun z => ?_⟩
      rw [hP, ha]; simp
    · refine hHc (P.coeff 1) (-(P.coeff 0 / P.coeff 1)) 1 ha one_ne_zero (funext fun z => ?_)
      conv_lhs => rw [hP]
      simp only [eval_add, eval_mul, eval_C, eval_X, pow_one]
      field_simp
      ring

/-- **Theorem `an-main` with biases**, with the polynomial case by the route of Section
`app-bias-sec` (`polyBiased_unified`). -/
theorem withBiases_polyUnified : withBiases :=
  withBiases_of_polyBiased polyBiased_unified

end AnalyticStatement

end ConservationLaws
