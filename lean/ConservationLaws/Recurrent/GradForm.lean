/-
Step (iii) of the proof of Theorem `thm:recurrent` with a law, the gradient: near a generic
`θ₀`, `∇H(θ) = ∑_k g_k ζ_k(θ) + (0, M)`, where `g_k = gCoef(L(η), W)` and `M = mRec(L(η), W)`
are functions of `(L(η), W)` only (`gradient_eq_retract`).
-/
import ConservationLaws.Recurrent.Retract

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Set Module Filter Metric

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The coefficient `g_k(ℓ, W)` of `ζ_k` in the gradient of the law. -/
noncomputable def gCoef (p q r : ℝ) (η₀ : G.Param) (H : RParam G → ℝ) (ℓ : G.Hidden → ℝ)
    (W : WSpace G) (k : G.Hidden) : ℝ :=
  fderiv ℝ H (embEta (Fib p q r η₀ ℓ) + embW W)
    (embEta (fderiv ℝ (fun ℓ' => Fib p q r η₀ ℓ') ℓ (Pi.single k 1)))

/-- **The function `M(ℓ, W)` of step (iii)**: the gradient of the law minus `∑_k g_k ζ_k` has
the form `(0, M)`. -/
noncomputable def mRec (p q r : ℝ) (η₀ : G.Param) (H : RParam G → ℝ) (ℓ : G.Hidden → ℝ)
    (W : WSpace G) : WSpace G :=
  wpart (∇ H (embEta (Fib p q r η₀ ℓ) + embW W))
    - ∑ k, gCoef p q r η₀ H ℓ W k • zetaW p r k (embW W)

theorem sum_single (c : G.Hidden → ℝ) : ∑ k, c k • (Pi.single k (1 : ℝ) : G.Hidden → ℝ) = c := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

section core

variable (hG : OutOfHidden G) (hG' : HiddenOfInput G) {σ : ℝ → ℝ}
  (hσ : AnalyticOnNhd ℝ σ univ) {p q r : ℝ} (hH : PropertyH σ p q r)
  (hbias : ∀ v : G.Hidden, G.biased v.1 ∨ q = 0) {B : Set G.Param} (hB : IsOpen B)
  (hrank : ∀ η ∈ B, (G.family σ ∅).lieRank η + Fintype.card G.Hidden = finrank ℝ G.Param)
  {η₀ : G.Param} (hη₀ : η₀ ∈ B) (hV₀ : ∀ k : G.Hidden, outSq k η₀ ≠ 0) {W₀ : WSpace G}
  {Ω : Set (RParam G)} (hΩ : IsOpen Ω) (hθ₀ : embEta η₀ + embW W₀ ∈ Ω) {H : RParam G → ℝ}
  (hH1 : ContDiffOn ℝ 1 H Ω)
  (horth : ∀ θ ∈ Ω, ∀ xs o, ⟪∇ H θ, (family G σ).field θ (0, xs) o⟫ = 0)

include hG hG' hσ hH hbias hB hrank hη₀ hV₀ hΩ hθ₀ hH1 horth in
/-- **Step (iii)**: `∇H(θ) = ∑_k g_k(L(η), W) ζ_k(θ) + (0, M(L(η), W))` near `θ₀`. -/
theorem gradient_eq_retract :
    ∀ᶠ θ in 𝓝 (embEta η₀ + embW W₀), (η₀, lawVec p q r (eta θ)) ∈ PSet (G := G) p q r ∧
      ∇ H θ = ∑ k, gCoef p q r η₀ H (lawVec p q r (eta θ)) (wpart θ) k • zeta p q r k θ
        + embW (mRec p q r η₀ H (lawVec p q r (eta θ)) (wpart θ)) := by
  obtain ⟨t, ht, htopen, hθ₀t⟩ := _root_.eventually_nhds_iff.mp
    (eq_retract hG hG' hσ hH hbias hB hrank hη₀ hV₀ hΩ hθ₀ hH1 horth)
  filter_upwards [htopen.mem_nhds hθ₀t] with θ hθt
  obtain ⟨hP, hΦΩ, -⟩ := ht θ hθt
  refine ⟨hP, ?_⟩
  set ℓ := lawVec (G := G) p q r (eta θ) with hℓ
  set W := wpart θ with hW
  set Φ : RParam G → RParam G :=
    fun y => embEta (Fib p q r η₀ (lawVec p q r (eta y))) + embW (wpart y) with hΦdef
  have hloc : H =ᶠ[𝓝 θ] fun y => H (Φ y) := by
    filter_upwards [htopen.mem_nhds hθt] with y hy
    exact (ht y hy).2.2
  set S' := fderiv ℝ (fun ℓ' => Fib p q r η₀ ℓ') ℓ with hS'def
  have hS : HasFDerivAt (fun ℓ' => Fib p q r η₀ ℓ') S' ℓ :=
    ((differentiableAt_Fib hP).comp ℓ
      ((differentiableAt_const η₀).prodMk differentiableAt_id)).hasFDerivAt
  set L' := ContinuousLinearMap.pi fun k : G.Hidden =>
    InnerProductSpace.toDual ℝ G.Param (Graph.zeta p q r k.1 (eta θ)) with hL'def
  have hL : HasFDerivAt (fun y => lawVec (G := G) p q r (eta y)) (L'.comp eta) θ :=
    (hasFDerivAt_lawVec p q r (eta θ)).comp θ eta.hasFDerivAt
  have hΦ : HasFDerivAt Φ ((embEta : G.Param →L[ℝ] RParam G).comp (S'.comp (L'.comp eta))
      + (embW : WSpace G →L[ℝ] RParam G).comp wpart) θ := by
    have h1 : HasFDerivAt (fun y => Fib p q r η₀ (lawVec p q r (eta y))) (S'.comp (L'.comp eta))
        θ := HasFDerivAt.comp (g := fun ℓ' => Fib p q r η₀ ℓ') θ hS hL
    have h2 := (embEta : G.Param →L[ℝ] RParam G).hasFDerivAt.comp θ h1
    have h3 := (embW : WSpace G →L[ℝ] RParam G).hasFDerivAt.comp θ
      (wpart : RParam G →L[ℝ] WSpace G).hasFDerivAt
    exact h2.add h3
  have hHd : HasFDerivAt H (fderiv ℝ H (Φ θ)) (Φ θ) :=
    ((hH1.differentiableOn one_ne_zero _ hΦΩ).differentiableAt (hΩ.mem_nhds hΦΩ)).hasFDerivAt
  have hfd : fderiv ℝ H θ = (fderiv ℝ H (Φ θ)).comp
      ((embEta : G.Param →L[ℝ] RParam G).comp (S'.comp (L'.comp eta))
        + (embW : WSpace G →L[ℝ] RParam G).comp wpart) := by
    rw [hloc.fderiv_eq]
    exact (hHd.comp θ hΦ).fderiv
  have hΦθ : Φ θ = embEta (Fib p q r η₀ ℓ) + embW W := rfl
  refine ext_inner_right ℝ fun v => ?_
  have hc : L' (eta v) = ∑ k, ⟪Graph.zeta p q r k.1 (eta θ), eta v⟫ • Pi.single k (1 : ℝ) := by
    rw [sum_single]; ext k; simp [hL'def]
  have hL : ⟪∇ H θ, v⟫ = ∑ k, ⟪Graph.zeta p q r k.1 (eta θ), eta v⟫ * gCoef p q r η₀ H ℓ W k
        + ⟪wpart (∇ H (Φ θ)), wpart v⟫ := by
    rw [real_inner_comm, inner_gradient_eq_fderiv, hfd]
    simp only [_root_.ContinuousLinearMap.comp_apply, _root_.add_apply,
      map_add, hc, map_sum, map_smul, smul_eq_mul]
    congr 1
    rw [← inner_gradient_eq_fderiv H (Φ θ) (embW (wpart v)), inner_embW, real_inner_comm]
  have hzW : ∀ k, zetaW p r k (embW W) = zetaW p r k θ := fun k =>
    zetaW_congr p r k (by simp [hW])
  rw [hL]
  simp only [inner_add_left, sum_inner, real_inner_smul_left, zeta, inner_embEta, inner_embW,
    mRec, inner_sub_left, hzW, mul_add, sum_add_distrib, ← hΦθ]
  ring_nf
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end core

end Recurrent

end ConservationLaws
