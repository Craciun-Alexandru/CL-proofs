/-
**Lemma TL (translation lifts and closed forms)** (blueprint `polynomial-deep` §1.4;
blueprint `polynomial-heavy` §2.1 and §11.2; paper
`sections/appendix/c2-analytic.tex`, "Rank conventions" and Section `an-onepower`).

Let `X_k` be smooth fields on `E` of full rank on an open set `O`, and `φ_k : E → F` smooth. If the
translation lift `X̃_k(b, τ) = (X_k(b), φ_k(b))` has rank `< dim E + dim F` at the points `(b, 0)`,
`b ∈ O`, then there are a nonempty open `O' ⊆ O`, a linear form `l ≠ 0` on `F` and a smooth
function `Φ` on `O'` with `dΦ(Z) = l(c)` on `O'` for every element `(Z, c)` of `Lie{X̃}`, in
particular `dΦ(X_k) = l(φ_k)` (`exists_closed_of_lift_deficient`, `exists_primitive_gen`).

Proof: at a point `b₁` where `dim S(b)` (`S(b) = ev_{(b,0)} Lie{X̃}`) is maximal on `O`, the
vertical space `𝒱(b)` has constant dimension `ρ < dim F` near `b₁` (`finrank_liftEval`, lower
semicontinuity); the Cramer sections of a frame span `𝒱` and their derivatives are vertical
(`TLBasic`), so `𝒱` is constant near `b₁` (`ConstSub`, Gronwall). For `l ≠ 0` vanishing on `𝒱`,
the 1-form `ψ(b)(u) = Δ⁻¹ Σ_i l(c_i) (adj M · u)_i` satisfies `ψ(Z) = l(c)` on `Lie{X̃}`
(`psi_eq`), is closed (`fderiv_psi_symm`: `dψ(Z_i, Z_j) = l(c_{[Y_i,Y_j]}) − ψ([Z_i, Z_j]) = 0`),
and has a primitive on a ball (Mathlib's Poincaré lemma,
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`).
-/
import ConservationLaws.Lift.TLBasic
import ConservationLaws.Lift.ConstSub
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace LiftTL

open Set Module VectorField Filter Metric
open scoped Topology ContDiff Matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Type*} {X : I → E → E} {φ : I → E → F}

section psi

variable [FiniteDimensional ℝ E] {N : ℕ} (b0 : Basis (Fin N) ℝ E)
  (Yf : Fin N → E × F → E × F) (l : F →L[ℝ] ℝ)

/-- The 1-form `ψ(b)(u) = Δ(b)⁻¹ Σ_i l(c_i(b)) (adj M(b) · u)_i`. -/
noncomputable def psi (b : E) : E →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((Δf b0 Yf b)⁻¹ * l (cf Yf i b) * (Mf b0 Yf b).adjugate i j) •
    (b0.coord j).toContinuousLinearMap

theorem psi_apply (b u : E) : psi b0 Yf l b u
    = (Δf b0 Yf b)⁻¹ * ∑ i, l (cf Yf i b) * ((Mf b0 Yf b).adjugate *ᵥ ⇑(b0.repr u)) i := by
  simp [psi, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {Yf}

theorem contDiffOn_psi (hYf : ∀ i, ContDiff ℝ ∞ (Yf i)) :
    ContDiffOn ℝ ∞ (psi b0 Yf l) {b | Δf b0 Yf b ≠ 0} := by
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have hc : ContDiffOn ℝ ∞ (fun b => (Δf b0 Yf b)⁻¹ * l (cf Yf i b) * (Mf b0 Yf b).adjugate i j)
      {b | Δf b0 Yf b ≠ 0} :=
    ((((contDiff_Δf b0 hYf).contDiffOn.inv fun b hb => hb).mul
      (l.contDiff.comp (contDiff_cf hYf i)).contDiffOn).mul
      (TwoScale.contDiff_adjugate (contDiff_Mf b0 hYf) i j).contDiffOn)
  exact hc.smul (contDiffOn_const (c := (b0.coord j).toContinuousLinearMap))

variable (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) [Nonempty I]
  (hYf : ∀ i, LieSpan (transLift X φ) (Yf i))
include hX hφ hYf

/-- **`ψ(Z) = l(c)` on `Lie{X̃}`** where `Δ ≠ 0` and `l` vanishes on `𝒱`. -/
theorem psi_eq {Y : E × F → E × F} (hY : LieSpan (transLift X φ) Y) {b : E}
    (hΔ : Δf b0 Yf b ≠ 0) (hl : ∀ η ∈ vertL X φ b, l η = 0) :
    psi b0 Yf l b (Y (b, 0)).1 = l (Y (b, 0)).2 := by
  have h := hl _ (sec_mem b0 hX hφ hYf hY b)
  simp only [sec, map_sub, map_smul, map_sum, smul_eq_mul] at h
  rw [psi_apply]
  have e : ∑ i, l (cf Yf i b) * ((Mf b0 Yf b).adjugate *ᵥ ⇑(b0.repr (Y (b, 0)).1)) i
      = Δf b0 Yf b * l (Y (b, 0)).2 := by
    simp only [coef] at h
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
    linarith
  rw [e]
  field_simp

/-- **`ψ` is closed** on an open set where `Δ ≠ 0` and `l` vanishes on `𝒱`. -/
theorem fderiv_psi_symm {B : Set E} (hB : IsOpen B) (hBΔ : ∀ b ∈ B, Δf b0 Yf b ≠ 0)
    (hBl : ∀ b ∈ B, ∀ η ∈ vertL X φ b, l η = 0) {b : E} (hb : b ∈ B) (u v : E) :
    fderiv ℝ (psi b0 Yf l) b u v = fderiv ℝ (psi b0 Yf l) b v u := by
  classical
  have hYs := fun i => (hYf i).lift_props hX hφ
  have hfr : ∀ i, ContDiff ℝ ∞ (Yf i) := fun i => (hYs i).1
  have hψd : DifferentiableAt ℝ (psi b0 Yf l) b :=
    ((contDiffOn_psi b0 l hfr).contDiffAt
      ((isOpen_ne_fun (contDiff_Δf b0 hfr).continuous continuous_const).mem_nhds
        (hBΔ b hb))).differentiableAt (by simp)
  have hZd : ∀ i, DifferentiableAt ℝ (Zf Yf i) b := fun i =>
    (contDiff_Zf hfr i).differentiable_top b
  have hcd : ∀ i, DifferentiableAt ℝ (cf Yf i) b := fun i =>
    (contDiff_cf hfr i).differentiable_top b
  -- differentiate `ψ(Z_i) = l(c_i)` on `B`
  have hD : ∀ i w, psi b0 Yf l b (fderiv ℝ (Zf Yf i) b w) + fderiv ℝ (psi b0 Yf l) b w (Zf Yf i b)
      = l (fderiv ℝ (cf Yf i) b w) := by
    intro i w
    have hev : (fun y => psi b0 Yf l y (Zf Yf i y)) =ᶠ[𝓝 b] fun y => l (cf Yf i y) := by
      filter_upwards [hB.mem_nhds hb] with y hy
      exact psi_eq b0 l hX hφ hYf (hYf i) (hBΔ y hy) (hBl y hy)
    have h1 := hev.fderiv_eq (𝕜 := ℝ)
    have hl' : HasFDerivAt (fun y => l (cf Yf i y)) (l.comp (fderiv ℝ (cf Yf i) b)) b :=
      l.hasFDerivAt.comp b (hcd i).hasFDerivAt
    rw [fderiv_clm_apply hψd (hZd i), hl'.fderiv] at h1
    have h2 := DFunLike.congr_fun h1 w
    simpa using h2
  -- the bracket of two frame elements
  have hbr : ∀ i j, psi b0 Yf l b (fderiv ℝ (Zf Yf j) b (Zf Yf i b) - fderiv ℝ (Zf Yf i) b (Zf Yf j b))
      = l (fderiv ℝ (cf Yf j) b (Zf Yf i b) - fderiv ℝ (cf Yf i) b (Zf Yf j b)) := by
    intro i j
    have h := psi_eq b0 l hX hφ hYf ((hYf i).bracket (hYf j)) (hBΔ b hb) (hBl b hb)
    rw [lieBracket_fstOnly (hfr i).differentiable_top (hfr j).differentiable_top (hYs i).2.1
      (hYs j).2.1 0 (b, 0)] at h
    simp only [lieBracket_eq] at h
    exact h
  -- symmetry on the frame
  have hsym : ∀ i j, fderiv ℝ (psi b0 Yf l) b (Zf Yf i b) (Zf Yf j b)
      = fderiv ℝ (psi b0 Yf l) b (Zf Yf j b) (Zf Yf i b) := by
    intro i j
    have e1 := hD j (Zf Yf i b)
    have e2 := hD i (Zf Yf j b)
    have e3 := hbr i j
    simp only [map_sub] at e3
    linarith
  -- the frame is a basis at `b`
  have hbasis := (b0.is_basis_iff_det (v := fun i => Zf Yf i b)).mpr (by
    rw [Basis.det_apply]; exact isUnit_iff_ne_zero.mpr (hBΔ b hb))
  let vb : Basis (Fin N) ℝ E := Basis.mk hbasis.1 hbasis.2.ge
  have hvb : ∀ i, vb i = Zf Yf i b := fun i => Basis.mk_apply _ _ _
  set D := fderiv ℝ (psi b0 Yf l) b
  have h1 : ∀ i w, D (vb i) w = D w (vb i) := by
    intro i w
    have : ((D (vb i)) : E →ₗ[ℝ] ℝ) = ((D.flip (vb i)) : E →ₗ[ℝ] ℝ) :=
      vb.ext fun j => by simp [hvb, hsym i j]
    exact LinearMap.congr_fun this w
  have : ((D.flip v) : E →ₗ[ℝ] ℝ) = ((D v) : E →ₗ[ℝ] ℝ) := vb.ext fun i => by simp [h1 i v]
  exact LinearMap.congr_fun this u

end psi

section main

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty I]

/-- **Lemma TL (translation lifts and closed forms).** If `X` has full rank on the nonempty open
set `O` and the translation lift is rank-deficient at the points `(b, 0)`, `b ∈ O`, then on a
nonempty open `O' ⊆ O` there are `l ≠ 0` and a smooth `Φ` with `dΦ(Z) = l(c)` for every element
`(Z, c)` of `Lie{X̃}`. -/
theorem exists_closed_of_lift_deficient (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) {O : Set E} (hO : IsOpen O) (hOne : O.Nonempty)
    (hfull : ∀ b ∈ O, lieDim X b = finrank ℝ E)
    (hdef : ∀ b ∈ O, lieDim (transLift X φ) (b, 0) < finrank ℝ E + finrank ℝ F) :
    ∃ O' ⊆ O, O'.Nonempty ∧ IsOpen O' ∧ ∃ l : F →L[ℝ] ℝ, l ≠ 0 ∧ ∃ Φ : E → ℝ,
      ContDiffOn ℝ ∞ Φ O' ∧ ∀ Y, LieSpan (transLift X φ) Y → ∀ b ∈ O', ∀ τ : F,
        fderiv ℝ Φ b (Y (b, τ)).1 = l (Y (b, τ)).2 := by
  classical
  have htop : ∀ b ∈ O, lieEval X b = ⊤ := fun b hb => Submodule.eq_top_of_finrank_eq (hfull b hb)
  -- a point where `dim S(b)` is maximal on `O`
  set n : E → ℕ := fun b => finrank ℝ (liftEval X φ b) with hn
  have hbdd : BddAbove (n '' O) :=
    ⟨finrank ℝ (E × F), by rintro _ ⟨b, -, rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨b₁, hb₁O, hmax⟩ : ∃ b₁ ∈ O, ∀ b ∈ O, n b ≤ n b₁ := by
    obtain ⟨b₁, hb₁, heq⟩ := Nat.sSup_mem (hOne.image n) hbdd
    exact ⟨b₁, hb₁, fun b hb => heq ▸ le_csSup hbdd ⟨b, hb, rfl⟩⟩
  have hlsc : ∀ᶠ b in 𝓝 b₁, n b₁ ≤ n b := by
    have hW : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (E × F) => transLift X φ k q.2 :=
      fun k => (contDiff_transLift hX hφ k).comp contDiff_snd
    have h := eventually_lieDim_le' (W := fun (_ : ℝ) => transLift X φ) hW 0 (b₁, 0)
    have hc : Tendsto (fun b : E => ((0 : ℝ), (b, (0 : F)))) (𝓝 b₁) (𝓝 (0, (b₁, 0))) :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto b₁
    exact hc.eventually h
  have hnO : ∀ b ∈ O, n b = finrank ℝ E + finrank ℝ (vertL X φ b) := fun b hb =>
    finrank_liftEval hX hφ (htop b hb)
  have hρ : finrank ℝ (vertL X φ b₁) < finrank ℝ F := by
    have := hdef b₁ hb₁O
    have e := hnO b₁ hb₁O
    simp only [hn] at e
    unfold lieDim at this
    change finrank ℝ (liftEval X φ b₁) < _ at this
    omega
  -- a frame of lifted elements
  let u : {Z : E → E // LieSpan X Z} → E := fun Z => Z.1 b₁
  obtain ⟨Fi, hFli, hFspan⟩ := TwoScale.exists_fin_linearIndependent u
  have hspan_top : Submodule.span ℝ (range u) = ⊤ := by
    rw [← htop b₁ hb₁O]
    unfold lieEval
    congr 1
    ext v
    constructor
    · rintro ⟨Z, rfl⟩; exact ⟨Z.1, Z.2, rfl⟩
    · rintro ⟨Z, hZ, rfl⟩; exact ⟨⟨Z, hZ⟩, rfl⟩
  have hNeq : finrank ℝ E = finrank ℝ (Submodule.span ℝ (range u)) := by
    rw [hspan_top, finrank_top]
  let b0 := Module.finBasisOfFinrankEq ℝ E hNeq
  choose Yf hYf hYfe using fun i => exists_lift hX hφ (φ := φ) (Fi i).2
  have hfr : ∀ i, ContDiff ℝ ∞ (Yf i) := fun i => ((hYf i).lift_props hX hφ).1
  have hZ₁ : (fun i => Zf Yf i b₁) = u ∘ Fi := funext fun i => congr_fun (hYfe i) b₁
  have hΔ₁ : Δf b0 Yf b₁ ≠ 0 := by
    have h := (b0.is_basis_iff_det (v := fun i => Zf Yf i b₁)).mp
      ⟨by rw [hZ₁]; exact hFli, by rw [hZ₁, hFspan, hspan_top]⟩
    rw [Basis.det_apply] at h
    exact h.ne_zero
  have hΔev : ∀ᶠ b in 𝓝 b₁, Δf b0 Yf b ≠ 0 :=
    (contDiff_Δf b0 hfr).continuous.continuousAt.eventually_ne hΔ₁
  -- a frame of the vertical space at `b₁` made of Cramer sections
  let w : {Y : E × F → E × F // LieSpan (transLift X φ) Y} → F := fun Y => sec b0 Yf Y.1 b₁
  have hwspan : Submodule.span ℝ (range w) = vertL X φ b₁ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨Y, rfl⟩
      exact sec_mem b0 hX hφ hYf Y.2 b₁
    · intro η hη
      obtain ⟨Y, hY, hYv⟩ :=
        exists_lieSpan_of_mem (show ((0 : E), η) ∈ lieEval (transLift X φ) (b₁, 0) from hη)
      have e : sec b0 Yf Y b₁ = Δf b0 Yf b₁ • η := by simp [sec, coef, hYv]
      have hmem : sec b0 Yf Y b₁ ∈ Submodule.span ℝ (range w) :=
        Submodule.subset_span ⟨⟨Y, hY⟩, rfl⟩
      rw [e] at hmem
      have := Submodule.smul_mem _ (Δf b0 Yf b₁)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hΔ₁, one_smul] at this
  obtain ⟨Gi, hGli, hGspan⟩ := TwoScale.exists_fin_linearIndependent w
  -- the linear form `l`
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ vertL X φ b₁ := by
    by_contra hall
    push Not at hall
    have : vertL X φ b₁ = ⊤ := eq_top_iff.mpr fun x _ => hall x
    rw [this, finrank_top] at hρ
    exact lt_irrefl _ hρ
  obtain ⟨f, hf, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set l : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hl₁ : ∀ η ∈ vertL X φ b₁, l η = 0 := by
    intro η hη
    have : f η ∈ (vertL X φ b₁).map f := Submodule.mem_map_of_mem hη
    rw [hfmap] at this
    simpa [l] using this
  have hl0 : l ≠ 0 := fun h0 => hf (by simpa [l] using congrArg (fun T : F →L[ℝ] ℝ => T x) h0)
  -- constancy of the vertical space near `b₁`
  have hOev : ∀ᶠ b in 𝓝 b₁, b ∈ O := hO.mem_nhds hb₁O
  obtain ⟨U, hUsub, hUo, hb₁U⟩ := _root_.eventually_nhds_iff.mp (hlsc.and (hOev.and hΔev))
  have hev := eventually_forall_mem_eq_zero (Vs := vertL X φ)
    (s := fun k => sec b0 Yf (Gi k).1) hUo hb₁U
    (fun k => ((contDiff_sec b0 hfr ((Gi k).2.lift_props hX hφ).1).contDiffOn).of_le (by simp))
    (fun b _ k => sec_mem b0 hX hφ hYf (Gi k).2 b)
    (fun b hb => by
      obtain ⟨h1, h2, -⟩ := hUsub b hb
      have e1 := hnO b h2
      have e2 := hnO b₁ hb₁O
      have e3 := hmax b h2
      have e4 : finrank ℝ (Submodule.span ℝ (range (w ∘ Gi))) = finrank ℝ (vertL X φ b₁) := by
        rw [hGspan, hwspan]
      rw [finrank_span_eq_card hGli, Fintype.card_fin] at e4
      simp only [hn] at e1 e2 e3 h1
      omega)
    (fun b hb k v => by
      obtain ⟨-, -, h3⟩ := hUsub b hb
      have hbasis := (b0.is_basis_iff_det (v := fun i => Zf Yf i b)).mpr (by
        rw [Basis.det_apply]; exact isUnit_iff_ne_zero.mpr h3)
      have hv : v ∈ Submodule.span ℝ (range fun i => Zf Yf i b) := by
        rw [hbasis.2]; exact Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      obtain ⟨α, rfl⟩ := hv
      simp only [map_sum, map_smul]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (fderiv_sec_mem b0 hX hφ hYf (Gi k).2 b j))
    hGli l (fun k => hl₁ _ (by
      rw [← hwspan, ← hGspan]; exact Submodule.subset_span ⟨k, rfl⟩))
  -- a ball where `Δ ≠ 0` and `l` vanishes on `𝒱`
  have hUev : ∀ᶠ b in 𝓝 b₁, b ∈ U := hUo.mem_nhds hb₁U
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hUev.and hev)
  have hBO : ball b₁ δ ⊆ O := fun b hb => (hUsub b (hδ hb).1).2.1
  have hBΔ : ∀ b ∈ ball b₁ δ, Δf b0 Yf b ≠ 0 := fun b hb => (hUsub b (hδ hb).1).2.2
  have hBl : ∀ b ∈ ball b₁ δ, ∀ η ∈ vertL X φ b, l η = 0 := fun b hb => (hδ hb).2
  have hψB : ContDiffOn ℝ ∞ (psi b0 Yf l) (ball b₁ δ) :=
    (contDiffOn_psi b0 l hfr).mono fun b hb => hBΔ b hb
  obtain ⟨Φ, hΦ⟩ := (convex_ball b₁ δ).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (hψB.differentiableOn (by simp))
    (fun a ha x y => fderiv_psi_symm b0 l hX hφ hYf isOpen_ball hBΔ hBl ha x y)
  have hΦcd : ContDiffOn ℝ ∞ Φ (ball b₁ δ) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
      ⟨fun a ha => (hΦ a ha).differentiableAt.differentiableWithinAt,
        hψB.congr fun a ha => (hΦ a ha).fderiv⟩
  refine ⟨ball b₁ δ, hBO, ⟨b₁, mem_ball_self hδpos⟩, isOpen_ball, l, hl0, Φ, hΦcd,
    fun Y hY b hb τ => ?_⟩
  rw [((hY.lift_props hX hφ).2.1 (b, τ) 0), (hΦ b hb).fderiv]
  exact psi_eq b0 l hX hφ hYf hY (hBΔ b hb) (hBl b hb)

/-- Lemma TL for the generators: `dΦ(X_k) = l(φ_k)` on `O'`. -/
theorem exists_primitive_gen (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) {O : Set E} (hO : IsOpen O) (hOne : O.Nonempty)
    (hfull : ∀ b ∈ O, lieDim X b = finrank ℝ E)
    (hdef : ∀ b ∈ O, lieDim (transLift X φ) (b, 0) < finrank ℝ E + finrank ℝ F) :
    ∃ O' ⊆ O, O'.Nonempty ∧ IsOpen O' ∧ ∃ l : F →L[ℝ] ℝ, l ≠ 0 ∧ ∃ Φ : E → ℝ,
      ContDiffOn ℝ ∞ Φ O' ∧ ∀ k, ∀ b ∈ O', fderiv ℝ Φ b (X k b) = l (φ k b) := by
  obtain ⟨O', hO', hne, hOo, l, hl, Φ, hΦ, h⟩ :=
    exists_closed_of_lift_deficient hX hφ hO hOne hfull hdef
  exact ⟨O', hO', hne, hOo, l, hl, Φ, hΦ, fun k b hb => h _ (LieSpan.gen k) b hb 0⟩

end main

end LiftTL

end ConservationLaws
