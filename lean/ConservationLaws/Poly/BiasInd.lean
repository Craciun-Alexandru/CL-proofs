/-
The induction of the proof of Theorem `app-bias-thm` (Appendix E, the case `c ≠ 0`), part 1:
from smooth fields `T_j` with values in the vertical space `E_{F'}` of a scalar network `F'` of
depth at least two which generate everything, the fields `app-bias-eq:s` of `F'` have full rank
at some point (Lemma `app-bias-lem:freeze` (c) for the augmented system).
-/
import ConservationLaws.Poly.BiasStep

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyBias

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Graph.Bi Finset Module
  Polynomial Set Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section step

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])
  (hdl : d (Fin.last (h + 1)) = 1)

include hd hd0 in
theorem Ψa_Φ_zero (κ ε : ℝ) (y : Yt d wb) :
    Ψa hd hd0 κ ε ((0 : ℝ), Φ hd0 (0 : Vt d) y) = (0, (y, 0)) := by
  have hw : wbiasE hd (Φ (wb := wb) hd0 (0 : Vt d) y) (Φ hd0 (0 : Vt d) y) = 0 := by
    unfold wbiasE
    rw [sum_vI hd hd0]
    simp [wt_Φ]
  simp only [Ψa, hw, wt_Φ, btY_Φ, tP_Φ hd hd0, smul_zero, mul_zero, add_zero]

include hdl in
/-- **The step of the induction** (Lemma `app-bias-lem:freeze` (c) for the fields
`app-bias-eq:s`). Let `T_j` be smooth fields on the slow coordinates `y'` of the scalar network
`F'` (depth at least two, with biases) with values in `E_{F'}` on an open set of Krylov points,
generating a Lie algebra of full dimension at some point of it. Then the fields `Sa` of `F'`
have full rank at some point. -/
theorem exists_lieEval_Sa_eq_top (hwb : wb) {c : ℝ} (hc : c ≠ 0) (hn : P.natDegree ≠ 0)
    {J : Type*} {Tf : J → Yt d wb → Yt d wb} (hT : ∀ j, ContDiff ℝ ∞ (Tf j))
    {U : Set (Yt d wb)} (hU : IsOpen U)
    (hgood : ∀ y ∈ U, Kry hd hd0 hh P y ∧ ∀ j, Tf j y ∈ EF hd hd0 hh P y)
    (hk : ∃ y ∈ U, finrank ℝ (Yt d wb) ≤ lieDim Tf y) :
    ∃ θ : (layered d wb).Param,
      lieEval (Sa (wb := wb) hd (Nat.succ_pos h) P c) (0, θ) = ⊤ := by
  have hg : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) := contDiff_gN hd hd0 hh P
  have hq : ContDiff ℝ ∞ (qN (wb := wb) hd hd0 hh (σP P)) := contDiff_qN hd hd0 hh P
  set g := gN (wb := wb) hd hd0 hh (σP P) with hgdef
  set q := qN (wb := wb) hd hd0 hh (σP P) with hqdef
  set κ : ℝ := -((P.natDegree : ℝ) * c) with hκdef
  have hκ : κ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) hc)
  obtain ⟨y₁, hy₁U, hy₁⟩ := hk
  set S := U ∩ {y | finrank ℝ (Yt d wb) ≤ lieDim Tf y} with hSdef
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hyk⟩
    filter_upwards [hU.mem_nhds hyU, eventually_lieDim_ge hT y] with p hp1 hp2
    exact ⟨hp1, le_trans hyk hp2⟩
  obtain ⟨y₀, hy₀S, hdim⟩ := exists_eventually_finrank_EF hd hd0 hh P hS ⟨y₁, hy₁U, hy₁⟩
    (fun y hy => frm_of_kry hd hd0 hh P y (hgood y hy.1).1)
  have hg0 : ∀ y ∈ U, g (0, y) ≠ 0 := fun y hy => gN_ne_zero_of_kry hd hd0 hh P y (hgood y hy).1
  have hfastA := fast_auxA κ hg hq y₀ 0
    (fast_of_Frm hd hd0 hh P y₀ (frm_of_kry hd hd0 hh P y₀ (hgood y₀ hy₀S.1).1))
  have hcf : Tendsto Prod.fst (𝓝 (y₀, (0 : ℝ))) (𝓝 y₀) := continuous_fst.tendsto _
  have hdimA : ∀ᶠ ya in 𝓝 (y₀, (0 : ℝ)), finrank ℝ (TwoScale.vertSp (Pa g) (Qa g q κ) 0 ya)
      = finrank ℝ (TwoScale.vertSp (Pa g) (Qa g q κ) 0 (y₀, 0)) := by
    filter_upwards [hcf.eventually hdim, hcf.eventually (hU.mem_nhds hy₀S.1)] with ya h1 h2
    obtain ⟨y, τ⟩ := ya
    rw [vertSp_auxA hg hq hκ y τ (hg0 y h2), vertSp_auxA hg hq hκ y₀ 0 (hg0 y₀ hy₀S.1),
      finrank_prod_top, finrank_prod_top]
    exact congrArg (· + 1) h1
  have hTEA : ∀ᶠ ya in 𝓝 (y₀, (0 : ℝ)), ∀ k, TfA Tf k ya ∈ TwoScale.vertSp (Pa g) (Qa g q κ) 0 ya := by
    filter_upwards [hcf.eventually (hU.mem_nhds hy₀S.1)] with ya h2
    obtain ⟨y, τ⟩ := ya
    intro k
    rw [vertSp_auxA hg hq hκ y τ (hg0 y h2)]
    cases k with
    | none => exact ⟨Submodule.zero_mem _, Submodule.mem_top⟩
    | some j => exact ⟨(hgood y h2).2 j, Submodule.mem_top⟩
  have hPc : ∀ t, ContDiff ℝ ∞ (Pa g t (Y := Yt d wb)) := contDiff_Pa hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qa g q κ t) := contDiff_Qa κ hg hq
  have hTS := TwoScale.eventually_le_lieDim_zField hPc hQc hfastA hdimA (contDiff_TfA hT) hTEA
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hev' := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
    ((hsq.eventually hTS).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε0, hε⟩ := hev'.exists
  have hε0' : ε ≠ 0 := hε0
  have hT2 := hε (pow_ne_zero 2 hε0')
  -- the rescaling
  set p : ℝ × (layered d wb).Param := ((0 : ℝ), Φ hd0 (0 : Vt d) y₀) with hp
  have hB' : ∀ x, ContDiff ℝ ∞ fun z => (ε⁻¹ ^ 2) • TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2)
      (ε * x) z := fun x => (TwoScale.contDiff_zField hPc hQc _ _).const_smul _
  have hrel := lieDim_le_of_fderiv_related (contDiff_Ψa hd hd0 κ ε) isOpen_univ
    (B := Sa (wb := wb) hd (Nat.succ_pos h) P c)
    (B' := fun x z => (ε⁻¹ ^ 2) • TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * x) z)
    (fun x => contDiff_Sa hd _ P c x) hB'
    (fun x p _ => fderiv_Ψa_Sa hd hd0 hh P hdl hwb hε0' c x p) (mem_univ p)
  rw [hp, Ψa_Φ_zero hd hd0] at hrel
  have hz : lieDim (TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2)) ((0 : Vt d), (y₀, (0 : ℝ)))
      ≤ lieDim (fun x z => (ε⁻¹ ^ 2) • TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * x) z)
          ((0 : Vt d), (y₀, (0 : ℝ))) := by
    unfold lieDim
    apply Submodule.finrank_mono
    have hc := lieEval_const_smul (B := fun x => TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * x))
      (pow_ne_zero 2 (inv_ne_zero hε0')) ((0 : Vt d), (y₀, (0 : ℝ)))
    have e : (fun x => (ε⁻¹ ^ 2) • TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * x))
        = fun x z => (ε⁻¹ ^ 2) • TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * x) z := rfl
    rw [e] at hc
    rw [hc]
    refine lieEval_mono (fun t => ?_) _
    have e2 : TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) t
        = TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * (t / ε)) := by
      rw [mul_div_cancel₀ _ hε0']
    rw [e2]
    exact LieSpan.gen (B := fun x => TwoScale.zField (Pa g) (Qa g q κ) (ε ^ 2) (ε * x)) _
  have hTA := lieDim_TfA hT y₀ 0
  have hfr := finrank_param_eq (wb := wb) hd hd0
  have hy₀k : finrank ℝ (Yt d wb) ≤ lieDim Tf y₀ := hy₀S.2
  refine ⟨Φ hd0 (0 : Vt d) y₀, Submodule.eq_top_of_finrank_eq (le_antisymm
    (Submodule.finrank_le _) ?_)⟩
  rw [Module.finrank_prod, Module.finrank_self, hfr]
  have : lieDim (Sa (wb := wb) hd (Nat.succ_pos h) P c) ((0 : ℝ), Φ hd0 (0 : Vt d) y₀)
      = finrank ℝ (lieEval (Sa (wb := wb) hd (Nat.succ_pos h) P c)
          ((0 : ℝ), Φ hd0 (0 : Vt d) y₀)) := rfl
  have hchain := le_trans hz hrel
  have eV : finrank ℝ (Vt d) = finrank ℝ (Fin (dt d 0) → ℝ) := rfl
  clear hz hrel
  omega

end step

end PolyBias

end ConservationLaws
