/-
Step N4 of the blueprint `polynomial`, assembly: genericity of the slow point, Lemma TS and
the rescaling `w = ε v`, `x = t / ε`, which identifies the network fields at the scalar inputs
with `ε^{-2}` times the two-scale fields `Z^{ε²}` (`related`).
-/
import ConservationLaws.Poly.Step

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyStep

open PolySplit PolyFrame PolyLine PolyNet PolyRead Graph Graph.Bi Finset Module Polynomial Set
  Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

section main

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- The rescaled coordinates `θ ↦ (ε⁻¹ w, (b, ϑ))`. -/
noncomputable def ρε (ε : ℝ) : (layered d wb).Param →L[ℝ] Vt d × Yt d wb :=
  (ε⁻¹ • wtL hd0).prod ((btYL (d := d)).prod tPL)

theorem ρε_apply (ε : ℝ) (θ : (layered d wb).Param) :
    ρε hd0 ε θ = (ε⁻¹ • wt hd0 θ, (btY θ, tP θ)) := rfl

/-- **The rescaling** (blueprint, Step N4): in the coordinates `(ε⁻¹ w, y)` the network field at
the scalar input `x` is `ε^{-2} Z^{ε²}_{ε x}`. -/
theorem related (hdl : d (Fin.last (h + 1)) = 1) {ε : ℝ} (hε : ε ≠ 0)
    (k : ((layered d wb).Input → ℝ) × (layered d wb).Output) (θ : (layered d wb).Param) :
    ρε hd0 ε (((layered d wb).family (σP P) ∅).gens k θ)
      = (ε⁻¹ ^ 2) • TwoScale.zField (Pf (gN hd hd0 hh (σP P))) (Qf (qN hd hd0 hh (σP P))) (ε ^ 2)
        (ε * k.1 (inpI hd hd0)) (ρε hd0 ε θ + 0) := by
  obtain ⟨x, o⟩ := k
  have key : ((layered d wb).family (σP P) ∅).gens (x, o) θ
      = F hd hh (σP P) θ (x (inpI hd hd0)) := by
    show ((layered d wb).family (σP P) ∅).field θ x o = _
    rw [outF_eq hd hh hdl o]
    conv_lhs => rw [x_eq hd hd0 x]
    rfl
  rw [key, add_zero]
  have hc := coords_field hd hd0 hh (Polynomial.differentiable P) θ (x (inpI hd hd0))
  rw [ρ0_apply] at hc
  rw [ρε_apply, ρε_apply]
  have e1 : (ε * x (inpI hd hd0)) • ε⁻¹ • wt hd0 θ = x (inpI hd hd0) • wt hd0 θ := by
    rw [smul_smul]; congr 1; field_simp
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst hc
    simp only at this
    simp only [TwoScale.zField, Pf, Prod.smul_fst, e1]
    rw [this, smul_smul, smul_smul]
    congr 1
    field_simp
  · have := congrArg Prod.snd hc
    simp only at this
    simp only [TwoScale.zField, Qf, Prod.smul_snd, e1]
    rw [this, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hε), one_smul]

/-- **Step N4: one layer is peeled**, with an abstract open set of good slow points (blueprint
blueprint `polynomial`; paper: Section `an-fast`, the polynomial case of Proposition
`prop:fast`). Let `σ = P` be a real polynomial of degree `n ≥ 2` which is not a shifted power
`a (z - z₀)^n + c` with a center `z₀` allowed by the biases. Consider the network
`(1, d_1, …, d_{h+1})`, `d_{h+1} = 1`, `h ≥ 1`. If its tail `(d_1, …, d_{h+1})` has full rank at
some parameter and a nonempty open set of slow points `y = (b, ϑ)` has a constant frame and the
nondegeneracy conditions of Lemma R, then the network has full rank at some parameter. -/
theorem exists_fullRank_step_of_open (hdl : d (Fin.last (h + 1)) = 1) (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, (wb ∨ z₀ = 0) → P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀))
    (hwit : ∃ U : Set (Yt d wb), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, Frm hd hd0 hh P y ∧ Gne hd P y.2)
    (htail : ∃ ϑ : (layered (dt d) wb).Param,
      ((layered (dt d) wb).family (σP P) ∅).lieRank ϑ = finrank ℝ (layered (dt d) wb).Param) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (σP P) ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  have hg : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) := hga.contDiff
  have hq : ContDiff ℝ ∞ (qN (wb := wb) hd hd0 hh (σP P)) := hqa.contDiff
  have hσa := analyticOnNhd_poly P
  -- the tail has full rank on a dense open set
  obtain ⟨ϑ₁, hϑ₁⟩ := htail
  obtain ⟨G0, hG0a, hG0, hG0le⟩ := (layered (dt d) wb).exists_analytic_le_lieRank hσa ϑ₁
  have hG2a : AnalyticOnNhd ℝ (fun y : Yt d wb => G0 y.2) univ := fun y _ =>
    (hG0a y.2 (mem_univ _)).comp analyticAt_snd
  have hdense := dense_setOf_ne_zero_of_analytic hG2a (θ₀ := ((0 : FB d wb → ℝ), ϑ₁)) hG0
  -- the open set of good slow points
  obtain ⟨U, hU, hUne, hUgood⟩ := hwit
  set S := U ∩ {y : Yt d wb | G0 y.2 ≠ 0} with hSdef
  have hS : IsOpen S := hU.inter (isOpen_ne_fun (hG2a.contDiff (n := 0)).continuous continuous_const)
  obtain ⟨y₂, hy₂⟩ := hdense.inter_open_nonempty U hU hUne
  have hfull : ∀ y ∈ S, ((layered (dt d) wb).family (σP P) ∅).lieRank y.2
      = finrank ℝ (layered (dt d) wb).Param := fun y hy =>
    le_antisymm (Submodule.finrank_le _) (hϑ₁ ▸ hG0le y.2 hy.2)
  -- a slow point where the dimension of the frozen Lie algebra is maximal
  set fdim : Yt d wb → ℕ := fun y => lieDim (TwoScale.auxField (Pf (gN (wb := wb) hd hd0 hh (σP P)))
    (Qf (qN (wb := wb) hd hd0 hh (σP P))) y) (0, 0) with hfdim
  have hfD : ∀ y, fdim y ≤ finrank ℝ (Vt d × Yt d wb) := fun y => Submodule.finrank_le _
  obtain ⟨y₀, hy₀S, hy₀⟩ := Nat.findGreatest_spec (P := fun k => ∃ y ∈ S, fdim y = k)
    (hfD y₂) ⟨y₂, hy₂, rfl⟩
  have hmax : ∀ y ∈ S, fdim y ≤ fdim y₀ := fun y hy => by
    rw [hy₀]; exact Nat.le_findGreatest (hfD y) ⟨y, hy, rfl⟩
  -- lower semicontinuity and the dimension of the vertical space
  have hW : ∀ k, ContDiff ℝ ∞ fun p : Yt d wb × (Vt d × Yt d wb) =>
      TwoScale.auxField (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P)))
        p.1 k p.2 := by
    intro k
    have hl : ContDiff ℝ ∞ fun p : Yt d wb × (Vt d × Yt d wb) => (k • p.2.1, p.1) :=
      ((contDiff_fst.comp contDiff_snd).const_smul k).prodMk contDiff_fst
    exact ((hg.comp hl).const_smul k).prodMk (hq.comp hl)
  have hlsc := eventually_lieDim_le hW y₀ (0, 0)
  have hfast : ∀ y ∈ U, ∀ a, ∃ η, (a, η) ∈ lieEval (TwoScale.auxField
      (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P))) y) (0, 0) :=
    fun y hy a => fast_of_Frm hd hd0 hh P y (hUgood y hy).1 a
  have hdimf : ∀ y ∈ U, fdim y = finrank ℝ (Vt d) + finrank ℝ (TwoScale.vertSp
      (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y) :=
    fun y hy => finrank_eq_add_of_fst_surj _ (hfast y hy)
  have hdim : ∀ᶠ y in 𝓝 y₀, finrank ℝ (TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y) = finrank ℝ (TwoScale.vertSp
      (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y₀) := by
    filter_upwards [hlsc, hS.mem_nhds hy₀S] with y h1 h2
    have h3 := hmax y h2
    have e1 := hdimf y h2.1
    have e2 := hdimf y₀ hy₀S.1
    simp only [hfdim] at h1 h3 e1 e2
    omega
  have hTE : ∀ᶠ y in 𝓝 y₀, ∀ j, Tf P j y ∈ TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y := by
    filter_upwards [hS.mem_nhds hy₀S] with y hy
    exact fun j => mem_vertSp_Tf hd hd0 hh P hdl hn2 hnot y (hUgood y hy.1).1 (hUgood y hy.1).2 j
  have hPc : ∀ t, ContDiff ℝ ∞ (Pf (gN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Pf hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qf (qN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Qf hq
  -- Lemma TS
  have hTS := TwoScale.eventually_le_lieDim_zField hPc hQc (hfast y₀ hy₀S.1) hdim
    (contDiff_Tf P) hTE
  rw [lieDim_Tf P y₀ (hfull y₀ hy₀S)] at hTS
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hev' := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
    ((hsq.eventually hTS).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε0, hε⟩ := hev'.exists
  have hε0' : ε ≠ 0 := hε0
  have hT := hε (pow_ne_zero 2 hε0')
  -- the rescaling
  set θ := Φ hd0 (0 : Vt d) y₀ with hθ
  have hB : ∀ k, ContDiff ℝ ∞ (((layered d wb).family (σP P) ∅).gens k) := fun k =>
    (layered d wb).contDiff_field hσa k.1 k.2
  set Z := fun k : ((layered d wb).Input → ℝ) × (layered d wb).Output =>
    TwoScale.zField (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P)))
      (ε ^ 2) (ε * k.1 (inpI hd hd0)) with hZ
  have hB' : ∀ k, ContDiff ℝ ∞ (fun p => (ε⁻¹ ^ 2) • Z k p) := fun k =>
    (TwoScale.contDiff_zField hPc hQc _ _).const_smul _
  have hrel := lieDim_le_of_related (ρε hd0 ε) 0 hB hB'
    (fun k p => related hd hd0 hh P hdl hε0' k p) θ
  have hρθ : ρε hd0 ε θ + 0 = (0, y₀) := by
    rw [add_zero, ρε_apply, hθ, wt_Φ, btY_Φ, tP_Φ hd hd0, smul_zero]
  rw [hρθ, ← Family.lieRank_eq] at hrel
  have hZB : lieDim (TwoScale.zField (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) (ε ^ 2)) (0, y₀)
      ≤ lieDim (fun k p => (ε⁻¹ ^ 2) • Z k p) (0, y₀) := by
    unfold lieDim
    apply Submodule.finrank_mono
    have hc := lieEval_const_smul (B := Z) (pow_ne_zero 2 (inv_ne_zero hε0')) ((0 : Vt d), y₀)
    have e : (fun k => (ε⁻¹ ^ 2) • Z k) = fun k p => (ε⁻¹ ^ 2) • Z k p := rfl
    rw [e] at hc
    rw [hc]
    refine lieEval_mono (fun t => ?_) _
    have e2 : TwoScale.zField (Pf (gN (wb := wb) hd hd0 hh (σP P)))
        (Qf (qN (wb := wb) hd hd0 hh (σP P))) (ε ^ 2) t = Z (xs (t / ε), outF hd hh) := by
      simp only [hZ, xs]
      rw [mul_div_cancel₀ _ hε0']
    rw [e2]
    exact LieSpan.gen _
  -- the dimension count
  have hinj := LinearMap.finrank_le_finrank_of_injective
    (f := ((ρ0 (wb := wb) hd0 : (layered d wb).Param →L[ℝ] Vt d × Yt d wb) :
      (layered d wb).Param →ₗ[ℝ] Vt d × Yt d wb)) (ρ0_injective hd0 hd)
  rw [Module.finrank_prod] at hinj
  have eV : finrank ℝ (Vt d) = finrank ℝ (Fin (dt d 0) → ℝ) := rfl
  refine ⟨θ, le_antisymm (Submodule.finrank_le _) ?_⟩
  omega

/-- **Step N4: one layer is peeled** (blueprint `polynomial`; paper: Section
`an-fast`, the polynomial case of Proposition `prop:fast`). Let `σ = P` be a real polynomial of
degree `n ≥ 2` which is not a shifted power `a (z - z₀)^n + c` with a center `z₀` allowed by the
biases. Consider the network `(1, d_1, …, d_{h+1})`, `d_{h+1} = 1`, `h ≥ 1`. If its tail
`(d_1, …, d_{h+1})` has full rank at some parameter and some slow point `y = (b, ϑ)` satisfies
the Krylov condition and the nondegeneracy conditions of Lemma R, then the network has full rank
at some parameter. -/
theorem exists_fullRank_step (hdl : d (Fin.last (h + 1)) = 1) (hn2 : 2 ≤ P.natDegree)
    (hnot : ∀ z₀, (wb ∨ z₀ = 0) → P ≠ C P.leadingCoeff * (X - C z₀) ^ P.natDegree + C (P.eval z₀))
    (hwit : ∃ y : Yt d wb, Kry hd hd0 hh P y ∧ Gne hd P y.2)
    (htail : ∃ ϑ : (layered (dt d) wb).Param,
      ((layered (dt d) wb).family (σP P) ∅).lieRank ϑ = finrank ℝ (layered (dt d) wb).Param) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (σP P) ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  have hg : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) :=
    (analyticOnNhd_gN (wb := wb) hd hd0 hh P).contDiff
  refine exists_fullRank_step_of_open hd hd0 hh P hdl hn2 hnot
    ⟨{y | Kry hd hd0 hh P y ∧ Gne hd P y.2}, (isOpen_krylov hg).inter (isOpen_Gne hd P), hwit,
      fun y hy => ⟨frm_of_kry hd hd0 hh P y hy.1, hy.2⟩⟩ htail

end main

end PolyStep

end ConservationLaws
