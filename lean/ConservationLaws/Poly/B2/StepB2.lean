/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.B2.Good
import ConservationLaws.Poly.Assemble

/-!
# The step lemma of B2 (blueprint `polynomial-b2` §6.2, WP-B7)

`PolyStep.exists_fullRank_step_of_open` with the constant frame at `v = 0` replaced by the
predicate `GoodB2` at points `(v, y)` with `v` arbitrary: the frozen Lie dimension is maximized
over `(v, y)`, Lemma TS (`TwoScale.eventually_le_lieDim_zField`) is applied at the maximizer
`(v₀, y₀)`, and the rescaled parameter is `Φ(ε v₀, y₀)` (in the coordinates `ρε θ = (ε⁻¹ w, y)`
of `PolyStep.related` it is the point `(v₀, y₀)`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyB2

open PolySplit PolyFrame PolyLine PolyNet PolyRead PolyStep Graph Finset Module Polynomial Set
  Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- **The step lemma with good points `(v, y)`** (blueprint `polynomial-b2` §6.2; paper:
Section `an-fast`, "Freezing the slow parameters" and Lemma `an-quad`, bias-free half). Consider
the network `(1, d_1, …, d_{h+1})`, `d_{h+1} = 1`, `h ≥ 1`, with polynomial activation `P`. If
its tail `(d_1, …, d_{h+1})` has full rank at some parameter and `GoodB2` holds on a nonempty open
set of points `(v, y)`, then the network has full rank at some parameter. -/
theorem exists_fullRank_step_of_good (hdl : d (Fin.last (h + 1)) = 1)
    (hgood : ∃ U : Set (Vt d × Yt d wb), IsOpen U ∧ U.Nonempty ∧ ∀ q ∈ U, GoodB2 hd hd0 hh P q)
    (htail : ∃ ϑ : (layered (dt d) wb).Param,
      ((layered (dt d) wb).family (σP P) ∅).lieRank ϑ = finrank ℝ (layered (dt d) wb).Param) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (σP P) ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  have hg : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) := hga.contDiff
  have hq : ContDiff ℝ ∞ (qN (wb := wb) hd hd0 hh (σP P)) := hqa.contDiff
  have hσa := analyticOnNhd_poly P
  set Pg := Pf (gN (wb := wb) hd hd0 hh (σP P)) with hPg
  set Qg := Qf (qN (wb := wb) hd hd0 hh (σP P)) with hQg
  -- the tail has full rank on a dense open set
  obtain ⟨ϑ₁, hϑ₁⟩ := htail
  obtain ⟨G0, hG0a, hG0, hG0le⟩ := (layered (dt d) wb).exists_analytic_le_lieRank hσa ϑ₁
  have hG2a : AnalyticOnNhd ℝ (fun q : Vt d × Yt d wb => G0 q.2.2) univ := fun q _ => by
    have h1 : AnalyticAt ℝ (fun q : Vt d × Yt d wb => q.2.2) q :=
      ((ContinuousLinearMap.snd ℝ (FB d wb → ℝ) _).comp
        (ContinuousLinearMap.snd ℝ (Vt d) (Yt d wb))).analyticAt q
    exact AnalyticAt.comp (g := G0) (f := fun q : Vt d × Yt d wb => q.2.2)
      (hG0a q.2.2 (mem_univ _)) h1
  have hdense := dense_setOf_ne_zero_of_analytic hG2a
    (θ₀ := ((0 : Vt d), ((0 : FB d wb → ℝ), ϑ₁))) hG0
  -- the open set of good points
  obtain ⟨U, hU, hUne, hUgood⟩ := hgood
  set S := U ∩ {q : Vt d × Yt d wb | G0 q.2.2 ≠ 0} with hSdef
  have hS : IsOpen S :=
    hU.inter (isOpen_ne_fun (hG2a.contDiff (n := 0)).continuous continuous_const)
  obtain ⟨q₂, hq₂⟩ := hdense.inter_open_nonempty U hU hUne
  have hfull : ∀ q ∈ S, ((layered (dt d) wb).family (σP P) ∅).lieRank q.2.2
      = finrank ℝ (layered (dt d) wb).Param := fun q hq =>
    le_antisymm (Submodule.finrank_le _) (hϑ₁ ▸ hG0le q.2.2 hq.2)
  -- a point `(v₀, y₀)` where the dimension of the frozen Lie algebra is maximal
  set fdim : Vt d × Yt d wb → ℕ := fun q => lieDim (TwoScale.auxField Pg Qg q.2) (q.1, 0)
    with hfdim
  have hfD : ∀ q, fdim q ≤ finrank ℝ (Vt d × Yt d wb) := fun q => Submodule.finrank_le _
  obtain ⟨q₀, hq₀S, hq₀⟩ := Nat.findGreatest_spec (P := fun k => ∃ q ∈ S, fdim q = k)
    (hfD q₂) ⟨q₂, hq₂, rfl⟩
  have hmax : ∀ q ∈ S, fdim q ≤ fdim q₀ := fun q hq => by
    rw [hq₀]; exact Nat.le_findGreatest (hfD q) ⟨q, hq, rfl⟩
  obtain ⟨v₀, y₀⟩ := q₀
  -- lower semicontinuity in `y` at fixed `v₀`
  have hW : ∀ k, ContDiff ℝ ∞ fun p : Yt d wb × (Vt d × Yt d wb) =>
      TwoScale.auxField Pg Qg p.1 k p.2 := by
    intro k
    have hl : ContDiff ℝ ∞ fun p : Yt d wb × (Vt d × Yt d wb) => (k • p.2.1, p.1) :=
      ((contDiff_fst.comp contDiff_snd).const_smul k).prodMk contDiff_fst
    exact ((hg.comp hl).const_smul k).prodMk (hq.comp hl)
  have hlsc := eventually_lieDim_le hW y₀ (v₀, 0)
  have hfast : ∀ q ∈ U, ∀ a, ∃ η, (a, η) ∈ lieEval (TwoScale.auxField Pg Qg q.2) (q.1, 0) :=
    fun q hq => (hUgood q hq).1
  have hdimf : ∀ q ∈ U, fdim q = finrank ℝ (Vt d) +
      finrank ℝ (TwoScale.vertSp Pg Qg q.1 q.2) :=
    fun q hq => finrank_eq_add_of_fst_surj _ (hfast q hq)
  have hcy : Tendsto (fun y : Yt d wb => (v₀, y)) (𝓝 y₀) (𝓝 (v₀, y₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hSy : ∀ᶠ y in 𝓝 y₀, (v₀, y) ∈ S := hcy.eventually (hS.mem_nhds hq₀S)
  have hdim : ∀ᶠ y in 𝓝 y₀, finrank ℝ (TwoScale.vertSp Pg Qg v₀ y)
      = finrank ℝ (TwoScale.vertSp Pg Qg v₀ y₀) := by
    filter_upwards [hlsc, hSy] with y h1 h2
    have h3 := hmax (v₀, y) h2
    have e1 := hdimf (v₀, y) h2.1
    have e2 := hdimf (v₀, y₀) hq₀S.1
    simp only [hfdim] at h1 h3 e1 e2
    omega
  have hTE : ∀ᶠ y in 𝓝 y₀, ∀ j, Tf P j y ∈ TwoScale.vertSp Pg Qg v₀ y := by
    filter_upwards [hSy] with y hy
    exact (hUgood (v₀, y) hy.1).2
  have hPc : ∀ t, ContDiff ℝ ∞ (Pg t) := contDiff_Pf hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qg t) := contDiff_Qf hq
  -- Lemma TS at `(v₀, y₀)`
  have hTS := TwoScale.eventually_le_lieDim_zField hPc hQc (hfast (v₀, y₀) hq₀S.1) hdim
    (contDiff_Tf P) hTE
  rw [lieDim_Tf P y₀ (hfull (v₀, y₀) hq₀S)] at hTS
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hev' := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
    ((hsq.eventually hTS).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε0, hε⟩ := hev'.exists
  have hε0' : ε ≠ 0 := hε0
  have hT := hε (pow_ne_zero 2 hε0')
  -- the rescaling, at the parameter `Φ(ε v₀, y₀)`
  set θ := Φ hd0 (ε • v₀) y₀ with hθ
  have hB : ∀ k, ContDiff ℝ ∞ (((layered d wb).family (σP P) ∅).gens k) := fun k =>
    (layered d wb).contDiff_field hσa k.1 k.2
  set Z := fun k : ((layered d wb).Input → ℝ) × (layered d wb).Output =>
    TwoScale.zField Pg Qg (ε ^ 2) (ε * k.1 (inpI hd hd0)) with hZ
  have hB' : ∀ k, ContDiff ℝ ∞ (fun p => (ε⁻¹ ^ 2) • Z k p) := fun k =>
    (TwoScale.contDiff_zField hPc hQc _ _).const_smul _
  have hrel := lieDim_le_of_related (ρε hd0 ε) 0 hB hB'
    (fun k p => related hd hd0 hh P hdl hε0' k p) θ
  have hρθ : ρε hd0 ε θ + 0 = (v₀, y₀) := by
    rw [add_zero, ρε_apply, hθ, wt_Φ, btY_Φ, tP_Φ hd hd0, smul_smul, inv_mul_cancel₀ hε0',
      one_smul]
  rw [hρθ, ← Family.lieRank_eq] at hrel
  have hZB : lieDim (TwoScale.zField Pg Qg (ε ^ 2)) (v₀, y₀)
      ≤ lieDim (fun k p => (ε⁻¹ ^ 2) • Z k p) (v₀, y₀) := by
    unfold lieDim
    apply Submodule.finrank_mono
    have hc := lieEval_const_smul (B := Z) (pow_ne_zero 2 (inv_ne_zero hε0')) (v₀, y₀)
    have e : (fun k => (ε⁻¹ ^ 2) • Z k) = fun k p => (ε⁻¹ ^ 2) • Z k p := rfl
    rw [e] at hc
    rw [hc]
    refine lieEval_mono (fun t => ?_) _
    have e2 : TwoScale.zField Pg Qg (ε ^ 2) t = Z (xs (t / ε), outF hd hh) := by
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
  have hT' : finrank ℝ (Vt d) + finrank ℝ (Yt d wb)
      ≤ lieDim (TwoScale.zField Pg Qg (ε ^ 2)) (v₀, y₀) := hT
  refine ⟨θ, le_antisymm (Submodule.finrank_le _) ?_⟩
  omega

end PolyB2

end ConservationLaws
