/-
Step N4 of the blueprint `polynomial` with abstract targets: if a nonempty open set `U` of
slow points has a constant frame, and smooth fields `T_j` on the slow space take values in the
vertical spaces `E(0, y)`, `y ∈ U`, and have full Lie rank on `U`, then the network has full
rank (`exists_fullRank_of_targets`). Used for the exceptional activations, where the targets are
not the tail gradients (blueprint `polynomial-heavy`, blueprint `polynomial-rest` §2.2).
-/
import ConservationLaws.Poly.Assemble

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyStep

open PolySplit PolyFrame PolyLine PolyNet PolyRead Graph Graph.Bi Finset Module Polynomial Set
  Filter
open scoped Classical Topology ContDiff

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : ℝ[X])

/-- **Step N4 with abstract targets.** -/
theorem exists_fullRank_of_targets (hdl : d (Fin.last (h + 1)) = 1)
    {U : Set (Yt d wb)} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUfrm : ∀ y ∈ U, Frm hd hd0 hh P y)
    {J : Type*} (T : J → Yt d wb → Yt d wb) (hTc : ∀ j, ContDiff ℝ ∞ (T j))
    (hTE : ∀ y ∈ U, ∀ j, T j y ∈ TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y)
    (hTdim : ∀ y ∈ U, lieDim T y = finrank ℝ (Yt d wb)) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family (σP P) ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  have hga := analyticOnNhd_gN (wb := wb) hd hd0 hh P
  have hqa := analyticOnNhd_qN (wb := wb) hd hd0 hh P
  have hg : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) := hga.contDiff
  have hq : ContDiff ℝ ∞ (qN (wb := wb) hd hd0 hh (σP P)) := hqa.contDiff
  have hσa := analyticOnNhd_poly P
  set S := U with hSdef
  have hS : IsOpen S := hU
  obtain ⟨y₂, hy₂⟩ := hUne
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
    fun y hy a => fast_of_Frm hd hd0 hh P y (hUfrm y hy) a
  have hdimf : ∀ y ∈ U, fdim y = finrank ℝ (Vt d) + finrank ℝ (TwoScale.vertSp
      (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y) :=
    fun y hy => finrank_eq_add_of_fst_surj _ (hfast y hy)
  have hdim : ∀ᶠ y in 𝓝 y₀, finrank ℝ (TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y) = finrank ℝ (TwoScale.vertSp
      (Pf (gN (wb := wb) hd hd0 hh (σP P))) (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y₀) := by
    filter_upwards [hlsc, hS.mem_nhds hy₀S] with y h1 h2
    have h3 := hmax y h2
    have e1 := hdimf y h2
    have e2 := hdimf y₀ hy₀S
    simp only [hfdim] at h1 h3 e1 e2
    omega
  have hTE' : ∀ᶠ y in 𝓝 y₀, ∀ j, T j y ∈ TwoScale.vertSp (Pf (gN (wb := wb) hd hd0 hh (σP P)))
      (Qf (qN (wb := wb) hd hd0 hh (σP P))) 0 y := by
    filter_upwards [hS.mem_nhds hy₀S] with y hy
    exact hTE y hy
  have hPc : ∀ t, ContDiff ℝ ∞ (Pf (gN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Pf hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qf (qN (wb := wb) hd hd0 hh (σP P)) t) := contDiff_Qf hq
  -- Lemma TS
  have hTS := TwoScale.eventually_le_lieDim_zField hPc hQc (hfast y₀ hy₀S) hdim
    hTc hTE'
  rw [hTdim y₀ hy₀S] at hTS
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


end PolyStep

end ConservationLaws
