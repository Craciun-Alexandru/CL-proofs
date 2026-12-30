/-
**MIX, the assembly** (blueprint `polynomial-heavy` §4.3, last item; blueprint `polynomial` Step N4 with
abstract targets): Lemma TS (`TwoScale.eventually_le_lieDim_zField`) for the frozen fields
`gM`, `qM` of `Heavy/MixFields.lean`, and the rescaling `B = εv`, `s = t/ε` (the fast multiplier
`b_* = 1` is absorbed into `ε`, the slow `ds` sits in `qM`).

`mix_of_targets`: if on a nonempty open set `U` of slow points `(D, y)` the frozen system has a
constant frame, and smooth fields `T_j` on the slow space with values in the vertical spaces
`E(0, y)` have full rank on `U`, then the AN-fields `anField F 1 ds s` have full rank at some
real point.
-/
import ConservationLaws.Heavy.MixFields

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Heavy

namespace Mix

open MvPolynomial Finset AnVar Module Filter PolyFrame Set
open scoped Topology ContDiff Classical

noncomputable section

variable {m : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
  (F : MvPolynomial (Fin m ⊕ Y) ℝ) (ds : ℝ)

/-- The constant frame at the slow point `y` (Step N2). -/
def FrmM (y : Ys m Y) : Prop :=
  ∃ (r : ℕ) (cb : Basis (Fin r) ℝ (Fin m → ℝ)) (Ω : Fin r → (Fin m → ℝ) →L[ℝ] Ys m Y),
    ∀ j, LieSpan (aux (gM F) (qM F ds) y) (ConstFrame.frameField cb Ω j)

theorem fast_of_FrmM (y : Ys m Y) (hK : FrmM F ds y) (a : Fin m → ℝ) :
    ∃ η, (a, η) ∈ lieEval (TwoScale.auxField (Pf (gM F)) (Qf (qM F ds)) y) (0, 0) := by
  obtain ⟨n, c, Ω, hC⟩ := hK
  have hS : (lieEval (TwoScale.auxField (Pf (gM F)) (Qf (qM F ds)) y) (0, 0)).comap
      (LinearMap.inl ℝ (Fin m → ℝ) (Ys m Y)) = ⊤ := by
    rw [eq_top_iff, ← c.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := (hC j).mem_lieEval (0, 0)
    simp only [ConstFrame.frameField, map_zero] at this
    exact this
  refine ⟨0, ?_⟩
  have : a ∈ (lieEval (TwoScale.auxField (Pf (gM F)) (Qf (qM F ds)) y) (0, 0)).comap
      (LinearMap.inl ℝ (Fin m → ℝ) (Ys m Y)) := by
    rw [hS]; exact Submodule.mem_top
  simpa using this

/-- The rescaled projection `x ↦ (ε⁻¹ B, (D, y))`. -/
def piε (ε : ℝ) : (AnVar (Fin m) Y → ℝ) →L[ℝ] (Fin m → ℝ) × Ys m Y :=
  ((ε⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).prodMap
    (ContinuousLinearMap.id ℝ (Ys m Y))).comp
    ((splitL (m := m) (Y := Y)).toContinuousLinearMap)

theorem piε_apply (ε : ℝ) (x : AnVar (Fin m) Y → ℝ) :
    piε ε x = (ε⁻¹ • (splitL x).1, (splitL x).2) := rfl

theorem contDiff_anField (s : ℝ) : ContDiff ℝ ∞ (polyEval (anField F 1 ds s)) :=
  contDiff_polyEval _

/-- **The rescaling**: the AN-fields `X_s` are related by `piε ε` to the fields
`ε⁻² Z^{ε²}_{εs}` of Lemma TS. -/
theorem related (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) (x : AnVar (Fin m) Y → ℝ) :
    piε ε (polyEval (anField F 1 ds s) x) =
      (ε⁻¹ ^ 2) • TwoScale.zField (Pf (gM F)) (Qf (qM F ds)) (ε ^ 2) (ε * s) (piε ε x + 0) := by
  rw [add_zero, piε_apply, piε_apply, splitL_anField]
  have e : (ε * s) • ε⁻¹ • (splitL x).1 = s • (splitL x).1 := by
    rw [smul_smul]; congr 1; field_simp
  refine Prod.ext ?_ ?_
  · simp only [TwoScale.zField, Pf, Prod.smul_fst, e, smul_smul]
    congr 1
    field_simp
  · simp only [TwoScale.zField, Qf, Prod.smul_snd, e, smul_smul]
    rw [show ε⁻¹ ^ 2 * ε ^ 2 = 1 by field_simp, one_smul]

variable {F ds}

/-- **MIX from abstract targets** (blueprint `polynomial-heavy` §4.3; blueprint `polynomial` Step N4). -/
theorem mix_of_targets {U : Set (Ys m Y)} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUfrm : ∀ y ∈ U, FrmM F ds y)
    {J : Type*} (T : J → Ys m Y → Ys m Y) (hTc : ∀ j, ContDiff ℝ ∞ (T j))
    (hTE : ∀ y ∈ U, ∀ j, T j y ∈ TwoScale.vertSp (Pf (gM F)) (Qf (qM F ds)) 0 y)
    (hTdim : ∀ y ∈ U, lieDim T y = finrank ℝ (Ys m Y)) :
    ∃ b₀ : AnVar (Fin m) Y → ℝ,
      lieDim (fun s : ℝ => polyEval (anField F 1 ds s)) b₀ = Fintype.card (AnVar (Fin m) Y) := by
  have hg : ContDiff ℝ ∞ (gM F) := (analyticOnNhd_gM (Y := Y) F).contDiff
  have hq : ContDiff ℝ ∞ (qM F ds) := (analyticOnNhd_qM (Y := Y) F ds).contDiff
  obtain ⟨y₂, hy₂⟩ := hUne
  -- a slow point where the dimension of the frozen Lie algebra is maximal
  set fdim : Ys m Y → ℕ := fun y =>
    lieDim (TwoScale.auxField (Pf (gM F)) (Qf (qM F ds)) y) (0, 0) with hfdim
  have hfD : ∀ y, fdim y ≤ finrank ℝ ((Fin m → ℝ) × Ys m Y) := fun y => Submodule.finrank_le _
  obtain ⟨y₀, hy₀S, hy₀⟩ := Nat.findGreatest_spec (P := fun k => ∃ y ∈ U, fdim y = k)
    (hfD y₂) ⟨y₂, hy₂, rfl⟩
  have hmax : ∀ y ∈ U, fdim y ≤ fdim y₀ := fun y hy => by
    rw [hy₀]; exact Nat.le_findGreatest (hfD y) ⟨y, hy, rfl⟩
  have hW : ∀ k : ℝ, ContDiff ℝ ∞ fun p : Ys m Y × ((Fin m → ℝ) × Ys m Y) =>
      TwoScale.auxField (Pf (gM F)) (Qf (qM F ds)) p.1 k p.2 := by
    intro k
    have hl : ContDiff ℝ ∞ fun p : Ys m Y × ((Fin m → ℝ) × Ys m Y) => (k • p.2.1, p.1) :=
      ((contDiff_fst.comp contDiff_snd).const_smul k).prodMk contDiff_fst
    exact ((hg.comp hl).const_smul k).prodMk (hq.comp hl)
  have hlsc := eventually_lieDim_le hW y₀ (0, 0)
  have hfast : ∀ y ∈ U, ∀ a, ∃ η, (a, η) ∈ lieEval (TwoScale.auxField
      (Pf (gM F)) (Qf (qM F ds)) y) (0, 0) := fun y hy a => fast_of_FrmM F ds y (hUfrm y hy) a
  have hdimf : ∀ y ∈ U, fdim y = finrank ℝ (Fin m → ℝ) + finrank ℝ (TwoScale.vertSp
      (Pf (gM F)) (Qf (qM F ds)) 0 y) :=
    fun y hy => finrank_eq_add_of_fst_surj _ (hfast y hy)
  have hdim : ∀ᶠ y in 𝓝 y₀, finrank ℝ (TwoScale.vertSp (Pf (gM F)) (Qf (qM F ds)) 0 y) =
      finrank ℝ (TwoScale.vertSp (Pf (gM F)) (Qf (qM F ds)) 0 y₀) := by
    filter_upwards [hlsc, hU.mem_nhds hy₀S] with y h1 h2
    have h3 := hmax y h2
    have e1 := hdimf y h2
    have e2 := hdimf y₀ hy₀S
    simp only [hfdim] at h1 h3 e1 e2
    omega
  have hTE' : ∀ᶠ y in 𝓝 y₀, ∀ j, T j y ∈ TwoScale.vertSp (Pf (gM F)) (Qf (qM F ds)) 0 y := by
    filter_upwards [hU.mem_nhds hy₀S] with y hy
    exact hTE y hy
  have hPc : ∀ t, ContDiff ℝ ∞ (Pf (gM F) t) := contDiff_Pf hg
  have hQc : ∀ t, ContDiff ℝ ∞ (Qf (qM F ds) t) := contDiff_Qf hq
  -- Lemma TS
  have hTS := TwoScale.eventually_le_lieDim_zField hPc hQc (hfast y₀ hy₀S) hdim hTc hTE'
  rw [hTdim y₀ hy₀S] at hTS
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ))
  have hev' := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
    ((hsq.eventually hTS).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε0, hε⟩ := hev'.exists
  have hε0' : ε ≠ 0 := hε0
  have hT := hε (pow_ne_zero 2 hε0')
  -- the rescaling
  set Z := fun s : ℝ => TwoScale.zField (Pf (gM F)) (Qf (qM F ds)) (ε ^ 2) (ε * s) with hZ
  have hB' : ∀ s, ContDiff ℝ ∞ (fun p => (ε⁻¹ ^ 2) • Z s p) := fun s =>
    (TwoScale.contDiff_zField hPc hQc _ _).const_smul _
  set b₀ : AnVar (Fin m) Y → ℝ := splitL.symm (0, y₀) with hb₀
  have hrel := lieDim_le_of_related (piε ε) 0 (contDiff_anField F ds) hB'
    (fun s x => related F ds ε hε0' s x) b₀
  have hπ : piε ε b₀ + 0 = (0, y₀) := by
    rw [add_zero, piε_apply, hb₀, ContinuousLinearEquiv.apply_symm_apply, smul_zero]
  rw [hπ] at hrel
  have hZB : lieDim (TwoScale.zField (Pf (gM F)) (Qf (qM F ds)) (ε ^ 2)) (0, y₀)
      ≤ lieDim (fun s p => (ε⁻¹ ^ 2) • Z s p) (0, y₀) := by
    unfold lieDim
    apply Submodule.finrank_mono
    have hc := lieEval_const_smul (B := Z) (pow_ne_zero 2 (inv_ne_zero hε0')) ((0 : Fin m → ℝ), y₀)
    have e : (fun s => (ε⁻¹ ^ 2) • Z s) = fun s p => (ε⁻¹ ^ 2) • Z s p := rfl
    rw [e] at hc
    rw [hc]
    refine lieEval_mono (fun t => ?_) _
    have e2 : TwoScale.zField (Pf (gM F)) (Qf (qM F ds)) (ε ^ 2) t = Z (t / ε) := by
      simp only [hZ]
      rw [mul_div_cancel₀ _ hε0']
    rw [e2]
    exact LieSpan.gen _
  have hcard : Fintype.card (AnVar (Fin m) Y) =
      finrank ℝ (Fin m → ℝ) + finrank ℝ (Ys m Y) := by
    rw [← Module.finrank_prod, ← Module.finrank_fintype_fun_eq_card (R := ℝ)]
    exact (splitL (m := m) (Y := Y)).toLinearEquiv.finrank_eq
  refine ⟨b₀, le_antisymm ?_ ?_⟩
  · have := Submodule.finrank_le (lieEval (fun s : ℝ => polyEval (anField F 1 ds s)) b₀)
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this
  · rw [hcard]
    exact hT.trans (hZB.trans hrel)

end

end Mix

end Heavy

end ConservationLaws
