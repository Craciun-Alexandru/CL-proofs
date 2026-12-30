/-
Lemma `app-bias-lem:freeze` (fast and slow variables), parts (a) and (b).
Paper: Appendix E (`appendix/e-polynomial.tex`), Section `app-bias-sec`.

For fixed `y` the fields `(P_t(·, y), Q_t(·, y))` on `ℝ^m × ℝ^M` do not depend on the second
coordinate. The paper assumes linear combinations `V_i = (∂_{v_i}, g_i)` of words in these fields
with `g_i` polynomial in `v`, and proves: (a) the space `E(y) = {q : (0, q) ∈ ev_v(𝔏_y)}` does not
depend on `v`; (b) if `λ ⊥ E(y)`, then `⟨λ, Q_t⟩ = Σ_i (P_t)_i ⟨λ, g_i⟩` and
`∂_{v_i} ⟨λ, g_j⟩ = ∂_{v_j} ⟨λ, g_i⟩`.

Here the setting is abstract: analytic fields `A_k` on `V × Y` which do not depend on the second
variable (`ConstFrame.Good`), whose Lie algebra contains fields `V_j(v, η) = (c_j, g_j(v))` for a
basis `c` of `V` and analytic maps `g_j : V → Y`. The proof is the paper's: for `W` in the Lie
algebra the vertical vector `e_W(v) = W_Y(v) - Σ_j α_j(W_V(v)) g_j(v)` lies in `E(v)`, and its
derivative along `V_u = Σ_j α_j(u) V_j` is `e_{[V_u, W]} - Σ_j α_j(W_V) e_{[V_u, V_j]}`
(`hasDerivAt_eV_line`), so all derivatives of `λ(e_W)` along a line are combinations, with smooth
coefficients, of values `λ(e_{W'})` (the module of the paper, `LF`); at the base point they vanish.

* `PolyBFreeze.vert_eq`: (a) for the abstract fields;
* `PolyBFreeze.lam_eq_sum`, `PolyBFreeze.fderiv_symm`: (b) for the abstract fields;
* `PolyBFreeze.freeze_a`, `PolyBFreeze.freeze_b`: (a) and (b) for the fields
  `(P_t(·, y), Q_t(·, y))` (`TwoScale.auxField`) on `ℝ^m × ℝ^M`, with `c` the standard basis.
-/
import ConservationLaws.Poly.ConstFrame
import ConservationLaws.Poly.TwoScale

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.PolyBFreeze

open Set Module VectorField Filter ConstFrame
open scoped Topology ContDiff

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {I : Type*}
  {ι : Type*} [Fintype ι] (c : Basis ι ℝ V) (g : ι → V → Y)

/-- The field `V_j(v, η) = (c_j, g_j(v))`. -/
noncomputable def frm (j : ι) : V × Y → V × Y := fun p => (c j, g j p.1)

/-- The field `V_u = Σ_j α_j(u) V_j`. -/
noncomputable def frmU (u : V) : V × Y → V × Y := ∑ j, coord c j u • frm c g j

theorem frmU_apply (u : V) (p : V × Y) :
    frmU c g u p = (u, ∑ j, coord c j u • g j p.1) := by
  simp only [frmU, Finset.sum_apply, Pi.smul_apply, frm]
  ext
  · simp only [Prod.fst_sum, Prod.smul_fst]; exact sum_coord_smul c u
  · simp [Prod.snd_sum]

/-- The vertical vector `e_W(v) = W_Y(v) - Σ_j α_j(W_V(v)) g_j(v)`. -/
noncomputable def eV (W : V × Y → V × Y) (v : V) : Y :=
  (W (v, 0)).2 - ∑ j, coord c j (W (v, 0)).1 • g j v

variable {c g}

theorem good_frm (hg : ∀ j, AnalyticOnNhd ℝ (g j) univ) (j : ι) : Good (frm c g j) :=
  ⟨fun p _ => analyticAt_const.prod
    (AnalyticAt.comp (g := g j) (f := Prod.fst) (hg j p.1 (mem_univ _)) analyticAt_fst),
    fun _ _ => rfl⟩

theorem good_frmU (hg : ∀ j, AnalyticOnNhd ℝ (g j) univ) (u : V) : Good (frmU c g u) := by
  have e : frmU c g u = fun p : V × Y => (u, ∑ j, coord c j u • g j p.1) :=
    funext (frmU_apply c g u)
  refine ⟨?_, fun p q => by rw [e]⟩
  intro p _
  rw [e]
  exact analyticAt_const.prod (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.smul
    (AnalyticAt.comp (g := g j) (f := Prod.fst) (hg j p.1 (mem_univ _)) analyticAt_fst))

variable {A : I → V × Y → V × Y}

theorem lieSpan_frmU [Nonempty ι] (hC : ∀ j, LieSpan A (frm c g j)) (u : V) :
    LieSpan A (frmU c g u) :=
  LieSpan.sum Finset.univ Finset.univ_nonempty fun j _ => (hC j).smul _

/-- `e_W(v)` lies in the vertical space `E(v)`. -/
theorem eV_mem (hC : ∀ j, LieSpan A (frm c g j)) {W : V × Y → V × Y} (hW : LieSpan A W)
    (v : V) : eV c g W v ∈ vert A v := by
  show (0, eV c g W v) ∈ lieEval A (v, 0)
  have hsum : ∑ j, coord c j (W (v, 0)).1 • frm c g j (v, 0) ∈ lieEval A (v, 0) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((hC j).mem_lieEval _)
  have hmem := Submodule.sub_mem _ (hW.mem_lieEval (v, 0)) hsum
  convert hmem using 1
  ext
  · simp only [Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, frm]
    rw [sum_coord_smul, sub_self]
  · simp only [eV, Prod.snd_sub, Prod.snd_sum, Prod.smul_snd, frm]

theorem analyticOnNhd_eV (hg : ∀ j, AnalyticOnNhd ℝ (g j) univ) {W : V × Y → V × Y}
    (hW : Good W) : AnalyticOnNhd ℝ (eV c g W) univ := by
  intro v _
  have hw : AnalyticAt ℝ (fun v : V => W (v, 0)) v :=
    AnalyticAt.comp (g := W) (f := fun v : V => (v, (0 : Y))) (hW.1 _ (mem_univ _))
      (analyticAt_id.prod analyticAt_const)
  unfold eV
  refine (((ContinuousLinearMap.snd ℝ V Y).analyticAt _).comp hw).sub
    (Finset.analyticAt_fun_sum _ fun j _ => ?_)
  exact (((coord c j).analyticAt _).comp
    (((ContinuousLinearMap.fst ℝ V Y).analyticAt _).comp hw)).smul (hg j v (mem_univ _))

/-- **The derivative of `e_W` along `V_u`**:
`∂_u e_W = e_{[V_u, W]} - Σ_j α_j(W_V) e_{[V_u, V_j]}`. -/
theorem hasDerivAt_eV_line (hg : ∀ j, AnalyticOnNhd ℝ (g j) univ) {W : V × Y → V × Y}
    (hW : Good W) (v₀ u : V) (s : ℝ) :
    HasDerivAt (fun s : ℝ => eV c g W (v₀ + s • u))
      (eV c g (lieBracket ℝ (frmU c g u) W) (v₀ + s • u)
        - ∑ j, coord c j (W (v₀ + s • u, 0)).1 •
          eV c g (lieBracket ℝ (frmU c g u) (frm c g j)) (v₀ + s • u)) s := by
  have hgd : ∀ j, Differentiable ℝ (g j) := fun j v => (hg j v (mem_univ _)).differentiableAt
  set w : V → V × Y := fun v => W (v, 0) with hw
  have hwd : Differentiable ℝ w := hW.differentiable.comp (differentiable_id.prodMk
    (differentiable_const _))
  have hline : HasDerivAt (fun s : ℝ => v₀ + s • u) u s := by
    simpa using ((hasDerivAt_id s).smul_const u).const_add v₀
  have hwl : HasDerivAt (fun s : ℝ => w (v₀ + s • u)) (fderiv ℝ w (v₀ + s • u) u) s :=
    HasFDerivAt.comp_hasDerivAt (l := w) s (hwd _).hasFDerivAt hline
  have h1 : HasDerivAt (fun s : ℝ => (w (v₀ + s • u)).2) (fderiv ℝ w (v₀ + s • u) u).2 s :=
    (ContinuousLinearMap.snd ℝ V Y).hasFDerivAt.comp_hasDerivAt s hwl
  have h1' : HasDerivAt (fun s : ℝ => (w (v₀ + s • u)).1) (fderiv ℝ w (v₀ + s • u) u).1 s :=
    (ContinuousLinearMap.fst ℝ V Y).hasFDerivAt.comp_hasDerivAt s hwl
  have h2 : ∀ j, HasDerivAt (fun s : ℝ => coord c j (w (v₀ + s • u)).1 • g j (v₀ + s • u))
      (coord c j (w (v₀ + s • u)).1 • fderiv ℝ (g j) (v₀ + s • u) u
        + coord c j (fderiv ℝ w (v₀ + s • u) u).1 • g j (v₀ + s • u)) s := by
    intro j
    have ha := (coord c j).hasFDerivAt.comp_hasDerivAt s h1'
    have hb := ((hgd j) (v₀ + s • u)).hasFDerivAt.comp_hasDerivAt s hline
    exact ha.smul hb
  have h3 := h1.sub (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h2 j)
  set v := v₀ + s • u with hv
  refine h3.congr_deriv ?_
  -- the brackets at `(v, 0)`
  set G : V → Y := fun v => ∑ j, coord c j u • g j v with hG
  have hF1 : (fun v : V => (frmU c g u (v, 0)).1) = fun _ => u := by
    funext v; rw [frmU_apply]
  have hF2 : (fun v : V => (frmU c g u (v, 0)).2) = G := by
    funext v; rw [frmU_apply]
  have hbr := lieBracket_fstOnly (good_frmU (c := c) hg u).differentiable hW.differentiable
    (good_frmU (c := c) hg u).2 hW.2 0 (v, 0)
  have hbrj : ∀ j, lieBracket ℝ (frmU c g u) (frm c g j) (v, 0) =
      (0, fderiv ℝ (g j) v u - fderiv ℝ G v (c j)) := by
    intro j
    rw [lieBracket_fstOnly (good_frmU (c := c) hg u).differentiable (good_frm (c := c) hg j).differentiable
      (good_frmU (c := c) hg u).2 (good_frm (c := c) hg j).2 0 (v, 0), hF1, hF2]
    simp [frm, frmU_apply, lieBracket_eq, fderiv_const_apply]
  have hfst : fderiv ℝ (fun v => (W (v, 0)).1) v = (ContinuousLinearMap.fst ℝ V Y).comp
      (fderiv ℝ w v) := (hwd v).hasFDerivAt.fst.fderiv
  have hsnd : fderiv ℝ (fun v => (W (v, 0)).2) v = (ContinuousLinearMap.snd ℝ V Y).comp
      (fderiv ℝ w v) := (hwd v).hasFDerivAt.snd.fderiv
  have hsplit : fderiv ℝ G v (W (v, 0)).1 =
      ∑ j, coord c j (W (v, 0)).1 • fderiv ℝ G v (c j) := by
    conv_lhs => rw [← sum_coord_smul c (W (v, 0)).1]
    simp [map_sum, map_smul]
  have heV : ∀ j, eV c g (lieBracket ℝ (frmU c g u) (frm c g j)) v =
      fderiv ℝ (g j) v u - fderiv ℝ G v (c j) := by
    intro j
    simp only [eV, hbrj, map_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  simp only [heV]
  simp only [eV, hbr, hF1, hF2, lieBracket_eq, fderiv_const_apply, hfst, hsnd,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hsplit, smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hw]
  simp only [frmU_apply]
  simp
  abel

/-! ### The module of line functions -/

section line

variable (c g A) (lam : Y →L[ℝ] ℝ) (v₀ u : V)

/-- Finite sums of functions `s ↦ φ(s) λ(e_W(v₀ + s u))` with smooth `φ` and `W` in the Lie
algebra (the module of the paper, along a line). -/
inductive LF : (ℝ → ℝ) → Prop
  | zero : LF 0
  | term (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (W : V × Y → V × Y) (hW : LieSpan A W) :
      LF fun s => φ s * lam (eV c g W (v₀ + s • u))
  | add {f₁ f₂ : ℝ → ℝ} : LF f₁ → LF f₂ → LF (f₁ + f₂)

variable {c g A lam v₀ u}

theorem LF.sum {κ : Type*} (t : Finset κ) {f : κ → ℝ → ℝ} (hf : ∀ j ∈ t, LF c g A lam v₀ u (f j)) :
    LF c g A lam v₀ u fun s => ∑ j ∈ t, f j s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have e : (fun s : ℝ => ∑ j ∈ (∅ : Finset κ), f j s) = 0 := by funext s; simp
    rw [e]; exact LF.zero
  | insert a t ha ih =>
    have e : (fun s => ∑ j ∈ insert a t, f j s) = f a + fun s => ∑ j ∈ t, f j s := by
      funext s; simp [Finset.sum_insert ha]
    rw [e]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable (hA : ∀ k, Good (A k)) (hg : ∀ j, AnalyticOnNhd ℝ (g j) univ)
include hA hg

theorem contDiff_line {W : V × Y → V × Y} (hW : LieSpan A W) :
    ContDiff ℝ ∞ fun s : ℝ => lam (eV c g W (v₀ + s • u)) := by
  refine AnalyticOnNhd.contDiff fun s _ => ?_
  have hl : AnalyticAt ℝ (fun s : ℝ => v₀ + s • u) s :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (lam.analyticAt _).comp
    ((analyticOnNhd_eV hg (LieSpan.good hA hW) _ (mem_univ _)).comp hl)

theorem LF.contDiff {f : ℝ → ℝ} (hf : LF c g A lam v₀ u f) : ContDiff ℝ ∞ f := by
  induction hf with
  | zero => exact contDiff_const
  | term φ hφ W hW => exact hφ.mul (contDiff_line hA hg hW)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂

/-- **The module is closed under differentiation along the line.** -/
theorem LF.deriv_mem [Nonempty ι] (hC : ∀ j, LieSpan A (frm c g j)) {f : ℝ → ℝ}
    (hf : LF c g A lam v₀ u f) : LF c g A lam v₀ u (deriv f) := by
  induction hf with
  | zero =>
    have e : deriv (0 : ℝ → ℝ) = 0 := by funext s; simp
    rw [e]; exact LF.zero
  | term φ hφ W hW =>
    have hWg := LieSpan.good hA hW
    have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
    have hd : ∀ s, HasDerivAt (fun s => φ s * lam (eV c g W (v₀ + s • u)))
        (deriv φ s * lam (eV c g W (v₀ + s • u)) + φ s *
          lam (eV c g (lieBracket ℝ (frmU c g u) W) (v₀ + s • u)
            - ∑ j, coord c j (W (v₀ + s • u, 0)).1 •
              eV c g (lieBracket ℝ (frmU c g u) (frm c g j)) (v₀ + s • u))) s := fun s =>
      (hφd s).hasDerivAt.mul
        (lam.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_eV_line hg hWg v₀ u s))
    have e : deriv (fun s => φ s * lam (eV c g W (v₀ + s • u))) =
        ((fun s => deriv φ s * lam (eV c g W (v₀ + s • u))) +
          fun s => φ s * lam (eV c g (lieBracket ℝ (frmU c g u) W) (v₀ + s • u))) +
        fun s => ∑ j, (fun s => -(φ s * coord c j (W (v₀ + s • u, 0)).1)) s *
          lam (eV c g (lieBracket ℝ (frmU c g u) (frm c g j)) (v₀ + s • u)) := by
      funext s
      rw [(hd s).deriv]
      simp only [Pi.add_apply, map_sub, map_sum, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring_nf
    rw [e]
    have hWc : ContDiff ℝ ∞ fun s : ℝ => W (v₀ + s • u, 0) :=
      (hWg.1.contDiff).comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
        contDiff_const)
    refine ((LF.term _ (contDiff_infty_iff_deriv.1 hφ).2 W hW).add
      (LF.term φ hφ _ ((lieSpan_frmU hC u).bracket hW))).add
      (LF.sum Finset.univ fun j _ => LF.term _ ?_ _ ((lieSpan_frmU hC u).bracket (hC j)))
    exact (hφ.mul (((coord c j).contDiff).comp (contDiff_fst.comp hWc))).neg
  | @add f₁ f₂ hf₁ hf₂ ih₁ ih₂ =>
    have e : deriv (f₁ + f₂) = deriv f₁ + deriv f₂ := by
      funext s
      exact deriv_add (((hf₁.contDiff hA hg).differentiable (by simp)) s)
        (((hf₂.contDiff hA hg).differentiable (by simp)) s)
    rw [e]; exact ih₁.add ih₂

omit hA hg in
/-- The elements of the module vanish at the base point. -/
theorem LF.eval_zero (hC : ∀ j, LieSpan A (frm c g j)) (hlam : ∀ η ∈ vert A v₀, lam η = 0)
    {f : ℝ → ℝ} (hf : LF c g A lam v₀ u f) : f 0 = 0 := by
  induction hf with
  | zero => rfl
  | term φ hφ W hW =>
    simp only [zero_smul, add_zero]
    rw [hlam _ (eV_mem hC hW v₀), mul_zero]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem LF.iteratedDeriv_zero [Nonempty ι] (hC : ∀ j, LieSpan A (frm c g j))
    (hlam : ∀ η ∈ vert A v₀, lam η = 0) (m : ℕ) :
    ∀ {f : ℝ → ℝ}, LF c g A lam v₀ u f → iteratedDeriv m f 0 = 0 := by
  induction m with
  | zero => intro f hf; exact hf.eval_zero hC hlam
  | succ m ih =>
    intro f hf
    rw [iteratedDeriv_succ']
    exact ih (hf.deriv_mem hA hg hC)

end line

/-! ### Parts (a) and (b) -/

section main

variable [Nonempty ι] (hA : ∀ k, Good (A k)) (hg : ∀ j, AnalyticOnNhd ℝ (g j) univ)
  (hC : ∀ j, LieSpan A (frm c g j))
include hA hg hC

/-- **The vertical vectors `e_W(v)` are annihilated by every `λ` vanishing on `E(v₀)`.** -/
theorem lam_eV_eq_zero (v₀ : V) (lam : Y →L[ℝ] ℝ) (hlam : ∀ η ∈ vert A v₀, lam η = 0)
    {W : V × Y → V × Y} (hW : LieSpan A W) (v : V) : lam (eV c g W v) = 0 := by
  have hLF : LF c g A lam v₀ (v - v₀) fun s => (fun _ => (1 : ℝ)) s *
      lam (eV c g W (v₀ + s • (v - v₀))) := LF.term _ contDiff_const W hW
  have han : AnalyticOnNhd ℝ (fun s : ℝ => lam (eV c g W (v₀ + s • (v - v₀)))) univ := by
    intro s _
    have hl : AnalyticAt ℝ (fun s : ℝ => v₀ + s • (v - v₀)) s :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (lam.analyticAt _).comp
      ((analyticOnNhd_eV hg (LieSpan.good hA hW) _ (mem_univ _)).comp hl)
  have h := eq_zero_of_iteratedDeriv_eq_zero han (fun m => by
    have := LF.iteratedDeriv_zero hA hg hC hlam m hLF
    simpa only [one_mul] using this) 1
  simpa using h

omit hA hg in
theorem exists_lieSpan_of_mem' {p x : V × Y} (hx : x ∈ lieEval A p) :
    ∃ W, LieSpan A W ∧ W p = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨(0 : ℝ) • frm c g j, (hC j).smul 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨W, hW, rfl⟩ := hx
    obtain ⟨W', hW', rfl⟩ := hy
    exact ⟨W + W', hW.add hW', rfl⟩
  | smul a x _ hx =>
    obtain ⟨W, hW, rfl⟩ := hx
    exact ⟨a • W, hW.smul a, rfl⟩

theorem vert_le (v v₀ : V) : vert A v ≤ vert A v₀ := by
  intro η hη
  by_contra hn
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  set lam : Y →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hlam : ∀ ζ ∈ vert A v₀, lam ζ = 0 := by
    intro ζ hζ
    have : f ζ ∈ (vert A v₀).map f := Submodule.mem_map_of_mem hζ
    rw [hmap] at this
    simpa [lam] using this
  obtain ⟨W, hW, hWv⟩ := exists_lieSpan_of_mem' hC (show (0, η) ∈ lieEval A (v, 0) from hη)
  have he : eV c g W v = η := by simp [eV, hWv]
  have := lam_eV_eq_zero hA hg hC v₀ lam hlam hW v
  rw [he] at this
  exact hf (by simpa [lam] using this)

/-- **Part (a)** for the abstract fields: the vertical space does not depend on the point. -/
theorem vert_eq (v v' : V) : vert A v = vert A v' :=
  le_antisymm (vert_le hA hg hC v v') (vert_le hA hg hC v' v)

/-- **Part (b), first identity**: if `λ` vanishes on `E`, then
`λ(A_k(v)_Y) = Σ_j α_j(A_k(v)_V) λ(g_j(v))` for every field and every `v`. -/
theorem lam_eq_sum (v₀ : V) (lam : Y →L[ℝ] ℝ) (hlam : ∀ η ∈ vert A v₀, lam η = 0) (k : I)
    (v : V) : lam (A k (v, 0)).2 = ∑ j, coord c j (A k (v, 0)).1 * lam (g j v) := by
  have := lam_eV_eq_zero hA hg hC v₀ lam hlam (LieSpan.gen k) v
  simp only [eV, map_sub, map_sum, map_smul, smul_eq_mul] at this
  linarith

/-- **Part (b), second identity**: if `λ` vanishes on `E`, then
`∂_{c_i} λ(g_j) = ∂_{c_j} λ(g_i)`. -/
theorem fderiv_symm (v₀ : V) (lam : Y →L[ℝ] ℝ) (hlam : ∀ η ∈ vert A v₀, lam η = 0) (i j : ι)
    (v : V) : lam (fderiv ℝ (g j) v (c i)) = lam (fderiv ℝ (g i) v (c j)) := by
  have hbr : lieBracket ℝ (frm c g i) (frm c g j) (v, 0) =
      (0, fderiv ℝ (g j) v (c i) - fderiv ℝ (g i) v (c j)) := by
    rw [lieBracket_fstOnly (good_frm (c := c) hg i).differentiable
      (good_frm (c := c) hg j).differentiable (good_frm (c := c) hg i).2
      (good_frm (c := c) hg j).2 0 (v, 0)]
    simp [frm, lieBracket_eq]
  have := lam_eV_eq_zero hA hg hC v₀ lam hlam ((hC i).bracket (hC j)) v
  simp only [eV, hbr, map_zero, zero_smul, Finset.sum_const_zero, sub_zero, map_sub] at this
  linarith

end main

/-! ### The fields `(P_t(·, y), Q_t(·, y))` on `ℝ^m × ℝ^M` -/

section paper

variable {m M : ℕ} {P : I → (Fin m → ℝ) × (Fin M → ℝ) → (Fin m → ℝ)}
  {Q : I → (Fin m → ℝ) × (Fin M → ℝ) → (Fin M → ℝ)}

theorem good_auxField (hP : ∀ k, AnalyticOnNhd ℝ (P k) univ)
    (hQ : ∀ k, AnalyticOnNhd ℝ (Q k) univ) (y : Fin M → ℝ) (k : I) :
    Good (TwoScale.auxField P Q y k) := by
  refine ⟨fun q _ => ?_, fun _ _ => rfl⟩
  have hl : AnalyticAt ℝ (fun q : (Fin m → ℝ) × (Fin M → ℝ) => (q.1, y)) q :=
    analyticAt_fst.prod analyticAt_const
  exact (AnalyticAt.comp (g := P k) (hP k _ (mem_univ _)) hl).prod
    (AnalyticAt.comp (g := Q k) (hQ k _ (mem_univ _)) hl)

theorem frm_basisFun (gf : Fin m → (Fin m → ℝ) → (Fin M → ℝ)) (i : Fin m) :
    frm (Pi.basisFun ℝ (Fin m)) gf i = fun p => (Pi.single i 1, gf i p.1) := by
  funext p; simp [frm]

/-- **Lemma `app-bias-lem:freeze` (a).** Let `P_t(v, y) ∈ ℝ^m` and `Q_t(v, y) ∈ ℝ^M` be analytic
(in the paper: polynomial) and let `y` be such that the Lie algebra `𝔏_y` generated by the fields
`(P_t(·, y), Q_t(·, y))` on `ℝ^m × ℝ^M` contains fields `V_i = (∂_{v_i}, g_i)`, `1 ≤ i ≤ m`, with
`g_i` analytic in `v` (in the paper: linear combinations of words with coefficients rational in
`y`, `g_i` polynomial in `v`). Then `E(y) = {q : (0, q) ∈ ev_v(𝔏_y)}` does not depend on `v`. -/
theorem freeze_a (hP : ∀ k, AnalyticOnNhd ℝ (P k) univ) (hQ : ∀ k, AnalyticOnNhd ℝ (Q k) univ)
    (y : Fin M → ℝ) (gf : Fin m → (Fin m → ℝ) → (Fin M → ℝ))
    (hgf : ∀ i, AnalyticOnNhd ℝ (gf i) univ)
    (hV : ∀ i, LieSpan (TwoScale.auxField P Q y) fun p => (Pi.single i 1, gf i p.1))
    (v v' : Fin m → ℝ) : TwoScale.vertSp P Q v y = TwoScale.vertSp P Q v' y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim v v']
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact vert_eq (c := Pi.basisFun ℝ (Fin m)) (good_auxField hP hQ y) hgf
      (fun i => by rw [frm_basisFun]; exact hV i) v v'

/-- **Lemma `app-bias-lem:freeze` (b).** In the situation of part (a), let `λ ∈ ℝ^M` be orthogonal
to `E(y)`. Then `⟨λ, Q_t⟩ = Σ_i (P_t)_i ⟨λ, g_i⟩` for all `t` and `v`, and
`∂_{v_i} ⟨λ, g_j⟩ = ∂_{v_j} ⟨λ, g_i⟩` for all `i`, `j` and `v`. -/
theorem freeze_b (hP : ∀ k, AnalyticOnNhd ℝ (P k) univ) (hQ : ∀ k, AnalyticOnNhd ℝ (Q k) univ)
    (y : Fin M → ℝ) (gf : Fin m → (Fin m → ℝ) → (Fin M → ℝ))
    (hgf : ∀ i, AnalyticOnNhd ℝ (gf i) univ)
    (hV : ∀ i, LieSpan (TwoScale.auxField P Q y) fun p => (Pi.single i 1, gf i p.1))
    (v₀ : Fin m → ℝ) (lam : Fin M → ℝ)
    (hlam : ∀ q ∈ TwoScale.vertSp P Q v₀ y, ∑ a, lam a * q a = 0) :
    (∀ (k : I) (v : Fin m → ℝ), ∑ a, lam a * Q k (v, y) a =
        ∑ i, P k (v, y) i * ∑ a, lam a * gf i v a) ∧
      ∀ (i j : Fin m) (v : Fin m → ℝ),
        fderiv ℝ (fun v => ∑ a, lam a * gf j v a) v (Pi.single i 1) =
          fderiv ℝ (fun v => ∑ a, lam a * gf i v a) v (Pi.single j 1) := by
  let L : (Fin M → ℝ) →L[ℝ] ℝ := ∑ a, lam a • ContinuousLinearMap.proj a
  have hL : ∀ q, L q = ∑ a, lam a * q a := fun q => by simp [L]
  have hfd : ∀ j v, fderiv ℝ (fun v => ∑ a, lam a * gf j v a) v = L.comp (fderiv ℝ (gf j) v) := by
    intro j v
    have e : (fun v => ∑ a, lam a * gf j v a) = fun v => L (gf j v) := funext fun v => (hL _).symm
    rw [e]
    exact (L.hasFDerivAt.comp v ((hgf j v (mem_univ _)).differentiableAt.hasFDerivAt)).fderiv
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun k v => ?_, fun i => i.elim0⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 : (0, Q k (v, y)) ∈ lieEval (TwoScale.auxField P Q y) (v₀, 0) := by
      have := (LieSpan.gen (B := TwoScale.auxField P Q y) k).mem_lieEval (v₀, 0)
      convert this using 1
      refine Prod.ext (Subsingleton.elim _ _) ?_
      · simp only [TwoScale.auxField]
        rw [Subsingleton.elim v v₀]
    exact hlam _ h0
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hC : ∀ j, LieSpan (TwoScale.auxField P Q y) (frm (Pi.basisFun ℝ (Fin m)) gf j) :=
      fun i => by rw [frm_basisFun]; exact hV i
    have hlam' : ∀ η ∈ vert (TwoScale.auxField P Q y) v₀, L η = 0 :=
      fun η hη => by rw [hL]; exact hlam η hη
    refine ⟨fun k v => ?_, fun i j v => ?_⟩
    · have := lam_eq_sum (c := Pi.basisFun ℝ (Fin m)) (good_auxField hP hQ y) hgf hC v₀ L hlam' k v
      simp only [TwoScale.auxField, coord_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
        hL] at this
      exact this
    · have := fderiv_symm (c := Pi.basisFun ℝ (Fin m)) (good_auxField hP hQ y) hgf hC v₀ L hlam'
        i j v
      simp only [Pi.basisFun_apply] at this
      rw [hfd, hfd]
      exact this

end paper

end ConservationLaws.Appendix.PolyBFreeze
