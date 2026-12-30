/-
Step N2 of the blueprint `polynomial` with a general first nonlinear degree `s = n + 2`
(paper: Section `an-fast`, "Bracketing with `∇F_s` a total of `s − 2` times by `e` gives a
symmetric linear field `Lv`").

In the frozen system, `C_1(v, η) = (e, Ω₁ v)` and the bracket with `C_1` of an `η`-independent
field `(y(v), z(v))` is `(D y(v) e, D z(v) e − Ω₁ y(v))` (`lieBracket_one`). Hence
`K = ad_{C_1}^n C_{n+2}` is `(f(v), k(v))` with `f = (D_e)^n c_{n+2}` homogeneous of degree one
(so linear) and `k` homogeneous of degree two (`iter_form`). The brackets `ad_K^j C_1` are then
`((-L)^j e, Ω_j v)`, `L v = f(v)` (`exists_frame_s`). The Krylov vectors `kvec f e j` depend
continuously on the slow point (`continuous_kvec`), so the frame condition is open
(`isOpen_span_top`).
-/
import ConservationLaws.Poly.Frame
import ConservationLaws.Rates

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolySFrame

open scoped Topology ContDiff
open Set Module VectorField Filter TwoScale PolyFrame

section lemmas

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivative of a map homogeneous of degree `n + 1` is homogeneous of degree `n`. -/
theorem fderiv_hom {k : V → W} (hk : ContDiff ℝ ∞ k) {n : ℕ}
    (hom : ∀ (s : ℝ) v, k (s • v) = s ^ (n + 1) • k v) (c : V) (s : ℝ) (v : V) :
    fderiv ℝ k (s • v) c = s ^ n • fderiv ℝ k v c := by
  have hdk : ∀ w, DifferentiableAt ℝ k w := fun w => hk.differentiable (by simp) w
  have key : ∀ s : ℝ, s ≠ 0 → fderiv ℝ k (s • v) c = s ^ n • fderiv ℝ k v c := by
    intro s hs
    have e : (fun w => k (s • w)) = fun w => s ^ (n + 1) • k w := funext (hom s)
    have h1 : HasFDerivAt (fun w => k (s • w))
        ((fderiv ℝ k (s • v)).comp (s • ContinuousLinearMap.id ℝ V)) v :=
      (hdk (s • v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul s)
    have h2 : HasFDerivAt (fun w => k (s • w)) (s ^ (n + 1) • fderiv ℝ k v) v := by
      rw [e]; exact (hdk v).hasFDerivAt.const_smul _
    have h3 := congrArg (fun L : V →L[ℝ] W => L c) (h1.unique h2)
    have h3' : s • fderiv ℝ k (s • v) c = s ^ (n + 1) • fderiv ℝ k v c := by simpa using h3
    have : s • (fderiv ℝ k (s • v) c - s ^ n • fderiv ℝ k v c) = 0 := by
      rw [smul_sub, h3', smul_smul, ← pow_succ', sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h hs
    · exact sub_eq_zero.mp h
  by_cases hs : s = 0
  · subst hs
    have hc1 : Continuous fun s : ℝ => fderiv ℝ k (s • v) c :=
      ((hk.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    exact eq_at_zero hc1 ((continuous_pow n).smul continuous_const) key
  · exact key s hs

/-- The directional derivative `v ↦ D f(v) e`. -/
noncomputable def dirD (e : V) (f : V → W) : V → W := fun v => fderiv ℝ f v e

theorem contDiff_dirD (e : V) {f : V → W} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dirD e f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_iterate_dirD (e : V) {f : V → W} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ ((dirD e)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact contDiff_dirD e ih

theorem dirD_hom (e : V) {f : V → W} (hf : ContDiff ℝ ∞ f) {n : ℕ}
    (hom : ∀ (s : ℝ) v, f (s • v) = s ^ (n + 1) • f v) (s : ℝ) (v : V) :
    dirD e f (s • v) = s ^ n • dirD e f v :=
  fderiv_hom hf hom e s v

/-- **The bracket with `C_1`**: `[(e, Ω v), (y(v), z(v))] = (D y(v) e, D z(v) e − Ω y(v))`. -/
theorem lieBracket_one {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : V)
    (Ω : V →L[ℝ] Y) {yf : V → V} {ys : V → Y} (hf : Differentiable ℝ yf)
    (hs : Differentiable ℝ ys) :
    lieBracket ℝ (fun p : V × Y => (e, Ω p.1)) (fun p => (yf p.1, ys p.1))
      = fun p => (dirD e yf p.1, dirD e ys p.1 - Ω (yf p.1)) := by
  funext p
  have hX : HasFDerivAt (fun p : V × Y => (e, Ω p.1))
      ((0 : V × Y →L[ℝ] V).prod (Ω.comp (ContinuousLinearMap.fst ℝ V Y))) p :=
    (hasFDerivAt_const e p).prodMk (Ω.comp (ContinuousLinearMap.fst ℝ V Y)).hasFDerivAt
  have hY : HasFDerivAt (fun p : V × Y => (yf p.1, ys p.1))
      (((fderiv ℝ yf p.1).comp (ContinuousLinearMap.fst ℝ V Y)).prod
        ((fderiv ℝ ys p.1).comp (ContinuousLinearMap.fst ℝ V Y))) p :=
    ((hf p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      ((hs p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  rw [lieBracket_eq]
  beta_reduce
  rw [hX.fderiv, hY.fderiv]
  refine Prod.ext ?_ ?_ <;> simp [dirD]

/-- The Krylov vectors `e, -f(e), f(f(e)), …` of a map `f`. -/
noncomputable def kvec (f : V → V) (e : V) : ℕ → V
  | 0 => e
  | j + 1 => -f (kvec f e j)

theorem kvec_eq (L : V →L[ℝ] V) (e : V) (j : ℕ) : kvec L e j = ((-L) ^ j) e := by
  induction j with
  | zero => simp [kvec]
  | succ j ih => rw [kvec, ih, pow_succ']; simp

/-- A spanning condition on continuously varying vectors is open. -/
theorem isOpen_span_top {Y : Type*} [TopologicalSpace Y] [FiniteDimensional ℝ V]
    {u : Y → ℕ → V} (hu : ∀ j, Continuous fun y => u y j) :
    IsOpen {y : Y | Submodule.span ℝ (range (u y)) = ⊤} := by
  rw [isOpen_iff_mem_nhds]
  intro y₀ hy₀
  obtain ⟨F, hli, hsp⟩ := TwoScale.exists_fin_linearIndependent (u y₀)
  have hr : finrank ℝ (Submodule.span ℝ (range (u y₀))) = finrank ℝ V := by
    rw [show Submodule.span ℝ (range (u y₀)) = ⊤ from hy₀, finrank_top]
  have hc : Continuous fun y => (fun k => u y (F k)) := continuous_pi fun k => hu (F k)
  have hev := hc.continuousAt.eventually (LinearIndependent.eventually hli)
  filter_upwards [hev] with y hy
  have htop := hy.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hr])
  refine eq_top_iff.mpr (htop.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨k, rfl⟩
  exact ⟨F k, rfl⟩

end lemmas

/-! ### The frame of degree `s = n + 2` -/

section coeff

variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {g : (Fin m → ℝ) × Y → (Fin m → ℝ)} {q : (Fin m → ℝ) × Y → Y} {N : ℕ}

/-- The fast part of `C_{n+2}`. -/
noncomputable def cs (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (q : (Fin m → ℝ) × Y → Y) (N n : ℕ)
    (hN : n + 2 ≤ N) (y : Y) (v : Fin m → ℝ) : Fin m → ℝ :=
  (Cf g q N y ⟨n + 2, by omega⟩ (v, 0)).1

/-- The fast part `f = (D_e)^n c_{n+2}` of `ad_{C_1}^n C_{n+2}`, `e = g(0, y)`. -/
noncomputable def fs (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (q : (Fin m → ℝ) × Y → Y) (N n : ℕ)
    (hN : n + 2 ≤ N) (y : Y) : (Fin m → ℝ) → Fin m → ℝ :=
  (dirD (g (0, y)))^[n] (cs g q N n hN y)

variable (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (hpoly : HPoly g q N)
include hg hq hpoly

theorem iter_form (n : ℕ) (hN : n + 2 ≤ N) (y : Y) (Ω₁ : (Fin m → ℝ) →L[ℝ] Y)
    (hC1 : Cf g q N y ⟨1, by omega⟩ = fun p => (g (0, y), Ω₁ p.1)) :
    ∀ j ≤ n, ∃ z : (Fin m → ℝ) → Y, ContDiff ℝ ∞ z ∧
      (∀ (t : ℝ) v, z (t • v) = t ^ (n + 2 - j) • z v) ∧
      (∀ (t : ℝ) v, (dirD (g (0, y)))^[j] (cs g q N n hN y) (t • v)
        = t ^ (n + 1 - j) • (dirD (g (0, y)))^[j] (cs g q N n hN y) v) ∧
      (lieBracket ℝ (Cf g q N y ⟨1, by omega⟩))^[j] (Cf g q N y ⟨n + 2, by omega⟩)
        = fun p => ((dirD (g (0, y)))^[j] (cs g q N n hN y) p.1, z p.1) := by
  set e := g (0, y)
  have hCs : ContDiff ℝ ∞ (Cf g q N y ⟨n + 2, by omega⟩) := contDiff_Cf hg hq y _
  have hcs : ContDiff ℝ ∞ (cs g q N n hN y) :=
    hCs.fst.comp (contDiff_id.prodMk contDiff_const)
  intro j hj
  induction j with
  | zero =>
    refine ⟨fun v => (Cf g q N y ⟨n + 2, by omega⟩ (v, 0)).2,
      hCs.snd.comp (contDiff_id.prodMk contDiff_const), fun t v => ?_,
      fun t v => ?_, ?_⟩
    · simp only
      rw [Cf_hom hg hq hpoly y _ (by simp) t v 0]
      rfl
    · simp only [Function.iterate_zero, id, cs]
      rw [Cf_hom hg hq hpoly y _ (by simp) t v 0]
      simp
    · funext p
      simp only [Function.iterate_zero, id, cs]
      rw [Cf_indep hg hq hpoly y _ p.1 p.2]
  | succ j ih =>
    obtain ⟨z, hz, hzh, hfh, hform⟩ := ih (by omega)
    set f := (dirD e)^[j] (cs g q N n hN y) with hf
    have hfc : ContDiff ℝ ∞ f := contDiff_iterate_dirD e hcs j
    refine ⟨fun v => dirD e z v - Ω₁ (f v),
      (contDiff_dirD e hz).sub (Ω₁.contDiff.comp hfc), fun t v => ?_, fun t v => ?_, ?_⟩
    · have hz' : ∀ (s : ℝ) v, z (s • v) = s ^ ((n + 2 - (j + 1)) + 1) • z v := fun s v => by
        rw [hzh]; congr 2; omega
      have hf' : ∀ (s : ℝ) v, f (s • v) = s ^ (n + 2 - (j + 1)) • f v := fun s v => by
        rw [hfh]; congr 2; omega
      simp only
      rw [dirD_hom e hz hz', hf', map_smul, smul_sub]
    · rw [Function.iterate_succ_apply']
      have hf' : ∀ (s : ℝ) v, f (s • v) = s ^ ((n + 1 - (j + 1)) + 1) • f v := fun s v => by
        rw [hfh]; congr 2; omega
      exact dirD_hom e hfc hf' t v
    · rw [Function.iterate_succ_apply', hform, hC1,
        lieBracket_one e Ω₁ hfc.differentiable_top hz.differentiable_top]
      funext p
      rw [Function.iterate_succ_apply']

/-- **The constant frame of degree `s = n + 2`** (blueprint, Step N2; paper: Section
`an-fast`). If the vectors `kvec f e j` (`e = g(0, y)`, `f = (D_e)^n c_{n+2}` the fast part of
`ad_{C_1}^n C_{n+2}`) span `ℝ^m`, the Lie algebra of the frozen system at `y` contains fields
`(c_j, Ω_j v)` with `(c_j)` a basis. -/
theorem exists_frame_s (n : ℕ) (hN : n + 2 ≤ N) (y : Y)
    (hK : Submodule.span ℝ (range (kvec (fs g q N n hN y) (g (0, y)))) = ⊤) :
    ∃ (r : ℕ) (c : Basis (Fin r) ℝ (Fin m → ℝ)) (Ω : Fin r → (Fin m → ℝ) →L[ℝ] Y),
      ∀ j, LieSpan (aux g q y) (ConstFrame.frameField c Ω j) := by
  classical
  set e := g (0, y) with he
  set C1 := Cf g q N y ⟨1, by omega⟩ with hC1def
  set k1 : (Fin m → ℝ) → Y := fun v => (C1 (v, 0)).2 with hk1def
  have hk1d : DifferentiableAt ℝ k1 0 :=
    ((contDiff_Cf hg hq y _).snd.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) 0
  have hC1form : C1 = fun p => (e, (fderiv ℝ k1 0) p.1) := by
    funext p
    rw [hC1def, Cf_indep hg hq hpoly y _ p.1 p.2]
    refine Prod.ext (by rw [Cf_one_fst hg hq hpoly (by omega)]) ?_
    refine eq_fderiv_of_hom1 hk1d (fun s v => ?_) p.1
    simp only [hk1def, hC1def]
    rw [Cf_hom hg hq hpoly y _ (by simp) s v 0]
    simp
  obtain ⟨z, hz, hzh, hfh, hform⟩ :=
    iter_form hg hq hpoly n hN y (fderiv ℝ k1 0) hC1form n le_rfl
  set f := fs g q N n hN y with hfdef
  have hfc : ContDiff ℝ ∞ f :=
    contDiff_iterate_dirD e ((contDiff_Cf hg hq y _).fst.comp (contDiff_id.prodMk contDiff_const)) n
  set L := fderiv ℝ f 0 with hL
  have hfL : ∀ v, f v = L v := fun v =>
    eq_fderiv_of_hom1 (hfc.differentiable (by simp) 0) (fun s w => by
      have := hfh s w
      rw [show n + 1 - n = 1 by omega, pow_one] at this
      exact this) v
  have hzh2 : ∀ (s : ℝ) v, z (s • v) = s ^ 2 • z v := fun s v => by
    rw [hzh]; congr 2; omega
  set K := (lieBracket ℝ C1)^[n] (Cf g q N y ⟨n + 2, by omega⟩) with hKdef
  have hKform : K = fun p => (L p.1, z p.1) := by
    rw [hform]
    funext p
    exact Prod.ext (hfL p.1) rfl
  have hKspan : LieSpan (aux g q y) K := by
    have : ∀ j, LieSpan (aux g q y) ((lieBracket ℝ C1)^[j] (Cf g q N y ⟨n + 2, by omega⟩)) := by
      intro j
      induction j with
      | zero => exact lieSpan_Cf y _
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (lieSpan_Cf y _).bracket ih
    exact this n
  have hiter : ∀ j : ℕ, ∃ Ω : (Fin m → ℝ) →L[ℝ] Y,
      (lieBracket ℝ K)^[j] C1 = (fun p => (((-L) ^ j) e, Ω p.1)) ∧
        LieSpan (aux g q y) ((lieBracket ℝ K)^[j] C1) := by
    intro j
    induction j with
    | zero => exact ⟨fderiv ℝ k1 0, by simpa using hC1form, lieSpan_Cf y _⟩
    | succ j ih =>
      obtain ⟨Ω, hΩ, hspan⟩ := ih
      obtain ⟨Ω', hΩ'⟩ := lieBracket_frame L hz hzh2 (((-L) ^ j) e) Ω
      refine ⟨Ω', ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hΩ, hKform, hΩ', pow_succ']
        funext p
        simp
      · rw [Function.iterate_succ_apply']
        exact hKspan.bracket hspan
  choose Ωs hΩs hspans using hiter
  have hK' : Submodule.span ℝ (range fun j : ℕ => ((-L) ^ j) e) = ⊤ := by
    have hfun : (fun j : ℕ => ((-L) ^ j) e) = kvec f e := by
      funext j
      have : kvec f e j = kvec L e j := by
        induction j with
        | zero => rfl
        | succ j ih => rw [kvec, kvec, ih, hfL]
      rw [this, kvec_eq]
    rw [hfun]
    exact hK
  obtain ⟨F, hli, hsp⟩ := exists_fin_linearIndependent fun j : ℕ => ((-L) ^ j) e
  have hsp' := hsp.trans hK'
  let c := Basis.mk hli (by rw [hsp'])
  refine ⟨_, c, fun j' => Ωs (F j'), fun j' => ?_⟩
  have hfr : ConstFrame.frameField c (fun j' => Ωs (F j')) j' = (lieBracket ℝ K)^[F j'] C1 := by
    rw [hΩs (F j')]
    funext p
    simp [ConstFrame.frameField, c]
  rw [hfr]
  exact hspans (F j')

/-! ### Continuity in the slow point -/

theorem contDiff_cs_joint (n : ℕ) (hN : n + 2 ≤ N) :
    ContDiff ℝ ∞ (fun p : Y × (Fin m → ℝ) => cs g q N n hN p.1 p.2) := by
  have e : (fun p : Y × (Fin m → ℝ) => cs g q N n hN p.1 p.2) = fun p =>
      ∑ j : Fin (N + 1), (nodeMatrix N)⁻¹ ⟨n + 2, by omega⟩ j •
        ((((j : ℕ) : ℝ)) • g ((((j : ℕ) : ℝ)) • p.2, p.1)) := by
    funext p
    simp only [cs, Cf, coeffField, interp, aux, auxField, Pf, Finset.sum_apply, Prod.fst_sum,
      Prod.smul_fst, Pi.smul_apply]
  rw [e]
  refine ContDiff.sum fun j _ => ?_
  exact ((hg.comp ((contDiff_snd.const_smul _).prodMk contDiff_fst)).const_smul _).const_smul _

theorem contDiff_iter_joint (n : ℕ) (hN : n + 2 ≤ N) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : Y × (Fin m → ℝ) =>
      (dirD (g (0, p.1)))^[j] (cs g q N n hN p.1) p.2) := by
  induction j with
  | zero => exact contDiff_cs_joint hg hq hpoly n hN
  | succ j ih =>
    have e : (fun p : Y × (Fin m → ℝ) => (dirD (g (0, p.1)))^[j + 1] (cs g q N n hN p.1) p.2)
        = fun p => fderiv ℝ (fun p : Y × (Fin m → ℝ) =>
            (dirD (g (0, p.1)))^[j] (cs g q N n hN p.1) p.2) p (0, g (0, p.1)) := by
      funext p
      rw [Function.iterate_succ_apply']
      exact fderiv_comp_prodMk_left (ih.differentiable (by simp)) p.1 p.2 (g (0, p.1))
    rw [e]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const.prodMk (hg.comp (contDiff_const.prodMk contDiff_fst)))

/-- The Krylov vectors of degree `n + 2` depend continuously on the slow point. -/
theorem continuous_kvec (n : ℕ) (hN : n + 2 ≤ N) (j : ℕ) :
    Continuous fun y : Y => kvec (fs g q N n hN y) (g (0, y)) j := by
  induction j with
  | zero => exact hg.continuous.comp (continuous_const.prodMk continuous_id)
  | succ j ih =>
    simp only [kvec]
    exact ((contDiff_iter_joint hg hq hpoly n hN n).continuous.comp
      (continuous_id.prodMk ih)).neg

/-- The frame condition of degree `n + 2` is open in the slow point. -/
theorem isOpen_kvec (n : ℕ) (hN : n + 2 ≤ N) :
    IsOpen {y : Y | Submodule.span ℝ (range (kvec (fs g q N n hN y) (g (0, y)))) = ⊤} :=
  isOpen_span_top (u := fun y => kvec (fs g q N n hN y) (g (0, y)))
    (continuous_kvec hg hq hpoly n hN)

end coeff

end PolySFrame

end ConservationLaws
