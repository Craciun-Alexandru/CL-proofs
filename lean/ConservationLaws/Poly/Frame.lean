/-
Steps N1 and N2 of the blueprint `polynomial` for the sub-class P1 (the constant frame),
in abstract form.

The frozen system is `A_t(v, η) = (t g(t v, y), q(t v, y))`, `t ∈ ℝ`, on `V × Y` with
`V = ℝ^m`, polynomial in `t` of degree at most `N`. Its coefficient fields `C_k` lie in the Lie
algebra. `C_1(v, η) = (e, Ω₁ v)` with `e = g(0, y)` (`Cf_one_fst`), and
`C_2(v, η) = (L v, k(v))` with `L = D_v g(0, y)` (`Cf_two_fst`) and `k` homogeneous of
degree 2 (`Cf_hom`). The iterated brackets `ad_{C_2}^j C_1` are `((-L)^j e, Ω_j v)`
(`lieBracket_frame`), so if the Krylov vectors `(-L)^j e` span `V`, a basis among them gives a
constant frame for Lemma CF (`exists_frame`).
-/
import ConservationLaws.Poly.TwoScale
import ConservationLaws.Poly.ConstFrame
import ConservationLaws.FieldLemmas

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyFrame

open scoped Topology ContDiff
open Set Module VectorField Filter TwoScale

section lemmas

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- An identity between continuous functions of `s` which holds for `s ≠ 0` holds at `0`. -/
theorem eq_at_zero {f g : ℝ → W} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, s ≠ 0 → f s = g s) : f 0 = g 0 :=
  congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg fun s hs => h s hs) 0

/-- A map homogeneous of degree one and differentiable at `0` is linear. -/
theorem eq_fderiv_of_hom1 {φ : V → W} (hφ : DifferentiableAt ℝ φ 0)
    (hom : ∀ (s : ℝ) v, φ (s • v) = s • φ v) (v : V) : φ v = fderiv ℝ φ 0 v := by
  have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h0 : HasFDerivAt φ (fderiv ℝ φ 0) ((0 : ℝ) • v) := by
    rw [zero_smul]; exact hφ.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => φ (s • v)) (fderiv ℝ φ 0 v) 0 := h0.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun s : ℝ => φ (s • v)) (φ v) 0 := by
    simp_rw [hom]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (φ v)
  exact h2.unique h1

/-- The derivative of a map homogeneous of degree two is homogeneous of degree one. -/
theorem fderiv_hom2 {k : V → W} (hk : ContDiff ℝ ∞ k) (hom : ∀ (s : ℝ) v, k (s • v) = s ^ 2 • k v)
    (c : V) (s : ℝ) (v : V) : fderiv ℝ k (s • v) c = s • fderiv ℝ k v c := by
  have hdk : ∀ w, DifferentiableAt ℝ k w := fun w => hk.differentiable (by simp) w
  have key : ∀ s : ℝ, s ≠ 0 → fderiv ℝ k (s • v) c = s • fderiv ℝ k v c := by
    intro s hs
    have e : (fun w => k (s • w)) = fun w => s ^ 2 • k w := funext (hom s)
    have h1 : HasFDerivAt (fun w => k (s • w)) ((fderiv ℝ k (s • v)).comp (s • ContinuousLinearMap.id ℝ V)) v :=
      (hdk (s • v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul s)
    have h2 : HasFDerivAt (fun w => k (s • w)) (s ^ 2 • fderiv ℝ k v) v := by
      rw [e]; exact (hdk v).hasFDerivAt.const_smul _
    have h3 := congrArg (fun L : V →L[ℝ] W => L c) (h1.unique h2)
    have h3' : s • fderiv ℝ k (s • v) c = s ^ 2 • fderiv ℝ k v c := by simpa using h3
    have : s • (fderiv ℝ k (s • v) c - s • fderiv ℝ k v c) = 0 := by
      rw [smul_sub, h3', smul_smul, ← pow_two, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact absurd h hs
    · exact sub_eq_zero.mp h
  by_cases hs : s = 0
  · subst hs
    have hc1 : Continuous fun s : ℝ => fderiv ℝ k (s • v) c :=
      ((hk.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    exact eq_at_zero hc1 (continuous_id.smul continuous_const) key
  · exact key s hs

/-- A polynomial identity `t G(t) = ∑ t^k a_k` with `G` continuous gives `a_0 = 0` and
`G(t) = ∑ t^{k-1} a_k`. -/
theorem poly_div {N : ℕ} {G : ℝ → W} (hG : Continuous G) {a : Fin (N + 1) → W}
    (h : ∀ t : ℝ, t • G t = ∑ k : Fin (N + 1), t ^ (k : ℕ) • a k) :
    a 0 = 0 ∧ ∀ t, G t = ∑ k : Fin (N + 1), t ^ ((k : ℕ) - 1) • a k := by
  have ha0 : a 0 = 0 := by
    have := h 0
    rw [zero_smul, Finset.sum_eq_single 0 (fun k _ hk => by
      rw [zero_pow (fun e => hk (Fin.ext e)), zero_smul]) (by simp)] at this
    simpa using this.symm
  refine ⟨ha0, ?_⟩
  have key : ∀ t : ℝ, t ≠ 0 → G t = ∑ k : Fin (N + 1), t ^ ((k : ℕ) - 1) • a k := by
    intro t ht
    have e := congrArg (fun w => t⁻¹ • w) (h t)
    simp only [smul_smul, inv_mul_cancel₀ ht, one_smul, Finset.smul_sum] at e
    rw [e]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) = 0
    · have : k = 0 := Fin.ext hk
      subst this
      simp [ha0]
    · congr 1
      rw [inv_mul_eq_iff_eq_mul₀ ht, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  intro t
  by_cases ht : t = 0
  · subst ht
    exact eq_at_zero hG (by fun_prop) key
  · exact key t ht

/-- The value at `0` of `∑ t^{k-1} a_k` is `a_1` when `a_0 = 0`. -/
theorem sum_pow_pred_zero {N : ℕ} (hN : 1 ≤ N) {a : Fin (N + 1) → W} (ha0 : a 0 = 0) :
    ∑ k : Fin (N + 1), (0 : ℝ) ^ ((k : ℕ) - 1) • a k = a ⟨1, by omega⟩ := by
  rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (N + 1)) ⟨1, by omega⟩
    (by intro e; have := congrArg Fin.val e; simp at this)]
  · simp [ha0]
  · intro k _ hk
    have h1 : (k : ℕ) ≠ 0 := fun e => hk.1 (Fin.ext e)
    have h2 : (k : ℕ) ≠ 1 := fun e => hk.2 (Fin.ext e)
    rw [zero_pow (by omega), zero_smul]
  · simp
  · simp

/-- The derivative at `0` of `∑ t^{k-1} a_k` is `a_2`. -/
theorem hasDerivAt_sum_pow_pred {N : ℕ} (hN : 2 ≤ N) (a : Fin (N + 1) → W) :
    HasDerivAt (fun t : ℝ => ∑ k : Fin (N + 1), t ^ ((k : ℕ) - 1) • a k) (a ⟨2, by omega⟩) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (A := fun (k : Fin (N + 1)) (t : ℝ) => t ^ ((k : ℕ) - 1) • a k)
    (fun k _ => (hasDerivAt_pow ((k : ℕ) - 1) (0 : ℝ)).smul_const (a k))
  convert h using 1
  rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (N + 1))]
  · simp
  · intro k _ hk
    have hk' : (k : ℕ) ≠ 2 := fun e => hk (Fin.ext e)
    by_cases h2 : (k : ℕ) ≤ 1
    · have : (k : ℕ) - 1 = 0 := by omega
      simp [this]
    · rw [zero_pow (by omega), mul_zero, zero_smul]
  · simp

/-- **The bracket with a weight-one field** (blueprint, Step N2): if `K(v, η) = (L v, k(v))`
with `k` homogeneous of degree two, and `W(v, η) = (c, Ω v)`, then
`[K, W](v, η) = (-L c, Ω' v)` for a linear `Ω'`. -/
theorem lieBracket_frame {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : V →L[ℝ] V)
    {k : V → Y} (hk : ContDiff ℝ ∞ k) (hom : ∀ (s : ℝ) v, k (s • v) = s ^ 2 • k v) (c : V)
    (Ω : V →L[ℝ] Y) : ∃ Ω' : V →L[ℝ] Y,
      lieBracket ℝ (fun p : V × Y => (L p.1, k p.1)) (fun p => (c, Ω p.1))
        = fun p => (-(L c), Ω' p.1) := by
  have hdk : ∀ w, DifferentiableAt ℝ k w := fun w => hk.differentiable (by simp) w
  set φ : V → Y := fun v => fderiv ℝ k v c with hφ
  have hφd : DifferentiableAt ℝ φ 0 :=
    ((hk.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable one_ne_zero 0
  refine ⟨Ω.comp L - fderiv ℝ φ 0, ?_⟩
  funext p
  have hW : HasFDerivAt (fun p : V × Y => (c, Ω p.1))
      ((0 : V × Y →L[ℝ] V).prod (Ω.comp (ContinuousLinearMap.fst ℝ V Y))) p :=
    (hasFDerivAt_const c p).prodMk (Ω.comp (ContinuousLinearMap.fst ℝ V Y)).hasFDerivAt
  have hK : HasFDerivAt (fun p : V × Y => (L p.1, k p.1))
      ((L.comp (ContinuousLinearMap.fst ℝ V Y)).prod
        ((fderiv ℝ k p.1).comp (ContinuousLinearMap.fst ℝ V Y))) p :=
    (L.comp (ContinuousLinearMap.fst ℝ V Y)).hasFDerivAt.prodMk
      ((hdk p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  rw [lieBracket_eq]
  beta_reduce
  rw [hW.fderiv, hK.fderiv]
  have hlin := eq_fderiv_of_hom1 hφd (fun s v => fderiv_hom2 hk hom c s v) p.1
  refine Prod.ext ?_ ?_
  · simp
  · show Ω (L p.1) - fderiv ℝ k p.1 c = Ω (L p.1) - fderiv ℝ φ 0 p.1
    rw [← hlin]

end lemmas

/-! ### The coefficient fields of the frozen system -/

section coeff

variable {m : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The fast components `P_t(v, y) = t g(t v, y)`. -/
def Pf (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (t : ℝ) (p : (Fin m → ℝ) × Y) : Fin m → ℝ :=
  t • g (t • p.1, p.2)

/-- The slow components `Q_t(v, y) = q(t v, y)`. -/
def Qf (q : (Fin m → ℝ) × Y → Y) (t : ℝ) (p : (Fin m → ℝ) × Y) : Y := q (t • p.1, p.2)

/-- The frozen fields are polynomial in `t` of degree at most `N`. -/
def HPoly (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (q : (Fin m → ℝ) × Y → Y) (N : ℕ) : Prop :=
  ∀ (v : Fin m → ℝ) (y : Y), ∃ c : Fin (N + 1) → (Fin m → ℝ) × Y,
    ∀ t : ℝ, (t • g (t • v, y), q (t • v, y)) = ∑ k : Fin (N + 1), t ^ (k : ℕ) • c k

variable {g : (Fin m → ℝ) × Y → (Fin m → ℝ)} {q : (Fin m → ℝ) × Y → Y} {N : ℕ}

/-- The frozen system at `y`. -/
def aux (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (q : (Fin m → ℝ) × Y → Y) (y : Y) :
    ℝ → (Fin m → ℝ) × Y → (Fin m → ℝ) × Y :=
  auxField (Pf g) (Qf q) y

/-- The coefficient fields `C_k` of the frozen system at `y`. -/
noncomputable def Cf (g : (Fin m → ℝ) × Y → (Fin m → ℝ)) (q : (Fin m → ℝ) × Y → Y) (N : ℕ)
    (y : Y) (k : Fin (N + 1)) : (Fin m → ℝ) × Y → (Fin m → ℝ) × Y :=
  coeffField (aux g q y) N k

theorem Cf_apply {y : Y} {v : Fin m → ℝ} {c : Fin (N + 1) → (Fin m → ℝ) × Y}
    (hc : ∀ t : ℝ, (t • g (t • v, y), q (t • v, y)) = ∑ k : Fin (N + 1), t ^ (k : ℕ) • c k)
    (η : Y) (k : Fin (N + 1)) : Cf g q N y k (v, η) = c k :=
  coeffField_apply_eq (fun t => hc t) k

theorem lieSpan_Cf (y : Y) (k : Fin (N + 1)) : LieSpan (aux g q y) (Cf g q N y k) :=
  lieSpan_coeffField (fun t => LieSpan.gen t) N k

theorem contDiff_Pf (hg : ContDiff ℝ ∞ g) (t : ℝ) : ContDiff ℝ ∞ (Pf g t) := by
  unfold Pf; fun_prop

theorem contDiff_Qf (hq : ContDiff ℝ ∞ q) (t : ℝ) : ContDiff ℝ ∞ (Qf q t) := by
  unfold Qf; fun_prop

theorem contDiff_Cf (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (y : Y) (k : Fin (N + 1)) :
    ContDiff ℝ ∞ (Cf g q N y k) :=
  contDiff_coeffField (fun t => contDiff_auxField (contDiff_Pf hg) (contDiff_Qf hq) y t) N k

variable (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) (hpoly : HPoly g q N)
include hg hq hpoly

theorem Cf_indep (y : Y) (k : Fin (N + 1)) (v : Fin m → ℝ) (η : Y) :
    Cf g q N y k (v, η) = Cf g q N y k (v, 0) := by
  obtain ⟨c, hc⟩ := hpoly v y
  rw [Cf_apply hc, Cf_apply hc]

/-- **Weights of the coefficient fields** (blueprint, Step N1): `C_k` has fast part homogeneous
of degree `k - 1` and slow part homogeneous of degree `k`. -/
theorem Cf_hom (y : Y) (k : Fin (N + 1)) (hk : 1 ≤ (k : ℕ)) (s : ℝ) (v : Fin m → ℝ) (η : Y) :
    Cf g q N y k (s • v, η)
      = (s ^ ((k : ℕ) - 1) • (Cf g q N y k (v, η)).1, s ^ (k : ℕ) • (Cf g q N y k (v, η)).2) := by
  have key : ∀ s : ℝ, s ≠ 0 → Cf g q N y k (s • v, η)
      = (s ^ ((k : ℕ) - 1) • (Cf g q N y k (v, η)).1, s ^ (k : ℕ) • (Cf g q N y k (v, η)).2) := by
    intro s hs
    obtain ⟨c, hc⟩ := hpoly v y
    rw [Cf_apply hc]
    have hc' : ∀ t : ℝ, (t • g (t • s • v, y), q (t • s • v, y)) = ∑ j : Fin (N + 1),
        t ^ (j : ℕ) • ((s ^ (j : ℕ) / s) • (c j).1, s ^ (j : ℕ) • (c j).2) := by
      intro t
      have e := hc (t * s)
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] at e1 e2
      rw [smul_smul]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.smul_fst]
        calc t • g ((t * s) • v, y) = s⁻¹ • ((t * s) • g ((t * s) • v, y)) := by
              rw [smul_smul]; congr 1; field_simp
          _ = _ := by
              rw [e1, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [smul_smul, smul_smul]; congr 1; rw [mul_pow]; field_simp
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_smul]
        rw [e2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
    rw [Cf_apply hc' η k]
    congr 2
    rw [div_eq_iff hs, ← pow_succ, Nat.sub_add_cancel hk]
  by_cases hs : s = 0
  · subst hs
    refine eq_at_zero ((contDiff_Cf hg hq y k).continuous.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const))
      (((continuous_pow _).smul continuous_const).prodMk ((continuous_pow _).smul continuous_const))
      key
  · exact key s hs

/-- **`C_1` has the constant fast part `e = g(0, y)`.** -/
theorem Cf_one_fst (hN : 1 ≤ N) (y : Y) (v : Fin m → ℝ) (η : Y) :
    (Cf g q N y ⟨1, by omega⟩ (v, η)).1 = g (0, y) := by
  obtain ⟨c, hc⟩ := hpoly v y
  rw [Cf_apply hc]
  have hG : Continuous fun t : ℝ => g (t • v, y) :=
    hg.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  obtain ⟨h0, hG'⟩ := poly_div (a := fun k => (c k).1) hG fun t => by
    have := congrArg Prod.fst (hc t)
    simpa [Prod.fst_sum] using this
  have := hG' 0
  rw [sum_pow_pred_zero hN h0, zero_smul] at this
  exact this.symm

/-- **`C_2` has the linear fast part `L v`, `L = D_v g(0, y)`.** -/
theorem Cf_two_fst (hN : 2 ≤ N) (y : Y) (v : Fin m → ℝ) (η : Y) :
    (Cf g q N y ⟨2, by omega⟩ (v, η)).1 = fderiv ℝ (fun w => g (w, y)) 0 v := by
  obtain ⟨c, hc⟩ := hpoly v y
  rw [Cf_apply hc]
  have hG : Continuous fun t : ℝ => g (t • v, y) :=
    hg.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
  obtain ⟨h0, hG'⟩ := poly_div (a := fun k => (c k).1) hG fun t => by
    have := congrArg Prod.fst (hc t)
    simpa [Prod.fst_sum] using this
  have hd1 : HasDerivAt (fun t : ℝ => g (t • v, y)) (c ⟨2, by omega⟩).1 0 := by
    have := hasDerivAt_sum_pow_pred hN (fun k => (c k).1)
    exact this.congr_of_eventuallyEq (Eventually.of_forall hG')
  have hgy : DifferentiableAt ℝ (fun w => g (w, y)) 0 :=
    (hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
  have hd2 : HasDerivAt (fun t : ℝ => g (t • v, y)) (fderiv ℝ (fun w => g (w, y)) 0 v) 0 := by
    have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h0 : HasFDerivAt (fun w => g (w, y)) (fderiv ℝ (fun w => g (w, y)) 0) ((0 : ℝ) • v) := by
      rw [zero_smul]; exact hgy.hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  exact hd1.unique hd2

/-- **The constant frame** (blueprint, Step N2 with `s = 2`): if the Krylov vectors
`(-L)^j e` (`e = g(0, y)`, `L = D_v g(0, y)`) span `ℝ^m`, the Lie algebra of the frozen system
at `y` contains fields `(c_j, Ω_j v)` with `(c_j)` a basis. -/
theorem exists_frame (hN : 2 ≤ N) (y : Y)
    (hK : Submodule.span ℝ (range fun j : ℕ =>
      ((-fderiv ℝ (fun w => g (w, y)) 0) ^ j) (g (0, y))) = ⊤) :
    ∃ (n : ℕ) (c : Basis (Fin n) ℝ (Fin m → ℝ)) (Ω : Fin n → (Fin m → ℝ) →L[ℝ] Y),
      ∀ j, LieSpan (aux g q y) (ConstFrame.frameField c Ω j) := by
  classical
  set L := fderiv ℝ (fun w => g (w, y)) 0 with hL
  set e := g (0, y) with he
  set K := Cf g q N y ⟨2, by omega⟩ with hKdef
  set C1 := Cf g q N y ⟨1, by omega⟩ with hC1def
  set k : (Fin m → ℝ) → Y := fun v => (K (v, 0)).2 with hkdef
  have hkc : ContDiff ℝ ∞ k := (contDiff_Cf hg hq y _).snd.comp (contDiff_id.prodMk contDiff_const)
  have hkhom : ∀ (s : ℝ) v, k (s • v) = s ^ 2 • k v := fun s v => by
    simp only [hkdef, hKdef]
    rw [Cf_hom hg hq hpoly y _ (by simp) s v 0]
  have hKform : K = fun p => (L p.1, k p.1) := by
    funext p
    rw [hKdef, Cf_indep hg hq hpoly y _ p.1 p.2]
    exact Prod.ext (by rw [Cf_two_fst hg hq hpoly hN]) rfl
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
  -- the iterated brackets
  have hiter : ∀ j : ℕ, ∃ Ω : (Fin m → ℝ) →L[ℝ] Y,
      (lieBracket ℝ K)^[j] C1 = (fun p => (((-L) ^ j) e, Ω p.1)) ∧
        LieSpan (aux g q y) ((lieBracket ℝ K)^[j] C1) := by
    intro j
    induction j with
    | zero => exact ⟨fderiv ℝ k1 0, by simpa using hC1form, lieSpan_Cf y _⟩
    | succ j ih =>
      obtain ⟨Ω, hΩ, hspan⟩ := ih
      obtain ⟨Ω', hΩ'⟩ := lieBracket_frame L hkc hkhom (((-L) ^ j) e) Ω
      refine ⟨Ω', ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hΩ, hKform, hΩ', pow_succ']
        funext p
        simp
      · rw [Function.iterate_succ_apply']
        exact (lieSpan_Cf y _).bracket hspan
  choose Ωs hΩs hspans using hiter
  -- a basis among the Krylov vectors
  obtain ⟨F, hli, hsp⟩ := exists_fin_linearIndependent fun j : ℕ => ((-L) ^ j) e
  have hsp' := hsp.trans hK
  let c := Basis.mk hli (by rw [hsp'])
  refine ⟨_, c, fun j' => Ωs (F j'), fun j' => ?_⟩
  have hfr : ConstFrame.frameField c (fun j' => Ωs (F j')) j' = (lieBracket ℝ K)^[F j'] C1 := by
    rw [hΩs (F j')]
    funext p
    simp [ConstFrame.frameField, c]
  rw [hfr]
  exact hspans (F j')

end coeff

end PolyFrame

end ConservationLaws
