/-
WP-P of the blueprint `polynomial-heavy` §11.2 (Steps N3–N4 of the blueprint `polynomial` for the
exceptional activation, §4.3): **the vertical space contains the lifted tail gradients.**

Abstract setting (it covers the network with biases in every layer, the mixed pattern MIX with
a bias-free tail, and the metric multipliers `b_*`, `d_*`). Fast space `V = ℝ^m` (first slopes),
slow space `Y = ℝ^m × Θ` (first biases `b`, tail parameters `ϑ`), a tail `G(A; ϑ)` with partial
derivatives `G_i(A; ϑ)` and parameter gradient `∇_ϑ G(A; ϑ)`, and
`g(v, y)_i = b_* σ'(v_i + b_i) G_i(A; ϑ)`,
`q(v, y) = ((d_* σ'(v_i + b_i) G_i(A; ϑ))_i, ∇_ϑ G(A; ϑ))`, `A = σ(v + b)`.
If the Lie algebra of the frozen system at `y` contains a constant frame (Step N2), the tail
satisfies the nondegeneracy conditions of Lemma R, `σ = a X^n + c` and all `b_i ≠ 0`, then for
every `A` the lifted tail gradient
`T_A(y) = ((n d_* (A_i − c) G_i(A; ϑ) / b_i)_i, ∇_ϑ G(A; ϑ))` lies in the vertical space
`E(0, y)` (`lifted_mem_vertSp`). Proof: Lemma CF (`ConstFrame.exists_symm`) gives the
identity (8') for every covector `λ ⊥ E(0, y)`; Lemma R-exc (`Reading.reading_exc`) reads it;
then `λ(T_A) = 0`, and the double annihilator concludes.
-/
import ConservationLaws.Poly.ReadingExc
import ConservationLaws.Poly.Read

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PipelineExc

open PolyFrame Finset Module Polynomial Reading
open scoped Matrix

variable {m : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]

/-- A covector on `ℝ^m × Θ`, split into coordinates. -/
theorem lam_split' (lam : (Fin m → ℝ) × Θ →L[ℝ] ℝ) (a : Fin m → ℝ) (η : Θ) :
    lam (a, η) = ∑ i, a i * lam (Pi.single i 1, 0) + lam (0, η) := by
  have e : ((a, η) : (Fin m → ℝ) × Θ) = (a, 0) + (0, η) := by simp
  rw [e, map_add]
  congr 1
  have := LinearMap.pi_apply_eq_sum_univ
    ((lam : (Fin m → ℝ) × Θ →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ (Fin m → ℝ) Θ)) a
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, ContinuousLinearMap.coe_coe] at this
  rw [this]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : (fun k : Fin m => if r = k then (1 : ℝ) else 0) = Pi.single r 1 := by
    funext k; simp [Pi.single_apply, eq_comm]
  rw [e1, smul_eq_mul]

theorem good_aux' {g : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) → (Fin m → ℝ)}
    {q : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) → (Fin m → ℝ) × Θ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hq : AnalyticOnNhd ℝ q Set.univ) (y : (Fin m → ℝ) × Θ)
    (t : ℝ) : ConstFrame.Good (aux g q y t) := by
  refine ⟨fun p _ => ?_, fun p q' => rfl⟩
  have hl : AnalyticAt ℝ (fun p : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) => (t • p.1, y)) p :=
    ((analyticAt_fst.const_smul (c := t))).prod analyticAt_const
  exact ((hg _ (Set.mem_univ _)).comp hl |>.const_smul (c := t)).prod
    ((hq _ (Set.mem_univ _)).comp hl)

/-- The lifted tail gradient `T_A(y)`. -/
noncomputable def liftedTail (n : ℕ) (c ds : ℝ) (Gi : Fin m → (Fin m → ℝ) → Θ → ℝ)
    (gradG : (Fin m → ℝ) → Θ → Θ) (A : Fin m → ℝ) (y : (Fin m → ℝ) × Θ) : (Fin m → ℝ) × Θ :=
  (fun i => (n : ℝ) * ds * (A i - c) * Gi i A y.2 / y.1 i, gradG A y.2)

variable (σ : ℝ[X]) (bs ds : ℝ) (Gi : Fin m → (Fin m → ℝ) → Θ → ℝ) (gradG : (Fin m → ℝ) → Θ → Θ)
  {g : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) → (Fin m → ℝ)}
  {q : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) → (Fin m → ℝ) × Θ}

/-- The form of the frozen fields: `g(v, y)_i = b_* σ'(v_i + b_i) G_i(A)`,
`q(v, y) = ((d_* σ'(v_i + b_i) G_i(A))_i, ∇_ϑ G(A))`, `A = σ(v + b)`. -/
def FieldForm (g : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) × ((Fin m → ℝ) × Θ) → (Fin m → ℝ) × Θ) : Prop :=
  (∀ v y, g (v, y) = fun i => bs * (derivative σ).eval (v i + y.1 i) * Gi i (Sv σ y.1 v) y.2) ∧
  ∀ v y, q (v, y) = (fun i => ds * (derivative σ).eval (v i + y.1 i) * Gi i (Sv σ y.1 v) y.2,
    gradG (Sv σ y.1 v) y.2)

/-- **The lifted tail gradients lie in the vertical space** (blueprint `polynomial-heavy`
§4.3, "The vertical space contains the lifted tail gradients"; paper: Section `an-bias`,
"Biased case with c ≠ 0" and "Mixed bias pattern"). Let `σ = a X^n + c`, `a ≠ 0`, `n ≥ 2`, and
let the frozen fields have the form `FieldForm` with multipliers `b_*, d_* ≠ 0`. At a slow point
`y = (b, ϑ)` with all `b_i ≠ 0`, a constant frame in the frozen Lie algebra, the tail functions
`G_i(·; ϑ)` and `λ(∇_ϑ G(·; ϑ))` separately polynomial, and the nondegeneracy conditions of
Lemma R, every lifted tail gradient `T_A(y)` lies in `E(0, y)`. -/
theorem lifted_mem_vertSp (hm : 0 < m) {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hn2 : 2 ≤ n)
    (hσ : σ = C a * X ^ n + C c) (hbs : bs ≠ 0) (hds : ds ≠ 0)
    (hform : FieldForm σ bs ds Gi gradG g q)
    (hga : AnalyticOnNhd ℝ g Set.univ) (hqa : AnalyticOnNhd ℝ q Set.univ)
    (y : (Fin m → ℝ) × Θ) (hb : ∀ i, y.1 i ≠ 0)
    (hframe : ∃ (r : ℕ) (cb : Basis (Fin r) ℝ (Fin m → ℝ))
      (Ω : Fin r → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) × Θ),
      ∀ j, LieSpan (aux g q y) (ConstFrame.frameField cb Ω j))
    (hGsep : ∀ i, SepPoly fun A => Gi i A y.2)
    (hRsep : ∀ ℓ : Θ →L[ℝ] ℝ, SepPoly fun A => ℓ (gradG A y.2))
    (hGne : ∀ i, ∃ A, Gi i A y.2 ≠ 0)
    (hGne2 : n = 2 → ∀ i k, i ≠ k → ∃ A, Gi i A y.2 + Gi k A y.2 ≠ 0) (A : Fin m → ℝ) :
    liftedTail n c ds Gi gradG A y ∈ TwoScale.vertSp (Pf g) (Qf q) 0 y := by
  classical
  by_contra hx
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set lam := LinearMap.toContinuousLinearMap f with hlamdef
  have hlam : ∀ η ∈ TwoScale.vertSp (Pf g) (Qf q) 0 y, lam η = 0 := fun η hη => by
    have : f η ∈ (TwoScale.vertSp (Pf g) (Qf q) 0 y).map f := Submodule.mem_map_of_mem hη
    rw [hf] at this
    rw [hlamdef]
    simpa using this
  apply hfx
  show lam (liftedTail n c ds Gi gradG A y) = 0
  obtain ⟨r, cb, Ω, hC⟩ := hframe
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin r) := cb.index_nonempty
  subst hσ
  obtain ⟨B, hBs, hB⟩ := ConstFrame.exists_symm cb Ω (fun t => good_aux' hga hqa y t) hC 0 lam hlam
  have h1 : ∀ v, B v (g (v, y)) + lam (q (v, y)) = 0 := fun v => by
    simpa [aux, TwoScale.auxField, Pf, Qf] using hB 1 v
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => B (Pi.single j 1) (Pi.single i 1)
    with hM
  set M' := bs • M with hM'
  set β : Fin m → ℝ := fun i => ds * lam (Pi.single i 1, 0) with hβdef
  set Gf : Fin m → (Fin m → ℝ) → ℝ := fun i A => Gi i A y.2 with hGf
  set R : (Fin m → ℝ) → ℝ := fun A => lam (0, gradG A y.2) with hRdef
  have hid : Ident (C a * X ^ n + C c) y.1 β M' Gf R := by
    intro z
    have h := h1 z
    rw [hform.1, hform.2, lam_split', PolyRead.bilin_eq] at h
    rw [← h]
    simp only [hM', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hβdef, hGf, hRdef]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsymm : ∀ i k, M' i k = M' k i := fun i k => by simp [hM', hM, hBs]
  have hRs : SepPoly R := hRsep (lam.comp (ContinuousLinearMap.inr ℝ (Fin m → ℝ) Θ))
  obtain ⟨-, hβ, hR⟩ := reading_exc ha hn2 hGsep hRs hid hsymm hGne hGne2
  have hterm : ∀ i, (n : ℝ) * ds * (A i - c) * Gi i A y.2 / y.1 i * lam (Pi.single i 1, 0)
      = (n : ℝ) * M' i i * (A i - c) * Gf i A := by
    intro i
    have hβi := hβ i
    simp only [hβdef] at hβi
    rw [div_mul_eq_mul_div, div_eq_iff (hb i)]
    simp only [hGf]
    linear_combination ((n : ℝ) * (A i - c) * Gi i A y.2) * hβi
  rw [liftedTail, lam_split', Finset.sum_congr rfl fun i _ => hterm i]
  have := hR A
  simp only [hRdef] at this ⊢
  linarith

/-! ### The same with the biases indexed by a type `ι ≃ Fin m`

The network with biases indexes its first biases by `FB d True = {i : Fin m // True}`; the
statement below allows any index type `ι` with an equivalence `e : ι ≃ Fin m`. -/

section general

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin m)

theorem lam_split_ι (lam : (ι → ℝ) × Θ →L[ℝ] ℝ) (a : ι → ℝ) (η : Θ) :
    lam (a, η) = ∑ r, a r * lam (Pi.single r 1, 0) + lam (0, η) := by
  have e' : ((a, η) : (ι → ℝ) × Θ) = (a, 0) + (0, η) := by simp
  rw [e', map_add]
  congr 1
  have := LinearMap.pi_apply_eq_sum_univ
    ((lam : (ι → ℝ) × Θ →ₗ[ℝ] ℝ).comp (LinearMap.inl ℝ (ι → ℝ) Θ)) a
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, ContinuousLinearMap.coe_coe] at this
  rw [this]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 : (fun k : ι => if r = k then (1 : ℝ) else 0) = Pi.single r 1 := by
    funext k; simp [Pi.single_apply, eq_comm]
  rw [e1, smul_eq_mul]

theorem good_aux_ι {g : (Fin m → ℝ) × ((ι → ℝ) × Θ) → (Fin m → ℝ)}
    {q : (Fin m → ℝ) × ((ι → ℝ) × Θ) → (ι → ℝ) × Θ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hq : AnalyticOnNhd ℝ q Set.univ) (y : (ι → ℝ) × Θ)
    (t : ℝ) : ConstFrame.Good (aux g q y t) := by
  refine ⟨fun p _ => ?_, fun p q' => rfl⟩
  have hl : AnalyticAt ℝ (fun p : (Fin m → ℝ) × ((ι → ℝ) × Θ) => (t • p.1, y)) p :=
    ((analyticAt_fst.const_smul (c := t))).prod analyticAt_const
  exact ((hg _ (Set.mem_univ _)).comp hl |>.const_smul (c := t)).prod
    ((hq _ (Set.mem_univ _)).comp hl)

/-- The first biases as a vector on `Fin m`. -/
def bv (b : ι → ℝ) : Fin m → ℝ := fun i => b (e.symm i)

/-- The lifted tail gradient `T_A(y)`, biases indexed by `ι`. -/
noncomputable def liftedTailι (n : ℕ) (c ds : ℝ) (Gi : Fin m → (Fin m → ℝ) → Θ → ℝ)
    (gradG : (Fin m → ℝ) → Θ → Θ) (A : Fin m → ℝ) (y : (ι → ℝ) × Θ) : (ι → ℝ) × Θ :=
  (fun r => (n : ℝ) * ds * (A (e r) - c) * Gi (e r) A y.2 / y.1 r, gradG A y.2)

/-- The form of the frozen fields, biases indexed by `ι`. -/
def FieldFormι (g : (Fin m → ℝ) × ((ι → ℝ) × Θ) → (Fin m → ℝ))
    (q : (Fin m → ℝ) × ((ι → ℝ) × Θ) → (ι → ℝ) × Θ) : Prop :=
  (∀ v y, g (v, y) = fun i => bs * (derivative σ).eval (v i + bv e y.1 i)
      * Gi i (Sv σ (bv e y.1) v) y.2) ∧
  ∀ v y, q (v, y) = (fun r => ds * (derivative σ).eval (v (e r) + y.1 r)
      * Gi (e r) (Sv σ (bv e y.1) v) y.2, gradG (Sv σ (bv e y.1) v) y.2)

/-- **`lifted_mem_vertSp` with the biases indexed by `ι ≃ Fin m`.** -/
theorem lifted_mem_vertSp_ι (hm : 0 < m) {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hn2 : 2 ≤ n)
    (hσ : σ = C a * X ^ n + C c) (hbs : bs ≠ 0) (hds : ds ≠ 0)
    {g : (Fin m → ℝ) × ((ι → ℝ) × Θ) → (Fin m → ℝ)}
    {q : (Fin m → ℝ) × ((ι → ℝ) × Θ) → (ι → ℝ) × Θ}
    (hform : FieldFormι σ bs ds Gi gradG e g q)
    (hga : AnalyticOnNhd ℝ g Set.univ) (hqa : AnalyticOnNhd ℝ q Set.univ)
    (y : (ι → ℝ) × Θ) (hb : ∀ r, y.1 r ≠ 0)
    (hframe : ∃ (r : ℕ) (cb : Basis (Fin r) ℝ (Fin m → ℝ))
      (Ω : Fin r → (Fin m → ℝ) →L[ℝ] (ι → ℝ) × Θ),
      ∀ j, LieSpan (aux g q y) (ConstFrame.frameField cb Ω j))
    (hGsep : ∀ i, SepPoly fun A => Gi i A y.2)
    (hRsep : ∀ ℓ : Θ →L[ℝ] ℝ, SepPoly fun A => ℓ (gradG A y.2))
    (hGne : ∀ i, ∃ A, Gi i A y.2 ≠ 0)
    (hGne2 : n = 2 → ∀ i k, i ≠ k → ∃ A, Gi i A y.2 + Gi k A y.2 ≠ 0) (A : Fin m → ℝ) :
    liftedTailι e n c ds Gi gradG A y ∈ TwoScale.vertSp (Pf g) (Qf q) 0 y := by
  classical
  by_contra hx
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set lam := LinearMap.toContinuousLinearMap f with hlamdef
  have hlam : ∀ η ∈ TwoScale.vertSp (Pf g) (Qf q) 0 y, lam η = 0 := fun η hη => by
    have : f η ∈ (TwoScale.vertSp (Pf g) (Qf q) 0 y).map f := Submodule.mem_map_of_mem hη
    rw [hf] at this
    rw [hlamdef]
    simpa using this
  apply hfx
  show lam (liftedTailι e n c ds Gi gradG A y) = 0
  obtain ⟨r, cb, Ω, hC⟩ := hframe
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin r) := cb.index_nonempty
  subst hσ
  obtain ⟨B, hBs, hB⟩ := ConstFrame.exists_symm cb Ω (fun t => good_aux_ι hga hqa y t) hC 0 lam hlam
  have h1 : ∀ v, B v (g (v, y)) + lam (q (v, y)) = 0 := fun v => by
    simpa [aux, TwoScale.auxField, Pf, Qf] using hB 1 v
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => B (Pi.single j 1) (Pi.single i 1)
    with hM
  set M' := bs • M with hM'
  set β : Fin m → ℝ := fun i => ds * lam (Pi.single (e.symm i) 1, 0) with hβdef
  set Gf : Fin m → (Fin m → ℝ) → ℝ := fun i A => Gi i A y.2 with hGf
  set R : (Fin m → ℝ) → ℝ := fun A => lam (0, gradG A y.2) with hRdef
  have hid : Ident (C a * X ^ n + C c) (bv e y.1) β M' Gf R := by
    intro z
    have h := h1 z
    rw [hform.1, hform.2, lam_split_ι, PolyRead.bilin_eq] at h
    rw [← h]
    simp only [hM', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hβdef, hGf, hRdef]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← add_assoc]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun r' _ => ?_
      simp only [Equiv.symm_apply_apply, bv]
      ring
  have hsymm : ∀ i k, M' i k = M' k i := fun i k => by simp [hM', hM, hBs]
  have hRs : SepPoly R := hRsep (lam.comp (ContinuousLinearMap.inr ℝ (ι → ℝ) Θ))
  obtain ⟨-, hβ, hR⟩ := reading_exc ha hn2 hGsep hRs hid hsymm hGne hGne2
  have hterm : ∀ r', (n : ℝ) * ds * (A (e r') - c) * Gi (e r') A y.2 / y.1 r'
      * lam (Pi.single r' 1, 0) = (n : ℝ) * M' (e r') (e r') * (A (e r') - c) * Gf (e r') A := by
    intro r'
    have hβi := hβ (e r')
    simp only [hβdef, bv, Equiv.symm_apply_apply] at hβi
    rw [div_mul_eq_mul_div, div_eq_iff (hb r')]
    simp only [hGf]
    linear_combination ((n : ℝ) * (A (e r') - c) * Gi (e r') A y.2) * hβi
  rw [liftedTailι, lam_split_ι, Finset.sum_congr rfl fun r' _ => hterm r']
  rw [e.sum_comp (fun i => (n : ℝ) * M' i i * (A i - c) * Gf i A)]
  have := hR A
  simp only [hRdef] at this ⊢
  linarith

end general

end PipelineExc

end ConservationLaws
