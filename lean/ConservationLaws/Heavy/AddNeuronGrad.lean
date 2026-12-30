/-
The column model at a fixed value of `t`: explicit gradient, `T_t`, and the lift systems as
families indexed by `t`.

Blueprint `polynomial-heavy`, §5.1 (the model `M_h(m, d)`) and §6.5
(preparation: the fields of the new model are computed at fixed `t` with the chain rule).

For the column model `M` (`Z = d U + Σᵢ Wᵢ (c + vᵢ^n t)`, `f = F(Z; y)`):
* `Zv t x a` is the value of `Z_a` at `θ = x`;
* `J t x Λ b` is `(∂_b F)(Z + Λ; y)` (the shift `Λ` is the extra term of §6.5);
* `grad t x Λ` is the gradient formula of `f` with `J` at `Z + Λ`; at `Λ = 0` it is the field
  `∇_θ f` at fixed `t` (`polyEval_atField`);
* `eval_Tt_eval`: `T_t(L) = t Σ_a J_a L_a`.
Then the coefficient systems of `(11-lift)` and `(12-lift)[e]` are replaced by the families
indexed by `t ∈ ℝ` with the same `lieDim` (`lieDim_R11sys`, `lieDim_R12sys`), via
`lieDim_tsum_eq` (Vandermonde).
-/
import ConservationLaws.Heavy.TFields
import ConservationLaws.ForMathlib.MvChain

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial Finset

/-- `eval x (aeval S P) = eval (eval x ∘ S) P`. -/
theorem eval_aeval_eq {σ τ : Type*} (x : τ → ℝ) (S : σ → MvPolynomial τ ℝ)
    (P : MvPolynomial σ ℝ) : eval x (aeval S P) = eval (fun b => eval x (S b)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- `∂ (rename f P) = rename f (∂ P)` at a variable `f i`, for injective `f`. -/
theorem pderiv_rename_of_injective {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] {f : σ → τ}
    (hf : Function.Injective f) (i : σ) (P : MvPolynomial σ ℝ) :
    pderiv (f i) (rename f P) = rename f (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add]
    by_cases h : i = j
    · subst h; simp
    · have : f i ≠ f j := fun e => h (hf e)
      simp [Ne.symm h, Ne.symm this]

namespace Core

variable {m d₂ : ℕ} {Q : Type} (M : Core m d₂ Q)

/-- `G(Z(t); y)` at a real value of `t`. -/
theorem subst_eval (G : MvPolynomial (Fin d₂ ⊕ Q) ℝ) (t : ℝ) :
    (M.subst G).eval (C t) =
      aeval (Sum.elim (fun a => (M.Zt a).eval (C t)) fun q => X (iq q)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [subst, Polynomial.eval_C, algebraMap_eq]
  | add p q hp hq => simp [subst] at hp hq ⊢; simp [hp, hq]
  | mul_X p j hp =>
    simp only [subst, map_mul, aeval_X, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases j <;> simp

theorem Zt_eval (a : Fin d₂) (t : ℝ) :
    (M.Zt a).eval (C t) = rename iq (M.off a) +
      ∑ i, X (iW i a) * (C M.c + X (iv i) ^ M.n * C t) := by
  simp [Zt, Polynomial.eval_finsetSum, mul_comm]

end Core

namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (M : ColModel m d₂ Y)

local notation "Ix" => Idx m d₂ (Fin d₂ ⊕ Y)

/-- The value of the preactivation `Z_a = d U_a + Σᵢ W_{i,a} (c + vᵢ^n t)` at `θ = x`. -/
def Zv (t : ℝ) (x : Ix → ℝ) (a : Fin d₂) : ℝ :=
  M.d * x (iU a) + ∑ i, x (iW i a) * (M.c + x (iv i) ^ M.n * t)

/-- `J_b = (∂_b F)(Z + Λ; y)` at `θ = x` (`b ∈ Fin d₂ ⊕ Y`). -/
noncomputable def J (t : ℝ) (x : Ix → ℝ) (Λ : Fin d₂ → ℝ) (b : Fin d₂ ⊕ Y) : ℝ :=
  eval (Sum.elim (fun a => M.Zv t x a + Λ a) fun y => x (iy y)) (pderiv b M.F)

/-- The gradient formula of `f = F(Z; y)`, with `J` taken at `Z + Λ`. -/
noncomputable def grad (t : ℝ) (x : Ix → ℝ) (Λ : Fin d₂ → ℝ) : Ix → ℝ
  | Sum.inl i => ∑ a, M.J t x Λ (Sum.inl a) * (M.n * x (iv i) ^ (M.n - 1) * t * x (iW i a))
  | Sum.inr (Sum.inl (i, a)) => M.J t x Λ (Sum.inl a) * (M.c + x (iv i) ^ M.n * t)
  | Sum.inr (Sum.inr (Sum.inl a)) => M.J t x Λ (Sum.inl a) * M.d
  | Sum.inr (Sum.inr (Sum.inr y)) => M.J t x Λ (Sum.inr y)

/-- The substitution `Z ↦ Z(t)`, `y ↦ y` at a real `t`. -/
noncomputable def S (t : ℝ) : Fin d₂ ⊕ Y → MvPolynomial Ix ℝ :=
  Sum.elim (fun a => (M.core.Zt a).eval (C t)) fun y => X (iy y)

theorem output_eval (t : ℝ) :
    (M.core.subst M.core.F).eval (C t) = aeval (M.S t) M.F := by
  rw [Core.subst_eval]
  simp only [core, aeval_rename]
  congr 2
  funext b
  cases b <;> rfl

theorem eval_S (t : ℝ) (x : Ix → ℝ) :
    (fun b => eval x (M.S t b)) = Sum.elim (fun a => M.Zv t x a + 0) fun y => x (iy y) := by
  funext b
  cases b with
  | inl a =>
    simp [S, Core.Zt_eval, core, Zv, iU, iq]
  | inr y => simp [S]

section deriv

variable (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ)

theorem eval_pderiv_S_v (k : Fin m) (a : Fin d₂) :
    eval x (pderiv (Sum.inl k) (M.S t (Sum.inl a))) =
      M.n * x (iv k) ^ (M.n - 1) * t * x (iW k a) := by
  simp [S, Core.Zt_eval, core, iv, iW, iq, Derivation.leibniz, Derivation.leibniz_pow,
    Pi.single_apply]
  ring

theorem eval_pderiv_S_W (k : Fin m) (a' a : Fin d₂) :
    eval x (pderiv (Sum.inr (Sum.inl (k, a'))) (M.S t (Sum.inl a))) =
      if a' = a then M.c + x (iv k) ^ M.n * t else 0 := by
  simp [S, Core.Zt_eval, core, iv, iW, iq, Derivation.leibniz, Derivation.leibniz_pow,
    Pi.single_apply]
  by_cases h : a' = a
  · subst h; simp [apply_ite (eval x)]
  · simp [Ne.symm h, h]

theorem eval_pderiv_S_U (a' a : Fin d₂) :
    eval x (pderiv (Sum.inr (Sum.inr (Sum.inl a'))) (M.S t (Sum.inl a))) =
      if a' = a then M.d else 0 := by
  simp [S, Core.Zt_eval, core, iv, iW, iq, Derivation.leibniz, Derivation.leibniz_pow,
    Pi.single_apply]
  by_cases h : a' = a
  · subst h; simp
  · simp [Ne.symm h, h]

theorem eval_pderiv_S_y (y : Y) (a : Fin d₂) :
    eval x (pderiv (Sum.inr (Sum.inr (Sum.inr y))) (M.S t (Sum.inl a))) = 0 := by
  simp [S, Core.Zt_eval, core, iv, iW, iq, Derivation.leibniz, Derivation.leibniz_pow]

theorem eval_pderiv_S_inr (i : Ix) (y : Y) :
    eval x (pderiv i (M.S t (Sum.inr y))) = if i = iy y then 1 else 0 := by
  simp [S, Pi.single_apply, eq_comm]

/-- **The field at fixed `t`** is the gradient formula with `J` at `Z` (chain rule). -/
theorem polyEval_atField :
    polyEval (atField (M.core.subst M.core.F) t) x = M.grad t x 0 := by
  funext i
  simp only [polyEval, atField]
  rw [output_eval, pderiv_aeval, map_sum]
  simp only [map_mul, eval_aeval_eq, eval_S, Fintype.sum_sum_type]
  rcases i with k | ⟨k, a'⟩ | a' | y
  · simp [grad, J, eval_pderiv_S_v, eval_pderiv_S_inr, iy, iq]
  · simp [grad, J, eval_pderiv_S_W, eval_pderiv_S_inr, iy, iq]
  · simp [grad, J, eval_pderiv_S_U, eval_pderiv_S_inr, iy, iq]
  · simp [grad, J, eval_pderiv_S_y, eval_pderiv_S_inr, iy, iq]

theorem subst_pderiv_eval (a : Fin d₂) :
    (M.core.subst (pderiv (Sum.inl a) M.core.F)).eval (C t) =
      aeval (M.S t) (pderiv (Sum.inl a) M.F) := by
  rw [Core.subst_eval]
  have : pderiv (Sum.inl a) M.core.F =
      rename (Sum.map id Sum.inr) (pderiv (Sum.inl a) M.F) := by
    rw [core]
    exact pderiv_rename_of_injective (Sum.map_injective.2 ⟨Function.injective_id,
      Sum.inr_injective⟩) (Sum.inl a) M.F
  rw [this, aeval_rename]
  congr 2
  funext b
  cases b <;> rfl

/-- **`T_t(L) = t Σ_a J_a L_a`** at fixed `t`. -/
theorem eval_Tt_eval (L : Fin d₂ → MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ) :
    eval x ((M.core.Tt ℝ L).eval (C t)) = t * ∑ a, M.J t x 0 (Sum.inl a) * eval x (L a) := by
  have hid : MvPolynomial.map (σ := Idx m d₂ (Fin d₂ ⊕ Y)) (algebraMap ℝ ℝ) = RingHom.id _ := by
    ext <;> simp
  simp only [Core.Tt, hid, Polynomial.map_id,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_C,
    subst_pderiv_eval, map_mul, map_sum, eval_C, eval_aeval_eq, eval_S]
  simp [J]

end deriv

end ColModel

theorem eval_eval_C_eq_sum {σ : Type*} (P : Polynomial (MvPolynomial σ ℝ)) {N : ℕ}
    (hN : P.natDegree < N + 1) (x : σ → ℝ) (t : ℝ) :
    eval x (P.eval (C t)) = ∑ j ∈ range (N + 1), t ^ j * eval x (P.coeff j) := by
  rw [Polynomial.eval_eq_sum_range' hN, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [mul_comm]

theorem eval_pderiv_eval_C_eq_sum {σ : Type*} [DecidableEq σ] (P : Polynomial (MvPolynomial σ ℝ))
    {N : ℕ} (hN : P.natDegree < N + 1) (x : σ → ℝ) (t : ℝ) (i : σ) :
    eval x (pderiv i (P.eval (C t))) =
      ∑ j ∈ range (N + 1), t ^ j * eval x (pderiv i (P.coeff j)) := by
  rw [Polynomial.eval_eq_sum_range' hN, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← C_pow, Derivation.leibniz]
  simp [mul_comm]

namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (M : ColModel m d₂ Y)

/-- The vertical part of the `(11-lift)` system at fixed `t`: `T_t(U)` at `none`, `T_t(e_a)`
at `some a`. -/
noncomputable def T11 (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) : Option (Fin d₂) → ℝ
  | none => t * ∑ a, M.J t x 0 (Sum.inl a) * x (iU a)
  | some a => t * M.J t x 0 (Sum.inl a)

/-- The `(11-lift)` system as a family indexed by `t ∈ ℝ`. -/
noncomputable def sys11 (t : ℝ) :
    (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) →
      (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ) :=
  fun P => (M.grad t P.1 0, M.T11 t P.1)

/-- A common degree bound for the output and the `T_t(L)` used by the lift systems. -/
noncomputable def degN (e : Fin d₂ → ℝ) : ℕ :=
  (M.core.subst M.core.F).natDegree + (M.core.Tt ℝ (Uvec ℝ)).natDegree +
    (M.core.Tt ℝ (M.Mvec ℝ e)).natDegree + ∑ a, (M.core.Tt ℝ (Pi.single a 1)).natDegree

theorem natDegree_subst_lt (e : Fin d₂ → ℝ) :
    (M.core.subst M.core.F).natDegree < M.degN e + 1 := by
  unfold degN; omega

theorem natDegree_Tt_lt (e : Fin d₂ → ℝ) {L : Fin d₂ → MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ}
    (hL : L = Uvec ℝ ∨ L = M.Mvec ℝ e ∨ ∃ a, L = Pi.single a 1) :
    (M.core.Tt ℝ L).natDegree < M.degN e + 1 := by
  unfold degN
  rcases hL with rfl | rfl | ⟨a, rfl⟩
  · omega
  · omega
  · have := Finset.single_le_sum (f := fun a => (M.core.Tt ℝ (Pi.single a 1)).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega

theorem eval_Tt_single (t : ℝ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) (a : Fin d₂) :
    eval x ((M.core.Tt ℝ (Pi.single a 1)).eval (C t)) = t * M.J t x 0 (Sum.inl a) := by
  rw [eval_Tt_eval]
  congr 1
  simp [Pi.single_apply]

/-- **`(11-lift)` at fixed `t`**: the family `sys11` has the same `lieDim` as the coefficient
system of `R11lift`. -/
theorem lieDim_sys11 (p : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :
    lieDim M.sys11 p =
      lieDim (LiftTL.transLift (fun j : ℕ => polyEval (M.core.field j)) M.lift11Vert) p := by
  set N := M.degN 0
  have e : M.sys11 = fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j •
      LiftTL.transLift (fun j : ℕ => polyEval (M.core.field j)) M.lift11Vert j := by
    funext t P
    refine Prod.ext ?_ ?_
    · funext i
      rw [sys11, ← polyEval_atField]
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        LiftTL.transLift, polyEval, atField, Core.field, Core.fCoef]
      exact eval_pderiv_eval_C_eq_sum _ (M.natDegree_subst_lt 0) _ _ _
    · funext o
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        LiftTL.transLift]
      cases o with
      | none =>
        have := eval_eval_C_eq_sum _ (M.natDegree_Tt_lt 0 (Or.inl rfl)) P.1 t
        rw [eval_Tt_eval] at this
        simp only [sys11, T11, lift11Vert, Core.Tcoef]
        rw [← this]
        simp [Uvec]
      | some a =>
        have := eval_eval_C_eq_sum _ (M.natDegree_Tt_lt 0 (Or.inr (Or.inr ⟨a, rfl⟩))) P.1 t
        rw [eval_Tt_single] at this
        simp only [sys11, T11, lift11Vert, Core.Tcoef]
        rw [← this]
  rw [e]
  refine lieDim_tsum_eq _ _ (fun j hj => ?_) p
  funext P
  refine Prod.ext ?_ ?_
  · funext i
    simp [LiftTL.transLift, polyEval, Core.field, Core.fCoef,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (M.natDegree_subst_lt 0) hj)]
  · funext o
    cases o with
    | none =>
      simp [LiftTL.transLift, lift11Vert, Core.Tcoef, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (M.natDegree_Tt_lt 0 (Or.inl rfl)) hj)]
    | some a =>
      simp [LiftTL.transLift, lift11Vert, Core.Tcoef, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (M.natDegree_Tt_lt 0 (Or.inr (Or.inr ⟨a, rfl⟩))) hj)]

/-- The base of the `(12-lift)[e]` system at fixed `t`, on `ℝ^{Option Ix}` (`w = none`). -/
noncomputable def base12 (e : Fin d₂ → ℝ) (t : ℝ) (X : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) :
    Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ
  | none => 1 / 2 * X none *
      (t * ∑ a, M.J t (X ∘ some) 0 (Sum.inl a) * (4 * M.c / M.d * X (some (iU a)) + e a))
  | some i => M.grad t (X ∘ some) 0 i

/-- The `(12-lift)[e]` system as a family indexed by `t ∈ ℝ`. -/
noncomputable def sys12 (e : Fin d₂ → ℝ) (t : ℝ) :
    (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ) →
      (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ) :=
  fun P => (M.base12 e t P.1, fun a => P.1 none ^ 2 * (t * M.J t (P.1 ∘ some) 0 (Sum.inl a)))

/-- **`(12-lift)[e]` at fixed `t`**: the family `sys12 e` has the same `lieDim` as the
coefficient system of `R12lift e`. -/
theorem lieDim_sys12 (e : Fin d₂ → ℝ)
    (p : (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ)) :
    lieDim (M.sys12 e) p =
      lieDim (LiftTL.transLift (fun j : ℕ => polyEval (M.baseField e j)) M.sigmaVert) p := by
  set N := M.degN e
  have e1 : M.sys12 e = fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j •
      LiftTL.transLift (fun j : ℕ => polyEval (M.baseField e j)) M.sigmaVert j := by
    funext t P
    refine Prod.ext ?_ ?_
    · funext o
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        LiftTL.transLift, polyEval]
      cases o with
      | none =>
        have := eval_eval_C_eq_sum _ (M.natDegree_Tt_lt e (Or.inr (Or.inl rfl))) (P.1 ∘ some) t
        rw [eval_Tt_eval] at this
        simp only [sys12, base12, baseField, Core.Tcoef, map_mul, eval_C, eval_X, eval_rename]
        have h2 : ∀ a, eval (P.1 ∘ some) (M.Mvec ℝ e a) =
            4 * M.c / M.d * P.1 (some (iU a)) + e a := by
          intro a; simp [Mvec]
        simp only [h2] at this
        rw [this, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      | some i =>
        simp only [sys12, base12, baseField, eval_rename]
        rw [← polyEval_atField]
        simp only [polyEval, atField, Core.field, Core.fCoef]
        exact eval_pderiv_eval_C_eq_sum _ (M.natDegree_subst_lt e) _ _ _
    · funext a
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        LiftTL.transLift, sys12, sigmaVert, map_mul, map_pow, eval_X, eval_rename, Core.Tcoef]
      have := eval_eval_C_eq_sum _ (M.natDegree_Tt_lt e (Or.inr (Or.inr ⟨a, rfl⟩)))
        (P.1 ∘ some) t
      rw [eval_Tt_single] at this
      rw [this, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
  rw [e1]
  refine lieDim_tsum_eq _ _ (fun j hj => ?_) p
  funext P
  refine Prod.ext ?_ ?_
  · funext o
    cases o with
    | none =>
      simp [LiftTL.transLift, polyEval, baseField, Core.Tcoef,
        Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (M.natDegree_Tt_lt e (Or.inr (Or.inl rfl))) hj)]
    | some i =>
      simp [LiftTL.transLift, polyEval, baseField, Core.field, Core.fCoef,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (M.natDegree_subst_lt e) hj)]
  · funext a
    simp [LiftTL.transLift, sigmaVert, Core.Tcoef, Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (M.natDegree_Tt_lt e (Or.inr (Or.inr ⟨a, rfl⟩))) hj)]

end ColModel

end Model

end Heavy

end ConservationLaws
