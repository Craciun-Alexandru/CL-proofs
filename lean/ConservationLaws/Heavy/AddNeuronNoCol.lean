/-
Adding a neuron (§6.5) to the model without column (`d = 0`).

Blueprint `polynomial-heavy`, §6.5 ("If `d = 0`, then `D₀ = |c|`, `p = sign c`,
and `Z'` and all `q`-terms are omitted"; "For `d = 0` only the `w`-part is present, and (11)
suffices"); paper `appendix/c2-analytic.tex`, Section `an-onepower`, "Adding a neuron".

The model without column with `m + 1` neurons, `noColCore n c F : Core (m+1) d₂ Y`, is the column
model `noColOld n c F = ⟨n, c, c, F⟩` with `m` neurons and `U = W_{m+1}`, plus the slope `v`:
`Z = c W_{m+1} + Σ_{i ≤ m} Wᵢ (c + vᵢ^n t) + t v^n W_{m+1}`. We take `D₀ = c` and `p = 1`
(instead of `D₀ = |c|`, `p = sign c`; the column coefficient may be negative here).

* `ncGrad`: the gradient of the new model at fixed `t` (`polyEval_atField_noCol`);
* `rho0`: the reindexing `(Idx (m+1) d₂ Y → ℝ) ≃ (Ix → ℝ) × ℝ`, which carries `ncGrad` to the
  projected rotated system `rotSys0` (`rho0_grad`);
* `rotSys0`, `limSys0`: the rotated system and the limit family restricted to the old
  coordinates and `v` (no `Z'`), obtained from `rotSys` / `limSys` with `q = 0`;
* `n > 2`: the limit is the projection of `(11-lift)` (forget the `η_j`, keep `n η_0`);
  `n = 2`: the limit is the base `X_t + (w/2) T_t(4U) ∂_w` of `Σ_0`, full by GL and (11)
  (`exists_base_full`).
Main results: `FR_noCol_succ_of_R11loc` (`n > 2`), `FR_noCol_succ_two` (`n = 2`).
-/
import ConservationLaws.Heavy.AddNeuron

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial Finset Module
open scoped ContDiff

section grad

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (n : ℕ) (c : ℝ)
  (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ)

/-- The preactivation of the model without column at `θ = x`. -/
def ncZ (t : ℝ) (x : Idx m d₂ Y → ℝ) (a : Fin d₂) : ℝ :=
  ∑ i, x (iW i a) * (c + x (iv i) ^ n * t)

/-- `J_b = (∂_b F)(Z; y)` for the model without column. -/
noncomputable def ncJ (t : ℝ) (x : Idx m d₂ Y → ℝ) (b : Fin d₂ ⊕ Y) : ℝ :=
  eval (Sum.elim (ncZ n c t x) fun y => x (iq y)) (pderiv b F)

/-- The gradient formula of the model without column. -/
noncomputable def ncGrad (t : ℝ) (x : Idx m d₂ Y → ℝ) : Idx m d₂ Y → ℝ
  | Sum.inl i => ∑ a, ncJ n c F t x (Sum.inl a) * (n * x (iv i) ^ (n - 1) * t * x (iW i a))
  | Sum.inr (Sum.inl (i, a)) => ncJ n c F t x (Sum.inl a) * (c + x (iv i) ^ n * t)
  | Sum.inr (Sum.inr y) => ncJ n c F t x (Sum.inr y)

/-- The substitution of the model without column at a real `t`. -/
noncomputable def ncS (t : ℝ) : Fin d₂ ⊕ Y → MvPolynomial (Idx m d₂ Y) ℝ :=
  Sum.elim (fun a => ((noColCore (m := m) n c F).Zt a).eval (C t)) fun y => X (iq y)

theorem eval_ncS (t : ℝ) (x : Idx m d₂ Y → ℝ) :
    (fun b => eval x (ncS n c F t b)) = Sum.elim (ncZ n c t x) fun y => x (iq y) := by
  funext b
  cases b with
  | inl a => simp [ncS, Core.Zt_eval, noColCore, ncZ]
  | inr y => simp [ncS]

/-- **The field of the model without column at fixed `t`** (chain rule). -/
theorem polyEval_atField_noCol (t : ℝ) (x : Idx m d₂ Y → ℝ) :
    polyEval (atField ((noColCore (m := m) n c F).subst F) t) x = ncGrad n c F t x := by
  funext i
  simp only [polyEval, atField]
  rw [Core.subst_eval, show (Sum.elim (fun a => ((noColCore (m := m) n c F).Zt a).eval (C t))
    fun q => X (iq q)) = ncS n c F t from rfl, pderiv_aeval, map_sum]
  simp only [map_mul, eval_aeval_eq, eval_ncS, Fintype.sum_sum_type]
  rcases i with k | ⟨k, a'⟩ | y
  · simp [ncGrad, ncJ, ncS, Core.Zt_eval, noColCore, iv, iW, iq, Derivation.leibniz,
      Derivation.leibniz_pow, Pi.single_apply]
    exact sum_congr rfl fun a _ => by ring
  · simp [ncGrad, ncJ, ncS, Core.Zt_eval, noColCore, iv, iW, iq, Derivation.leibniz,
      Pi.single_apply]
    have h : ∀ a₁ : Fin d₂, ∑ x_1 : Fin m, eval x (if x_1 = k ∧ a₁ = a' then
        C c + X (Sum.inl x_1 : Idx m d₂ Y) ^ n * C t else 0) =
        if a₁ = a' then c + x (Sum.inl k) ^ n * t else 0 := by
      intro a₁
      by_cases h : a₁ = a' <;> simp [h, apply_ite (eval x)]
    simp [h]
  · simp [ncGrad, ncJ, ncS, Core.Zt_eval, noColCore, iv, iW, iq, Derivation.leibniz,
      Pi.single_apply]

end grad

/-- The surjective image of a full system is full. -/
theorem lieDim_full_of_surj {E E' I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (π : E →L[ℝ] E') (hπ : Function.Surjective π) (c : E') {B : I → E → E} {B' : I → E' → E'}
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hB' : ∀ k, ContDiff ℝ ∞ (B' k))
    (h : ∀ k p, π (B k p) = B' k (π p + c)) (p : E) (hfull : lieDim B p = finrank ℝ E) :
    lieDim B' (π p + c) = finrank ℝ E' := by
  unfold lieDim at hfull ⊢
  rw [← map_lieEval_of_related π c hB hB' h p, Submodule.eq_top_of_finrank_eq hfull,
    Submodule.map_top]
  have : LinearMap.range (π : E →ₗ[ℝ] E') = ⊤ := LinearMap.range_eq_top.2 hπ
  rw [this, finrank_top]

namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The old model of the step without column: `⟨n, c, c, F⟩` (`U = W_{m+1}`). -/
def noColOld (n : ℕ) (c : ℝ) (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ) : ColModel m d₂ Y where
  n := n
  c := c
  d := c
  F := F

/-- Forget the `Z'` coordinates: `(x, w) ↦ (x, w none)`. -/
noncomputable def proj0 :
    ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) →L[ℝ]
      ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin d₂) => ℝ) none).comp
      (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem proj0_apply (P : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :
    proj0 P = (P.1, P.2 none) := rfl

/-- Put `Z' = 0`: `(x, v) ↦ (x, (v, 0))`. -/
noncomputable def emb0 :
    ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) →L[ℝ]
      ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Q => (Q.1, fun o => match o with
        | none => Q.2
        | some _ => 0)
      map_add' := fun Q Q' => by
        refine Prod.ext rfl ?_; funext o; cases o <;> simp
      map_smul' := fun a Q => by
        refine Prod.ext rfl ?_; funext o; cases o <;> simp }

@[simp] theorem emb0_fst (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) : (emb0 Q).1 = Q.1 := rfl
@[simp] theorem emb0_none (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) : (emb0 Q).2 none = Q.2 := rfl
@[simp] theorem emb0_some (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) (a : Fin d₂) :
    (emb0 Q).2 (some a) = 0 := rfl

variable (M : ColModel m d₂ Y)

/-- The rotated system of §6.5 without `Z'` (`p = 1`, `q = 0`). -/
noncomputable def rotSys0 (t : ℝ) (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :
    (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ :=
  proj0 (M.rotSys 1 0 t (emb0 Q))

/-- The limit family without `Z'`. -/
noncomputable def limSys0 (a₀ ε t : ℝ) (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :
    (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ :=
  proj0 (M.limSys 1 0 a₀ ε t (emb0 Q))

/-- Scaling of the `v`-coordinate. -/
noncomputable def scaleV (g : ℝ) (hg : g ≠ 0) :
    ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) ≃L[ℝ] ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun Q => (Q.1, g * Q.2)
      invFun := fun Q => (Q.1, g⁻¹ * Q.2)
      map_add' := fun Q Q' => by simp [mul_add]
      map_smul' := fun a Q => by simp; ring
      left_inv := fun Q => by simp [hg]
      right_inv := fun Q => by simp [hg] }

@[simp] theorem scaleV_apply (g : ℝ) (hg : g ≠ 0) (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :
    scaleV g hg Q = (Q.1, g * Q.2) := rfl

theorem contDiff_rotSys0 (t : ℝ) : ContDiff ℝ ∞ (M.rotSys0 t) := by
  have h1 := (M.contDiff_rotSys 1 0 t).comp (emb0 (m := m) (d₂ := d₂) (Y := Y)).contDiff
  exact ContDiff.comp
    (g := ⇑(proj0 (m := m) (d₂ := d₂) (Y := Y)))
    (f := fun Q => M.rotSys 1 0 t (emb0 Q)) (proj0 (m := m) (d₂ := d₂) (Y := Y)).contDiff h1

theorem contDiff_limSys0 (a₀ t : ℝ) :
    ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) => M.limSys0 a₀ Q.1 t Q.2 := by
  have h0 : ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) => (Q.1, emb0 Q.2) :=
    contDiff_fst.prodMk ((emb0 (m := m) (d₂ := d₂) (Y := Y)).contDiff.comp contDiff_snd)
  have h1 := ContDiff.comp
    (g := fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) =>
      M.limSys 1 0 a₀ Q.1 t Q.2)
    (f := fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) => (Q.1, emb0 Q.2))
    (M.contDiff_limSys 1 0 t a₀) h0
  exact ContDiff.comp
    (g := ⇑(proj0 (m := m) (d₂ := d₂) (Y := Y)))
    (f := fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) => M.limSys 1 0 a₀ Q.1 t (emb0 Q.2))
    (proj0 (m := m) (d₂ := d₂) (Y := Y)).contDiff h1

theorem contDiff_limSys0_zero' (a₀ t : ℝ) : ContDiff ℝ ∞ (M.limSys0 a₀ 0 t) := by
  have := ContDiff.comp
    (g := fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) => M.limSys0 a₀ Q.1 t Q.2)
    (f := fun Q => ((0 : ℝ), Q)) (M.contDiff_limSys0 a₀ t) (contDiff_const.prodMk contDiff_id)
  exact this

/-- The LIM relation without `Z'`. -/
theorem limSys0_rel (hn : 2 ≤ M.n) (a₀ ε : ℝ) (hε : ε ≠ 0) (t : ℝ)
    (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :
    scaleV (M.wt ε none) (M.wt_ne ε none) (M.limSys0 a₀ ε t Q) =
      M.rotSys0 t (scaleV (M.wt ε none) (M.wt_ne ε none) Q + (0, ε * a₀)) := by
  have h := M.limSys_rel 1 0 hn a₀ ε hε t (emb0 Q)
  have e : prodDiag (M.wt ε) (M.wt_ne ε) (emb0 Q) + cv (m := m) (d₂ := d₂) (Y := Y) a₀ ε =
      emb0 (scaleV (M.wt ε none) (M.wt_ne ε none) Q + (0, ε * a₀)) := by
    refine Prod.ext (by simp [cv]) ?_
    funext o; cases o <;> simp [cv, emb0]
  rw [e] at h
  rw [rotSys0, ← h, limSys0]
  rfl

/-- **The base of `(12-lift)[e]` at fixed `t`** has the `lieDim` of its coefficient system. -/
theorem lieDim_base12 (e : Fin d₂ → ℝ) (X : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) :
    lieDim (M.base12 e) X = lieDim (fun j : ℕ => polyEval (M.baseField e j)) X := by
  set N := M.degN e
  have e1 : M.base12 e = fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j •
      polyEval (M.baseField e j) := by
    funext t P o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, polyEval]
    cases o with
    | none =>
      have := eval_eval_C_eq_sum _ (M.natDegree_Tt_lt e (Or.inr (Or.inl rfl))) (P ∘ some) t
      rw [eval_Tt_eval] at this
      simp only [base12, baseField, Core.Tcoef, map_mul, eval_C, eval_X, eval_rename]
      have h2 : ∀ a, eval (P ∘ some) (M.Mvec ℝ e a) =
          4 * M.c / M.d * P (some (iU a)) + e a := by
        intro a; simp [Mvec]
      simp only [h2] at this
      rw [this, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    | some i =>
      simp only [base12, baseField, eval_rename]
      rw [← polyEval_atField]
      simp only [polyEval, atField, Core.field, Core.fCoef]
      exact eval_pderiv_eval_C_eq_sum _ (M.natDegree_subst_lt e) _ _ _
  rw [e1]
  refine lieDim_tsum_eq _ _ (fun j hj => ?_) X
  funext P o
  cases o with
  | none =>
    simp [polyEval, baseField, Core.Tcoef, Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (M.natDegree_Tt_lt e (Or.inr (Or.inl rfl))) hj)]
  | some i =>
    simp [polyEval, baseField, Core.field, Core.fCoef,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (M.natDegree_subst_lt e) hj)]

theorem finrank_E0 : finrank ℝ ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) =
    Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1 := by
  simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]

/-- LIM in the projected setting: full rank of the limit gives full rank of `rotSys0`. -/
theorem rot0Full_of_limit (hn : 2 ≤ M.n) (a₀ : ℝ) (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ)
    (h : lieDim (M.limSys0 a₀ 0) Q = Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1) :
    ∃ Q', lieDim M.rotSys0 Q' = Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1 := by
  have hW : ∀ t, ContDiff ℝ ∞ fun Q : ℝ × ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) =>
      M.limSys0 a₀ Q.1 t Q.2 := fun t => M.contDiff_limSys0 a₀ t
  have hrel : ∀ ε, ε ≠ 0 → ∀ t Q, scaleV (M.wt ε none) (M.wt_ne ε none) (M.limSys0 a₀ ε t Q) =
      M.rotSys0 t (scaleV (M.wt ε none) (M.wt_ne ε none) Q + ((0, ε * a₀) :
        (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ)) :=
    fun ε hε t Q => M.limSys0_rel hn a₀ ε hε t Q
  obtain ⟨ε, -, hε⟩ := LiftTL.exists_ne_le_lieDim_of_limit (W := fun ε => M.limSys0 a₀ ε)
    (X := M.rotSys0) (π := fun ε => scaleV (M.wt ε none) (M.wt_ne ε none))
    (c := fun ε => ((0, ε * a₀) : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ)) hW M.contDiff_rotSys0
    hrel Q
  rw [h] at hε
  refine ⟨_, le_antisymm ?_ hε⟩
  rw [← finrank_E0 (m := m) (d₂ := d₂) (Y := Y)]
  exact Submodule.finrank_le _

/-- **§6.5, `d = 0`, `n > 2`, the projected rotated model** from `(11-lift)` of the old model. -/
theorem rot0Full_of_R11lift (hn : 2 < M.n) (h : M.R11lift) :
    ∃ Q, lieDim M.rotSys0 Q = Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1 := by
  obtain ⟨P₀, hP₀⟩ := h
  have hn0 : M.n ≠ 0 := by omega
  have hnR : (M.n : ℝ) ≠ 0 := by exact_mod_cast hn0
  let πA : ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × (Option (Fin d₂) → ℝ)) →L[ℝ]
      ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((M.n : ℝ) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin d₂) => ℝ) none).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  have hπA : ∀ P, πA P = (P.1, M.n * P.2 none) := fun P => rfl
  have hsurj : Function.Surjective πA := by
    intro Q
    refine ⟨emb0 (Q.1, Q.2 / M.n), ?_⟩
    rw [hπA]
    simp [hnR, mul_div_cancel₀]
  have hs : ∀ P', M.sv 1 0 P' = 1 := by
    intro P'; simp [sv, zero_pow (show M.n - 2 ≠ 0 by omega)]
  have hz : ∀ P', M.zv 0 P' = 0 := by
    intro P'; funext a; simp [zv, zero_pow hn0]
  have hrel : ∀ t P, πA (M.sys11 t P) = M.limSys0 1 0 t (πA P + 0) := by
    intro t P
    rw [hπA, add_zero, hπA]
    simp only [limSys0, limSys, proj0_apply, hs, hz, mul_one, zero_mul,
      M.rotOld_zero 1 0 _ _ _ hn0, sys11, emb0_fst]
    refine Prod.ext rfl ?_
    simp only [T11, JL, Lv, one_pow, mul_one, zero_mul, add_zero, one_mul,
      M.shift_zero 1 0 t P.1 0 hn0]
  have hfull := lieDim_full_of_surj πA hsurj 0 M.contDiff_sys11 (M.contDiff_limSys0_zero' 1)
    hrel P₀ (by rw [lieDim_sys11, hP₀, card_E])
  rw [finrank_E0] at hfull
  exact M.rot0Full_of_limit (by omega) 1 _ hfull

theorem contDiff_base12 (e : Fin d₂ → ℝ) (t : ℝ) : ContDiff ℝ ∞ (M.base12 e t) := by
  have h1 := ContDiff.comp
    (g := M.sys12 e t)
    (f := fun X : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ => ((X, (0 : Fin d₂ → ℝ))))
    (M.contDiff_sys12 e t) (contDiff_id.prodMk contDiff_const)
  exact ContDiff.comp
    (g := fun P : (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) × (Fin d₂ → ℝ) => P.1)
    (f := fun X : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ => M.sys12 e t (X, 0)) contDiff_fst h1

/-- `(X_some, X_none)`: `ℝ^{Option Ix} ≃ ℝ^{Ix} × ℝ`. -/
noncomputable def optSplit :
    (Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) ≃L[ℝ] ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => (fun i => X (some i), X none)
      invFun := fun Q o => match o with
        | none => Q.2
        | some i => Q.1 i
      map_add' := fun X X' => rfl
      map_smul' := fun a X => rfl
      left_inv := fun X => by funext o; cases o <;> rfl
      right_inv := fun Q => rfl }

@[simp] theorem optSplit_apply (X : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) :
    optSplit X = (fun i => X (some i), X none) := rfl

/-- **§6.5, `d = 0`, `n = 2`, the projected rotated model**: only the `w`-part of `Σ_0` is
needed, which is full by GL and `(11)` (`exists_base_full`). The old model has `d = c`. -/
theorem rot0Full_two (hn : M.n = 2) (hc : M.c ≠ 0) (hdc : M.d = M.c) (hFR : M.core.FR)
    (h11 : M.R11loc) :
    ∃ Q, lieDim M.rotSys0 Q = Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1 := by
  obtain ⟨x₁, -, hx₁⟩ := M.exists_base_full hFR h11 hc (hdc ▸ hc) 0
  have hn0 : M.n ≠ 0 := by omega
  have hs : ∀ P', M.sv 0 0 P' = P'.2 none := by
    intro P'; simp [sv, hn]
  have hz : ∀ P', M.zv 0 P' = 0 := by
    intro P'; funext a; simp [zv, zero_pow hn0]
  have hrel : ∀ t X, optSplit (M.base12 0 t X) = M.limSys0 0 0 t (optSplit X + 0) := by
    intro t X
    rw [add_zero, optSplit_apply, optSplit_apply]
    simp only [limSys0, limSys, proj0_apply, hs, hz, zero_mul,
      M.rotOld_zero 1 0 _ _ _ hn0, emb0_fst, emb0_none]
    refine Prod.ext ?_ ?_
    · funext i; simp [base12, Function.comp_def]
    · simp only [base12, JL, Lv, hn, M.shift_zero 1 0 t _ 0 hn0, hdc, Function.comp_def,
        Pi.zero_apply, add_zero, mul_zero, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
      ring
  have e1 := lieDim_eq_of_equiv (optSplit (m := m) (d₂ := d₂) (Y := Y)) 0
    (B := M.base12 0) (B' := M.limSys0 0 0) (M.contDiff_base12 0)
    (M.contDiff_limSys0_zero' 0) hrel x₁
  rw [M.lieDim_base12, hx₁, Fintype.card_option] at e1
  exact M.rot0Full_of_limit (by omega) 0 _ e1

section rho0

variable (n : ℕ) (c : ℝ) (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ)

/-- The reindexing `U_old = W_{m+1}`, `v = v_{m+1}`. -/
def rho0 (x : Idx (m + 1) d₂ Y → ℝ) : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ :=
  (fun i => match i with
    | Sum.inl i => x (iv i.castSucc)
    | Sum.inr (Sum.inl (i, a)) => x (iW i.castSucc a)
    | Sum.inr (Sum.inr (Sum.inl a)) => x (iW (Fin.last m) a)
    | Sum.inr (Sum.inr (Sum.inr y)) => x (iq y),
   x (iv (Fin.last m)))

/-- The inverse reindexing. -/
def rho0Inv (Q : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) : Idx (m + 1) d₂ Y → ℝ
  | Sum.inl i => Fin.lastCases Q.2 (fun i => Q.1 (iv i)) i
  | Sum.inr (Sum.inl (i, a)) => Fin.lastCases (Q.1 (iU a)) (fun i => Q.1 (iW i a)) i
  | Sum.inr (Sum.inr y) => Q.1 (iy y)

/-- `rho0` as a continuous linear equivalence. -/
noncomputable def rho0Equiv :
    (Idx (m + 1) d₂ Y → ℝ) ≃L[ℝ] ((Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rho0
      invFun := rho0Inv
      map_add' := fun x y => by
        refine Prod.ext ?_ rfl
        funext i; rcases i with i | ⟨i, a⟩ | a | y <;> rfl
      map_smul' := fun a x => by
        refine Prod.ext ?_ rfl
        funext i; rcases i with i | ⟨i, a⟩ | a | y <;> rfl
      left_inv := fun x => by
        funext i
        rcases i with i | ⟨i, a⟩ | y
        · induction i using Fin.lastCases <;> simp [rho0Inv, rho0, iv]
        · induction i using Fin.lastCases <;> simp [rho0Inv, rho0, iW, iU, iq]
        · simp [rho0Inv, rho0, iy, iq]
      right_inv := fun Q => by
        refine Prod.ext ?_ ?_
        · funext i
          rcases i with i | ⟨i, a⟩ | a | y
          · simp [rho0, rho0Inv, iv]
          · simp [rho0Inv, rho0, iW]
          · simp [rho0Inv, rho0, iW, iU, iq]
          · simp [rho0Inv, rho0, iy, iq]
        · simp [rho0Inv, rho0, iv] }

theorem J_rho0 (t : ℝ) (x : Idx (m + 1) d₂ Y → ℝ) (b : Fin d₂ ⊕ Y) :
    (noColOld n c F).J t (rho0 x).1 ((noColOld n c F).shift 1 0 t (rho0 x).1 (rho0 x).2
      fun _ => 0) b = ncJ n c F t x b := by
  unfold J ncJ
  congr 2
  funext b'
  cases b' with
  | inl a =>
    simp only [Sum.elim_inl, Zv, shift, Lv, ncZ, rho0, noColOld, Fin.sum_univ_castSucc, iW, iv,
      iU, iq]
    ring
  | inr y => simp [rho0, iy, iq]

/-- **The reindexing carries the fields of the new model to `rotSys0`.** -/
theorem rho0_grad (t : ℝ) (x : Idx (m + 1) d₂ Y → ℝ) :
    rho0 (ncGrad n c F t x) = (noColOld n c F).rotSys0 t (rho0 x) := by
  have hJ := J_rho0 n c F t x
  simp only [rotSys0, rotSys, proj0_apply, emb0_fst, emb0_none]
  have hZ : (fun a => (emb0 (rho0 x)).2 (some a)) = fun _ => (0 : ℝ) := by
    funext a; simp
  rw [hZ]
  refine Prod.ext ?_ ?_
  · funext i
    rcases i with i | ⟨i, a⟩ | a | y
    · simp only [rotOld, grad, hJ]
      simp [rho0, ncGrad, iv, iW, noColOld]
    · simp only [rotOld, grad, hJ]
      simp [rho0, ncGrad, iv, iW, noColOld]
    · simp only [rotOld, grad, hJ]
      simp [rho0, ncGrad, iv, iW, iq, noColOld]
      ring
    · simp only [rotOld, grad, hJ]
      simp [rho0, ncGrad, iq]
  · simp only [rotVert, JL, hJ]
    simp only [rho0, ncGrad, iv, iW, iU, iq, noColOld, Lv, one_mul, zero_mul, add_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

theorem card_noCol_succ : Fintype.card (Idx (m + 1) d₂ Y) =
    Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1 := by
  simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Full rank moves from `rotSys0` to the model without column with `m + 1` neurons. -/
theorem FR_noCol_of_rot0
    (h : ∃ Q, lieDim (noColOld (m := m) n c F).rotSys0 Q =
      Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1) :
    (noColCore (m := m + 1) (d₂ := d₂) n c F).FR := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨rho0Equiv.symm Q, ?_⟩
  have e1 : lieDim (fun j : ℕ => polyEval ((noColCore (m := m + 1) (d₂ := d₂) n c F).field j))
      (rho0Equiv.symm Q) =
      lieDim (fun t : ℝ => polyEval (atField ((noColCore (m := m + 1) n c F).subst F) t))
        (rho0Equiv.symm Q) :=
    (lieDim_atField_eq _ _).symm
  have hrel : ∀ (t : ℝ) (x : Idx (m + 1) d₂ Y → ℝ),
      rho0Equiv (polyEval (atField ((noColCore (m := m + 1) n c F).subst F) t) x) =
        (noColOld n c F).rotSys0 t (rho0Equiv x + 0) := by
    intro t x
    rw [add_zero, polyEval_atField_noCol]
    exact rho0_grad n c F t x
  have e2 := lieDim_eq_of_equiv (rho0Equiv (m := m) (d₂ := d₂) (Y := Y)) 0
    (B := fun t : ℝ => polyEval (atField ((noColCore (m := m + 1) n c F).subst F) t))
    (B' := (noColOld n c F).rotSys0) (fun t => contDiff_polyEval _)
    (fun t => (noColOld n c F).contDiff_rotSys0 t) hrel (rho0Equiv.symm Q)
  rw [add_zero, ContinuousLinearEquiv.apply_symm_apply, hQ] at e2
  rw [e1, ← e2, card_noCol_succ]

/-- **§6.5, `d = 0`, `n > 2`**: `FR` of the model without column with `m + 1` neurons from `FR`
and `(11-loc)` of the column model `⟨n, c, c, F⟩` with `m` neurons. -/
theorem FR_noCol_succ_of_R11loc (hn : 2 < n) (hFR : (noColOld (m := m) n c F).core.FR)
    (h11 : (noColOld (m := m) n c F).R11loc) :
    (noColCore (m := m + 1) (d₂ := d₂) n c F).FR :=
  FR_noCol_of_rot0 n c F ((noColOld n c F).rot0Full_of_R11lift hn
    ((noColOld n c F).R11lift_of hFR h11))

/-- **§6.5, `d = 0`, `n = 2`**: the same from `FR` and `(11-loc)` (only the `w`-part of `Σ`). -/
theorem FR_noCol_succ_two (hn : n = 2) (hc : c ≠ 0) (hFR : (noColOld (m := m) n c F).core.FR)
    (h11 : (noColOld (m := m) n c F).R11loc) :
    (noColCore (m := m + 1) (d₂ := d₂) n c F).FR :=
  FR_noCol_of_rot0 n c F ((noColOld n c F).rot0Full_two hn hc rfl hFR h11)

end rho0

end ColModel

end Model

end Heavy

end ConservationLaws
