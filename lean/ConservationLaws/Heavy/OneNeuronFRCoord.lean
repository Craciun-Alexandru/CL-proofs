/-
`FR_h(1, d)`, the coordinates of §6.2 (blueprint `polynomial-heavy`): `(v, W, U, y) ↦ ((B, D, y), v)`
with `B = W_1`, `D = dU`, and the field `X_t` at a fixed real `t` in these coordinates.

`coordL M hd : (Idx 1 d₂ (Fin d₂ ⊕ Y) → ℝ) ≃L[ℝ] (AnVar (Fin d₂) Y → ℝ) × ℝ`.
`coord_grad`: at a point with `v ≠ 0`, the image of `X_t = ∇_θ f` (`ColModel.grad t x 0`) is
`(Y_s, (n/v) P_s(B))` with `s = c + t v^n`, where `Y_s` are the AN-fields with multipliers
`(1, d²)` and `P_s(B) = (s − c) J(D + sB)·B` (the blueprint's `X̂_s` after the change `U ↦ D`).
-/
import ConservationLaws.Heavy.OneNeuronFRCoef

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset AnVar Model

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

local notation "Ix" => Idx 1 d₂ (Fin d₂ ⊕ Y)
local notation "AV" => AnVar (Fin d₂) Y

/-- The coordinates `((B, D, y), v)`, `B = W_1`, `D = dU`. -/
def coordFun (d : ℝ) (x : Ix → ℝ) : (AV → ℝ) × ℝ :=
  (Sum.elim (fun a => x (iW 0 a)) (Sum.elim (fun a => d * x (ColModel.iU a))
    fun l => x (ColModel.iy l)), x (iv 0))

/-- The inverse coordinates. -/
def coordInv (d : ℝ) (q : (AV → ℝ) × ℝ) : Ix → ℝ
  | Sum.inl _ => q.2
  | Sum.inr (Sum.inl (_, a)) => q.1 (B a)
  | Sum.inr (Sum.inr (Sum.inl a)) => q.1 (D a) / d
  | Sum.inr (Sum.inr (Sum.inr l)) => q.1 (y l)

theorem fin_one_eq (i : Fin 1) : i = 0 := Subsingleton.elim _ _

/-- The coordinates as a linear equivalence (`d ≠ 0`). -/
def coordLin {d : ℝ} (hd : d ≠ 0) : (Ix → ℝ) ≃ₗ[ℝ] (AV → ℝ) × ℝ where
  toFun := coordFun d
  invFun := coordInv d
  map_add' x x' := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with a | a | l <;> simp [coordFun]
    ring
  map_smul' r x := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with a | a | l <;> simp [coordFun]
    ring
  left_inv x := by
    funext i
    rcases i with i | ⟨i, a⟩ | a | l
    · rw [fin_one_eq i]; rfl
    · rw [fin_one_eq i]; rfl
    · simp only [coordInv, coordFun, Sum.elim_inr, Sum.elim_inl]
      field_simp
      rfl
    · rfl
  right_inv q := by
    refine Prod.ext (funext fun i => ?_) rfl
    rcases i with a | a | l
    · rfl
    · simp only [coordFun, coordInv, Sum.elim_inr, Sum.elim_inl, ColModel.iU, iq]
      field_simp
    · rfl

/-- The coordinates as a continuous linear equivalence. -/
def coordL {d : ℝ} (hd : d ≠ 0) : (Ix → ℝ) ≃L[ℝ] (AV → ℝ) × ℝ :=
  (coordLin (d₂ := d₂) (Y := Y) hd).toContinuousLinearEquiv

theorem coordL_apply {d : ℝ} (hd : d ≠ 0) (x : Ix → ℝ) :
    coordL (d₂ := d₂) (Y := Y) hd x = coordFun d x := rfl

theorem coordL_symm_apply {d : ℝ} (hd : d ≠ 0) (q : (AV → ℝ) × ℝ) :
    (coordL (d₂ := d₂) (Y := Y) hd).symm q = coordInv d q := rfl

theorem coordInv_iv {d : ℝ} (q : (AV → ℝ) × ℝ) (i : Fin 1) : coordInv d q (Sum.inl i) = q.2 :=
  rfl

theorem coordInv_iW {d : ℝ} (q : (AV → ℝ) × ℝ) (i : Fin 1) (a : Fin d₂) :
    coordInv d q (Sum.inr (Sum.inl (i, a))) = q.1 (B a) := rfl

theorem coordInv_iv' {d : ℝ} (q : (AV → ℝ) × ℝ) : coordInv d q (iv 0) = q.2 := rfl

theorem coordInv_iW' {d : ℝ} (q : (AV → ℝ) × ℝ) (a : Fin d₂) :
    coordInv d q (iW 0 a) = q.1 (B a) := rfl

/-- The point `(D + sB; y)`. -/
def zpt (s : ℝ) (b : AV → ℝ) : Fin d₂ ⊕ Y → ℝ :=
  Sum.elim (fun a => b (D a) + s * b (B a)) fun l => b (y l)

/-- `G(D + sB; y)` evaluated. -/
theorem eval_shiftAt (s : ℝ) (b : AV → ℝ) (G : MvPolynomial (Fin d₂ ⊕ Y) ℝ) :
    eval b (shiftAt ℝ s G) = eval (zpt s b) G := by
  rw [shiftAt, eval_aeval_eq, zpt]
  congr 2
  funext i
  rcases i with a | l <;> simp

variable (M : ColModel 1 d₂ Y)

/-- `J` at the point with coordinates `q`: `∇F` at `(D + sB; y)`, `s = c + t v^n`. -/
theorem J_coord (hd : M.d ≠ 0) (t : ℝ) (q : (AV → ℝ) × ℝ) (b' : Fin d₂ ⊕ Y) :
    M.J t (coordInv M.d q) 0 b' = eval (zpt (M.c + t * q.2 ^ M.n) q.1) (pderiv b' M.F) := by
  unfold ColModel.J
  congr 2
  funext i
  rcases i with a | l
  · simp only [Sum.elim_inl, ColModel.Zv, coordInv, ColModel.iU, iq, iW, iv,
      Fin.sum_univ_one, Pi.zero_apply, add_zero, zpt]
    field_simp
  · rfl

/-- **`X_t` in the coordinates `((B, D, y), v)`**: `(Y_s, (n/v) P_s(B))`, `s = c + t v^n`. -/
theorem coord_grad (hd : M.d ≠ 0) (hn : 1 ≤ M.n) (t : ℝ) (q : (AV → ℝ) × ℝ) (hv : q.2 ≠ 0) :
    coordL hd (M.grad t ((coordL hd).symm q) 0) =
      (polyEval (anField M.F 1 (M.d ^ 2) (M.c + t * q.2 ^ M.n)) q.1,
        (M.n / q.2) * eval q.1 (anRhs M.F (fun m => X (B m)) (fun m => C (-M.c) * X (B m))
          (M.c + t * q.2 ^ M.n))) := by
  rw [coordL_symm_apply, coordL_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases i with a | a | l
    · simp only [coordFun, Sum.elim_inl, iW, ColModel.grad, J_coord M hd, coordInv_iW, coordInv_iv', polyEval, anField,
        map_mul, eval_C, eval_shiftAt, Jg]
      ring
    · simp only [coordFun, Sum.elim_inl, Sum.elim_inr, ColModel.iU, iq, ColModel.grad, J_coord M hd,
        polyEval, anField, map_mul, eval_C, eval_shiftAt, Jg]
      ring
    · simp only [coordFun, Sum.elim_inr, ColModel.iy, iq, ColModel.grad, J_coord M hd,
        polyEval, anField, eval_shiftAt, Fy]
  · simp only [coordFun, iv, ColModel.grad, J_coord M hd, coordInv_iv, coordInv_iW', anRhs, map_sum, map_mul, map_add, eval_C,
      eval_X, eval_shiftAt, Jg, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨k, hk⟩ : ∃ k, M.n = k + 1 := ⟨M.n - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring

end

end OneNeuron

end Heavy

end ConservationLaws
