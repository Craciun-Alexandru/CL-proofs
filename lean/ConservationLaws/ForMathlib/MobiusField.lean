/-
Quadratic vector fields on the line and their pushforward by real Möbius maps.

A quadratic vector field `(q₀ + q₁ Y + q₂ Y²) ∂_Y` on the real line is stored as its coefficient
vector `q : Fin 3 → ℝ`. The quadratic fields form the Lie algebra `sl₂(ℝ)` (basis `∂_Y`,
`Y ∂_Y`, `Y² ∂_Y`), and the Möbius map `N(U) = (αU + β)/(γU + δ)`, `αδ - βγ ≠ 0`, acts on them
by pushforward: `(N_* q)(N U) = N'(U) q(U)`, where `N'(U) = (αδ - βγ)/(γU + δ)²`.

* `Mobius.quadEval q Y = q₀ + q₁ Y + q₂ Y²`;
* `Mobius.pushMat α β γ δ`, `Mobius.push α β γ δ q`: the matrix of `N_*` and the pushforward;
* `Mobius.push_eval`: `(N_* q)(N U) (γU + δ)² = (αδ - βγ) q(U)` (the defining property, without
  division), and `Mobius.push_eval'` with the derivative `N'(U)`;
* `Mobius.push_dilate`: `(D_λ ∘ N)_* = (D_λ)_* ∘ N_*` for the dilation `D_λ(Y) = λY`, and
  `Mobius.push_dil`: `(D_λ)_*(q₀, q₁, q₂) = (λq₀, q₁, λ⁻¹q₂)`;
* `Mobius.push_inv`: `(N⁻¹)_* ∘ N_* = id`;
* `Mobius.push_H`: `N_*(Y∂_Y) = (δY - β)(α - γY)/(αδ - βγ) ∂_Y`.

Blueprint `paths`, notation section and Part E1.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Mobius

open Matrix

/-- The value at `Y` of the quadratic vector field with coefficients `q`:
`q₀ + q₁ Y + q₂ Y²`. -/
def quadEval (q : Fin 3 → ℝ) (Y : ℝ) : ℝ := q 0 + q 1 * Y + q 2 * Y ^ 2

/-- The matrix, in the basis `∂_Y, Y∂_Y, Y²∂_Y`, of the pushforward of quadratic vector fields by
the Möbius map `U ↦ (αU + β)/(γU + δ)`. -/
noncomputable def pushMat (α β γ δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (α * δ - β * γ)⁻¹ •
    !![α ^ 2, -(α * β), β ^ 2;
      -(2 * α * γ), α * δ + β * γ, -(2 * β * δ);
      γ ^ 2, -(γ * δ), δ ^ 2]

/-- The pushforward `N_* q` of the quadratic vector field `q` by `N(U) = (αU + β)/(γU + δ)`. -/
noncomputable def push (α β γ δ : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := (pushMat α β γ δ) *ᵥ q

theorem push_apply (α β γ δ : ℝ) (q : Fin 3 → ℝ) :
    push α β γ δ q = ![(α ^ 2 * q 0 - α * β * q 1 + β ^ 2 * q 2) / (α * δ - β * γ),
      (-(2 * α * γ) * q 0 + (α * δ + β * γ) * q 1 - 2 * β * δ * q 2) / (α * δ - β * γ),
      (γ ^ 2 * q 0 - γ * δ * q 1 + δ ^ 2 * q 2) / (α * δ - β * γ)] := by
  ext i
  fin_cases i <;>
  · simp [push, pushMat, mulVec, dotProduct, Fin.sum_univ_three]
    ring

theorem push_zero (α β γ δ : ℝ) (q : Fin 3 → ℝ) :
    push α β γ δ q 0 = (α ^ 2 * q 0 - α * β * q 1 + β ^ 2 * q 2) / (α * δ - β * γ) := by
  rw [push_apply]; rfl

theorem push_one (α β γ δ : ℝ) (q : Fin 3 → ℝ) :
    push α β γ δ q 1
      = (-(2 * α * γ) * q 0 + (α * δ + β * γ) * q 1 - 2 * β * δ * q 2) / (α * δ - β * γ) := by
  rw [push_apply]; rfl

theorem push_two (α β γ δ : ℝ) (q : Fin 3 → ℝ) :
    push α β γ δ q 2 = (γ ^ 2 * q 0 - γ * δ * q 1 + δ ^ 2 * q 2) / (α * δ - β * γ) := by
  rw [push_apply]; rfl

/-- The coefficients of the pushforward are linear in the field. -/
theorem push_eq_sum (α β γ δ : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) :
    push α β γ δ q i = ∑ j, pushMat α β γ δ i j * q j := rfl

/-- **The pushforward of a quadratic vector field by a Möbius map**, without division:
`(N_* q)(N U) · (γU + δ)² = (αδ - βγ) · q(U)` for `N(U) = (αU + β)/(γU + δ)`. -/
theorem push_eval {α β γ δ : ℝ} (hΔ : α * δ - β * γ ≠ 0) (q : Fin 3 → ℝ) {U : ℝ}
    (hU : γ * U + δ ≠ 0) :
    quadEval (push α β γ δ q) ((α * U + β) / (γ * U + δ)) * (γ * U + δ) ^ 2
      = (α * δ - β * γ) * quadEval q U := by
  rw [push_apply]
  simp only [quadEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

/-- **The pushforward of a quadratic vector field by a Möbius map**: `(N_* q)(N U) = N'(U) q(U)`
with `N'(U) = (αδ - βγ)/(γU + δ)²`. -/
theorem push_eval' {α β γ δ : ℝ} (hΔ : α * δ - β * γ ≠ 0) (q : Fin 3 → ℝ) {U : ℝ}
    (hU : γ * U + δ ≠ 0) :
    quadEval (push α β γ δ q) ((α * U + β) / (γ * U + δ))
      = (α * δ - β * γ) / (γ * U + δ) ^ 2 * quadEval q U := by
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hU)]
  exact push_eval hΔ q hU

/-- The pushforward by the dilation `D_λ(Y) = λY`: `(λq₀, q₁, λ⁻¹q₂)`. -/
theorem push_dil {l : ℝ} (hl : l ≠ 0) (q : Fin 3 → ℝ) :
    push l 0 0 1 q = ![l * q 0, q 1, l⁻¹ * q 2] := by
  rw [push_apply]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- `(D_λ ∘ N)_* = (D_λ)_* ∘ N_*`: the Möbius map `U ↦ λ(αU + β)/(γU + δ)`. -/
theorem push_dilate {l α β γ δ : ℝ} (hl : l ≠ 0) (hΔ : α * δ - β * γ ≠ 0) (q : Fin 3 → ℝ) :
    push (l * α) (l * β) γ δ q = push l 0 0 1 (push α β γ δ q) := by
  rw [push_dil hl]
  ext i
  fin_cases i <;>
  · simp only [push_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    try ring

/-- `(N⁻¹)_* ∘ N_* = id`, with `N⁻¹(U) = (δU - β)/(-γU + α)`. -/
theorem push_inv {α β γ δ : ℝ} (hΔ : α * δ - β * γ ≠ 0) (q : Fin 3 → ℝ) :
    push δ (-β) (-γ) α (push α β γ δ q) = q := by
  have e : δ * α - -β * -γ = α * δ - β * γ := by ring
  have hu : (α * δ - β * γ) * (α * δ - β * γ)⁻¹ = 1 := mul_inv_cancel₀ hΔ
  ext i
  simp only [push_apply, e, div_eq_mul_inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  generalize (α * δ - β * γ)⁻¹ = u at hu ⊢
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linear_combination (q 0 * ((α * δ - β * γ) * u + 1)) * hu
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination (q 1 * ((α * δ - β * γ) * u + 1)) * hu
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (q 2 * ((α * δ - β * γ) * u + 1)) * hu

/-- The field `H = Y ∂_Y`. -/
def H : Fin 3 → ℝ := ![0, 1, 0]

/-- `N_* H = (δY - β)(α - γY)/(αδ - βγ) ∂_Y`. -/
theorem push_H (α β γ δ : ℝ) :
    push α β γ δ H = ![-(α * β) / (α * δ - β * γ), (α * δ + β * γ) / (α * δ - β * γ),
      -(γ * δ) / (α * δ - β * γ)] := by
  rw [push_apply]
  ext i
  fin_cases i <;> simp [H]

end Mobius
