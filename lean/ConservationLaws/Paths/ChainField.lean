/-
The `sl₂`-valued field of a scalar chain in logarithmic coordinates (blueprint
blueprint `paths`, B2 and Part E4, read from the output side).

Coordinates: `s ∈ ℝⁿ`, the weight of the chain with index `i` is `w = exp(s_i)`, and the index
`0` is the **last** weight (next to the output), the index `n - 1` the first one. In these
coordinates all fields are entire functions.

* `coef n s i ∈ ℝ³`: the quadratic vector field `P_i` with `∂_{w_i} f = w_i⁻¹ f^{1-m} P_i(f^m)`;
  `coef (n+1) s 0 = H = Y∂_Y` and `coef (n+1) s (i+1) = (D_λ)_* M_* coef n (tail s) i` with
  `λ = exp(m s_0)` (`(D_λ)_*(q₀,q₁,q₂) = (λq₀, q₁, λ⁻¹q₂)`, `dil`).
* `chainField n k s = Σ_i exp(-2 s_i) (coef n s i)_k e_i` for `k = 0, 1, 2` (the components of
  the field along `∂_Y`, `Y∂_Y`, `Y²∂_Y`; the fields `Y₋, Y₀, Y₊` of the blueprint, up to the
  change of coordinates and the side of the realization).
-/
import ConservationLaws.ForMathlib.MobiusField
import ConservationLaws.Words
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ConservationLaws

namespace Paths

open Mobius
open scoped ContDiff

/-- The pushforward by the dilation `D_λ`: `(λq₀, q₁, λ⁻¹q₂)`. -/
noncomputable def dil (l : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![l * q 0, q 1, l⁻¹ * q 2]

variable (m : ℕ) (a b c d : ℝ)

/-- The coefficient vectors of the chain of length `n` in logarithmic coordinates. -/
noncomputable def coef : (n : ℕ) → (Fin n → ℝ) → Fin n → Fin 3 → ℝ
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, s => Fin.cons H fun i => dil (Real.exp (m * s 0)) (push a b c d (coef n (Fin.tail s) i))

/-- **The chain fields**: `chainField n k s = Σ_i exp(-2 s_i) (coef n s i)_k e_i`. -/
noncomputable def chainField (n : ℕ) (k : Fin 3) (s : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.exp (-2 * s i) * coef m a b c d n s i k

variable {m a b c d}

@[simp] theorem coef_zero (n : ℕ) (s : Fin (n + 1) → ℝ) : coef m a b c d (n + 1) s 0 = H := rfl

@[simp] theorem coef_succ (n : ℕ) (s : Fin (n + 1) → ℝ) (i : Fin n) :
    coef m a b c d (n + 1) s i.succ
      = dil (Real.exp (m * s 0)) (push a b c d (coef m a b c d n (Fin.tail s) i)) := rfl

theorem contDiff_coord {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun s : Fin n → ℝ => s i) := by
  fun_prop

theorem contDiff_exp_coord {n : ℕ} (r : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (fun s : Fin n → ℝ => Real.exp (r * s i)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_coord i))

theorem contDiff_tail (n : ℕ) : ContDiff ℝ ∞ (fun s : Fin (n + 1) → ℝ => Fin.tail s) :=
  contDiff_pi.mpr fun i => contDiff_coord i.succ

/-- The coefficients are smooth (they are entire). -/
theorem contDiff_coef : ∀ (n : ℕ) (i : Fin n) (k : Fin 3),
    ContDiff ℝ ∞ (fun s => coef m a b c d n s i k)
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, k => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_const
    · have hq : ∀ r, ContDiff ℝ ∞ (fun s : Fin (n + 1) → ℝ =>
          push a b c d (coef m a b c d n (Fin.tail s) j) r) := by
        intro r
        simp only [push_eq_sum]
        exact ContDiff.sum fun l _ =>
          contDiff_const.mul ((contDiff_coef n j l).comp (contDiff_tail n))
      have he : ContDiff ℝ ∞ (fun s : Fin (n + 1) → ℝ => Real.exp (m * s 0)) :=
        contDiff_exp_coord _ 0
      have he' : ContDiff ℝ ∞ (fun s : Fin (n + 1) → ℝ => (Real.exp (m * s 0))⁻¹) :=
        he.inv fun s => (Real.exp_pos _).ne'
      simp only [coef_succ]
      fin_cases k
      · exact he.mul (hq 0)
      · exact hq 1
      · exact he'.mul (hq 2)

theorem contDiff_chainField (n : ℕ) (k : Fin 3) : ContDiff ℝ ∞ (chainField m a b c d n k) :=
  contDiff_pi.mpr fun i =>
    (contDiff_exp_coord (-2) i).mul (contDiff_coef n i k)

end Paths

end ConservationLaws
