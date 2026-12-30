/-
Fields of the form `Σ_i exp(-2 s_i) f_i(s) e_i` and their brackets with the field
`G₀ = Σ_i exp(-2 s_i) e_i`, restricted to the diagonal `s = (σ, …, σ)` (blueprint B3, with the
Wronskian argument replaced by an evaluation at one point of the diagonal).

* `wf f s = (exp(-2 s_i) f_i(s))_i`; `lieBracket_wf`: `[G₀, wf f] = wf (G₀ f)` with
  `G₀ f = dirD G₀ f` the derivative along `G₀`;
* `dirD_diag`: `G₀` is tangent to the diagonal, `(G₀ F)(σ, …, σ) = exp(-2σ) (F ∘ diag)'(σ)`;
* `iterate_dop_expSum`: the operator `D = exp(-2σ) d/dσ` on sums of exponentials,
  `D^k (Σ_j c_j e^{ν_j σ}) = Σ_j c_j ν_j(ν_j - 2)⋯(ν_j - 2k + 2) e^{(ν_j - 2k)σ}`;
* `det_fallP_ne_zero`: the matrix `(ν_i(ν_i - 2)⋯(ν_i - 2k + 2))_{i,k}` is invertible for
  distinct `ν_i` (it is a Vandermonde matrix in the monic basis of falling products).
-/
import ConservationLaws.Paths.ChainField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ConservationLaws

namespace Paths

open VectorField Polynomial
open scoped ContDiff

variable {n : ℕ}

/-- The derivative of a function along a vector field. -/
noncomputable def dirD (V : (Fin n → ℝ) → (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ := fun s => fderiv ℝ F s (V s)

theorem contDiff_dirD {V : (Fin n → ℝ) → (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (hV : ContDiff ℝ ∞ V) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dirD V F) :=
  (hF.fderiv_right (by simp)).clm_apply hV

theorem contDiff_iterate_dirD {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : ContDiff ℝ ∞ V)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) : ContDiff ℝ ∞ ((dirD V)^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_dirD hV ih

/-- The field `(exp(-2 s_i) f_i(s))_i`. -/
noncomputable def wf (f : Fin n → (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  fun s i => Real.exp (-2 * s i) * f i s

/-- `G₀ = (exp(-2 s_i))_i`. -/
noncomputable def G0 : (Fin n → ℝ) → (Fin n → ℝ) := fun s i => Real.exp (-2 * s i)

theorem G0_eq_wf : (G0 : (Fin n → ℝ) → (Fin n → ℝ)) = wf fun _ _ => 1 := by
  funext s i; simp [G0, wf]

theorem contDiff_G0 : ContDiff ℝ ∞ (G0 : (Fin n → ℝ) → (Fin n → ℝ)) :=
  contDiff_pi.mpr fun i => contDiff_exp_coord (-2) i

theorem hasFDerivAt_wf_apply {f : Fin n → (Fin n → ℝ) → ℝ} {s : Fin n → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) s) (i : Fin n) :
    HasFDerivAt (fun s => Real.exp (-2 * s i) * f i s)
      (Real.exp (-2 * s i) • fderiv ℝ (f i) s
        + f i s • (Real.exp (-2 * s i) • ((-2 : ℝ) • ContinuousLinearMap.proj i))) s := by
  have h1 : HasFDerivAt (fun s : Fin n → ℝ => Real.exp (-2 * s i))
      (Real.exp (-2 * s i) • ((-2 : ℝ) • ContinuousLinearMap.proj i)) s :=
    ((hasFDerivAt_apply i s).const_smul (-2 : ℝ)).exp
  exact h1.mul (hf i).hasFDerivAt

theorem fderiv_wf_apply {f : Fin n → (Fin n → ℝ) → ℝ} {s : Fin n → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) s) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (wf f) s v i
      = Real.exp (-2 * s i) * fderiv ℝ (f i) s v + f i s * (Real.exp (-2 * s i) * (-2 * v i)) := by
  have hpi : HasFDerivAt (wf f) (ContinuousLinearMap.pi fun i =>
      Real.exp (-2 * s i) • fderiv ℝ (f i) s
        + f i s • (Real.exp (-2 * s i) • ((-2 : ℝ) • ContinuousLinearMap.proj i))) s :=
    hasFDerivAt_pi.2 fun i => hasFDerivAt_wf_apply hf i
  rw [hpi.fderiv]
  simp [smul_eq_mul]

/-- **`[G₀, wf f] = wf (G₀ f)`.** -/
theorem lieBracket_wf {f : Fin n → (Fin n → ℝ) → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) :
    lieBracket ℝ G0 (wf f) = wf fun i => dirD G0 (f i) := by
  funext s
  funext i
  have h1 : ∀ i : Fin n, DifferentiableAt ℝ ((fun _ _ => (1 : ℝ)) i : (Fin n → ℝ) → ℝ) s :=
    fun i => differentiableAt_const _
  rw [lieBracket, Pi.sub_apply, fderiv_wf_apply (fun i => hf i s), G0_eq_wf,
    fderiv_wf_apply h1]
  have h0 : fderiv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) s = 0 := fderiv_const_apply _
  simp only [h0, wf, dirD]
  simp
  ring

theorem iterate_lieBracket_wf {f : Fin n → (Fin n → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (k : ℕ) : (lieBracket ℝ G0)^[k] (wf f) = wf fun i => (dirD G0)^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, lieBracket_wf]
    · simp only [Function.iterate_succ_apply']
    · intro i
      exact (contDiff_iterate_dirD contDiff_G0 (hf i) k).differentiable (by simp)

/-- The diagonal `σ ↦ (σ, …, σ)`. -/
def diag (σ : ℝ) : Fin n → ℝ := fun _ => σ

/-- The operator `D = exp(-2σ) d/dσ`. -/
noncomputable def dop (g : ℝ → ℝ) : ℝ → ℝ := fun σ => Real.exp (-2 * σ) * deriv g σ

/-- **`G₀` is tangent to the diagonal**: `(G₀ F)(σ, …, σ) = exp(-2σ) (F ∘ diag)'(σ)`. -/
theorem dirD_diag {F : (Fin n → ℝ) → ℝ} (hF : Differentiable ℝ F) (σ : ℝ) :
    dirD G0 F (diag σ) = dop (F ∘ diag) σ := by
  have hδ : HasDerivAt (diag (n := n)) (fun _ => (1 : ℝ)) σ :=
    hasDerivAt_pi.2 fun _ => hasDerivAt_id σ
  have h := (hF (diag σ)).hasFDerivAt.comp_hasDerivAt σ hδ
  rw [dop, h.deriv, dirD]
  have e : G0 (diag σ) = Real.exp (-2 * σ) • (fun _ => (1 : ℝ) : Fin n → ℝ) := by
    funext i; simp [G0, diag]
  rw [e, map_smul, smul_eq_mul]

theorem iterate_dirD_diag {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ((dirD G0)^[k] F) ∘ diag = dop^[k] (F ∘ diag) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext σ
    exact dirD_diag ((contDiff_iterate_dirD contDiff_G0 hF k).differentiable (by simp)) σ

/-- The falling product `ν (ν - 2) ⋯ (ν - 2k + 2)`. -/
noncomputable def fall (k : ℕ) (ν : ℝ) : ℝ := ∏ l ∈ Finset.range k, (ν - 2 * l)

/-- A finite sum of exponentials. -/
noncomputable def expSum (N : ℕ) (c ν : ℕ → ℝ) : ℝ → ℝ :=
  fun σ => ∑ j ∈ Finset.range N, c j * Real.exp (ν j * σ)

theorem dop_expSum (N : ℕ) (c ν : ℕ → ℝ) :
    dop (expSum N c ν) = expSum N (fun j => c j * ν j) (fun j => ν j - 2) := by
  funext σ
  have hd : HasDerivAt (expSum N c ν) (∑ j ∈ Finset.range N, c j * (Real.exp (ν j * σ) * ν j))
      σ := by
    unfold expSum
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact ((((hasDerivAt_id σ).const_mul (ν j)).exp).const_mul (c j)).congr_deriv (by simp)
  rw [dop, hd.deriv, expSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (ν j - 2) * σ = -2 * σ + ν j * σ by ring, Real.exp_add]
  ring

theorem iterate_dop_expSum (N : ℕ) (c ν : ℕ → ℝ) (k : ℕ) :
    dop^[k] (expSum N c ν) = expSum N (fun j => c j * fall k (ν j)) (fun j => ν j - 2 * k) := by
  induction k with
  | zero => simp [fall]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, dop_expSum]
    congr 1
    · funext j; simp [fall, Finset.prod_range_succ]; ring
    · funext j; push_cast; ring

/-- The falling product as a monic polynomial of degree `k`. -/
noncomputable def fallP (k : ℕ) : ℝ[X] := ∏ l ∈ Finset.range k, (X - C (2 * (l : ℝ)))

theorem fallP_eval (k : ℕ) (ν : ℝ) : (fallP k).eval ν = fall k ν := by
  simp [fallP, fall, eval_prod]

theorem fallP_monic (k : ℕ) : (fallP k).Monic :=
  monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _

theorem fallP_natDegree (k : ℕ) : (fallP k).natDegree = k := by
  rw [fallP, natDegree_prod_of_monic _ _ fun l _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun l _ => natDegree_X_sub_C _]
  simp

/-- **The falling-product Vandermonde matrix is invertible** for distinct nodes. -/
theorem det_fall_ne_zero {N : ℕ} {ν : Fin N → ℝ} (hν : Function.Injective ν) :
    (Matrix.of fun i k : Fin N => fall k (ν i)).det ≠ 0 := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde ν (fun k => fallP k)
    (fun k => fallP_natDegree k) (fun k => fallP_monic k)
  simp only [fallP_eval] at h
  rw [← h]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hν

end Paths

end ConservationLaws
