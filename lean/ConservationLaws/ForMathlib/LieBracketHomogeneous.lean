/-
The Lie bracket of homogeneous vector fields.

A vector field `V` on a real normed space is homogeneous of degree `n` along the factor `t` if
`V (t • x) = t ^ n • V x` for all `x`. For `t ≠ 0` the derivative is then homogeneous of degree
`n - 1`, and the bracket of fields of degrees `n` and `n'` is homogeneous of degree `n + n' - 1`.

* `VectorField.fderiv_smul_of_homogeneous`: `DV(t x) = t^(n-1) DV(x)`;
* `VectorField.lieBracket_smul_of_homogeneous`: `[V, W](t x) = t^(n+n'-1) [V, W](x)`.
-/
import Mathlib.Analysis.Calculus.VectorField

namespace VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `V (t • x) = t ^ n • V x` for all `x`, with `t ≠ 0` and `1 ≤ n`, then
`DV(t • x) = t ^ (n - 1) • DV(x)`. -/
theorem fderiv_smul_of_homogeneous {V : E → E} {n : ℕ} (hn : 1 ≤ n) (hV : Differentiable ℝ V)
    {t : ℝ} (ht : t ≠ 0) (hVt : ∀ x, V (t • x) = t ^ n • V x) (x : E) :
    fderiv ℝ V (t • x) = t ^ (n - 1) • fderiv ℝ V x := by
  have h1 : HasFDerivAt (fun x => V (t • x))
      ((fderiv ℝ V (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    (hV _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 : HasFDerivAt (fun x => t ^ n • V x) (t ^ n • fderiv ℝ V x) x :=
    (hV x).hasFDerivAt.const_smul _
  have e : (fun x => V (t • x)) = fun x => t ^ n • V x := funext hVt
  rw [e] at h1
  have key := h1.unique h2
  ext v
  have hv := DFunLike.congr_fun key (t⁻¹ • v)
  have hid : (t • ContinuousLinearMap.id ℝ E) (t⁻¹ • v) = v := by
    rw [IsSMulApply.smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ ht,
      one_smul]
  rw [ContinuousLinearMap.comp_apply, hid, IsSMulApply.smul_apply, map_smul] at hv
  rw [hv, IsSMulApply.smul_apply, smul_smul]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, mul_assoc, mul_inv_cancel₀ ht, mul_one]

/-- **The bracket of homogeneous fields is homogeneous**: if `V (t • x) = t ^ n • V x` and
`W (t • x) = t ^ n' • W x` for all `x`, with `t ≠ 0` and `1 ≤ n, n'`, then
`[V, W](t • x) = t ^ (n + n' - 1) • [V, W](x)`. -/
theorem lieBracket_smul_of_homogeneous {V W : E → E} {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hV : Differentiable ℝ V) (hW : Differentiable ℝ W) {t : ℝ} (ht : t ≠ 0)
    (hVt : ∀ x, V (t • x) = t ^ n • V x) (hWt : ∀ x, W (t • x) = t ^ n' • W x) (x : E) :
    lieBracket ℝ V W (t • x) = t ^ (n + n' - 1) • lieBracket ℝ V W x := by
  rw [lieBracket_eq]
  dsimp only
  rw [fderiv_smul_of_homogeneous hn hV ht hVt,
    fderiv_smul_of_homogeneous hn' hW ht hWt, hVt, hWt]
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n' = b + 1 := ⟨n' - 1, by omega⟩
  simp only [IsSMulApply.smul_apply, map_smul, smul_smul, smul_sub, Nat.add_sub_cancel,
    ← pow_add]
  rw [show a + 1 + (b + 1) - 1 = a + 1 + b by omega, show b + 1 + a = a + 1 + b by omega]

end VectorField
