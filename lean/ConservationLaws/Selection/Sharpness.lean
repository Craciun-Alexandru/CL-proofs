/-
An example where the sharpness changes: Appendix `sec:app-selection`, subsection "The derivative
of the sharpness" (sections/appendix/i-selection.tex), and the paragraph "An example where the
sharpness changes" of Section `sec:selection` (sections/selection.tex).

The network is the chain `(1,1,1,1)` of equation `eq:radical`, `σ(z) = z/√(1+z²)`,
`f_θ(x) = A x/√(1 + B x²)`, `A = uvw`, `B = u²(1+v²)` (`ChainExample.lean`), with the two
observations `F = (f_θ(1), f_θ(2))` and `θ_* = (1,1,1)`.

* `grad_F`: `∇F_x = c_x (∇A - b_x ∇B)` with `c_x = x/√(1+Bx²)`, `b_x = A c_x²/2`.
* `linearIndependent_grad_F`: the two gradients are independent at `θ_*`.
* `inner_zt_X`, `inner_zt_Y`, `eq_smul_zt`: `z = (-1,2,-1)` spans the orthogonal complement of
  `∇A(θ_*)`, `∇B(θ_*)`, the tangent space of `ℳ = {A = 1, B = 2}` at `θ_*`.
* `hasDerivAt_Xf_line`, `hasDerivAt_Yf_line`: `D_z∇A = -z`, `D_z∇B = (4,0,0)` at `θ_*`.
* `gram_θ1`, `hasDerivAt_gram`: `G(θ_*) = [[3,6],[6,20]]`, `D_zG(θ_*) = [[0,4],[4,32]]`.
* `hasDerivAt_cx_line`, `hasDerivAt_bx_line`: `c_x`, `b_x` have derivative zero along `z`.
* `ent_pos`, `hasDerivAt_ent`, `ent_deriv_neg`: the entries of `DF DFᵀ` at `θ_*` are positive and
  their derivatives along `z` are `c_x c_x' (-4(b_x + b_x') + 32 b_x b_x') < 0`.
* `lamMax`, `lamMax_charpoly`, `rayleigh_le_lamMax`: the largest eigenvalue of a symmetric
  `2 × 2` matrix.
* `sharpness_deriv_neg`: **the derivative at `s = 0` of the largest eigenvalue of
  `DF DFᵀ(θ_* + s z)` is strictly negative.**

"Derivative along `z`" is the derivative at `s = 0` along the line `θ_* + s z`. Not formalized:
that the curve of limits of Theorem `thm:gap` is tangent to `z` (it lies in `ℳ`, whose tangent
space is `ℝ z`), and that at interpolation `DFᵀDF` is the Hessian of the unweighted loss with
the same largest eigenvalue as `DF DFᵀ`.
-/
import ConservationLaws.ChainExample
import ConservationLaws.Selection.Defs

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open ChainExample

namespace Selection

namespace Sharpness

/-! ### The tangent direction -/

/-- The vector `z = (-1, 2, -1)`. -/
noncomputable def zt : CP := mk (-1) 2 (-1)

/-- `z ⟂ ∇A(θ_*)`. -/
theorem inner_zt_X : ⟪zt, Xf θ1⟫ = 0 := by
  rw [Xf_θ1, inner3]; simp [zt]; norm_num

/-- `z ⟂ ∇B(θ_*)`. -/
theorem inner_zt_Y : ⟪zt, Yf θ1⟫ = 0 := by
  rw [Yf_θ1, inner3]; simp [zt]; norm_num

/-- Every vector orthogonal to `∇A(θ_*)` and `∇B(θ_*)` is a multiple of `z`: the tangent space
of `ℳ` at `θ_*` is spanned by `z`. -/
theorem eq_smul_zt {ξ : CP} (hX : ⟪ξ, Xf θ1⟫ = 0) (hY : ⟪ξ, Yf θ1⟫ = 0) :
    ξ = (-cu ξ) • zt := by
  rw [Xf_θ1, inner3] at hX
  rw [Yf_θ1, inner3] at hY
  simp only [cu_mk, cv_mk, cw_mk] at hX hY
  refine ext3 ?_ ?_ ?_ <;>
    simp only [cu_smul, cv_smul, cw_smul, zt, cu_mk, cv_mk, cw_mk] <;> linarith

theorem neg_zt : -zt = mk 1 (-2) 1 := by
  rw [← neg_one_smul ℝ zt]
  refine ext3 ?_ ?_ ?_ <;>
    simp only [cu_smul, cv_smul, cw_smul, zt, cu_mk, cv_mk, cw_mk] <;> norm_num

theorem cu_line (s : ℝ) : cu (θ1 + s • zt) = 1 - s := by simp [θ1, zt]; ring
theorem cv_line (s : ℝ) : cv (θ1 + s • zt) = 1 + 2 * s := by simp [θ1, zt]; ring
theorem cw_line (s : ℝ) : cw (θ1 + s • zt) = 1 - s := by simp [θ1, zt]; ring

theorem line_zero : θ1 + (0 : ℝ) • zt = θ1 := by simp

/-! ### Derivatives along the line -/

theorem mk_eq (x y z : ℝ) : mk x y z = x • mk 1 0 0 + y • mk 0 1 0 + z • mk 0 0 1 := by
  refine ext3 ?_ ?_ ?_ <;> simp

theorem hasDerivAt_mk {f g k : ℝ → ℝ} {f' g' k' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun s => mk (f s) (g s) (k s)) (mk f' g' k') t := by
  have h := ((hf.smul_const (mk 1 0 0)).add (hg.smul_const (mk 0 1 0))).add
    (hk.smul_const (mk 0 0 1))
  rw [mk_eq f' g' k']
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  exact mk_eq _ _ _

/-- **`D_z∇A = -z` at `θ_*`.** -/
theorem hasDerivAt_Xf_line : HasDerivAt (fun s : ℝ => Xf (θ1 + s • zt)) (-zt) 0 := by
  rw [neg_zt]
  have e : (fun s : ℝ => Xf (θ1 + s • zt)) = fun s : ℝ =>
      mk (1 + 1 * s + (-2) * s ^ 2 + 0 * s ^ 3) (1 + (-2) * s + 1 * s ^ 2 + 0 * s ^ 3)
        (1 + 1 * s + (-2) * s ^ 2 + 0 * s ^ 3) := by
    funext s
    simp only [Xf, cu_line, cv_line, cw_line]
    congr 1 <;> ring
  rw [e]
  exact hasDerivAt_mk (hasDerivAt_cubic _ _ _ _) (hasDerivAt_cubic _ _ _ _)
    (hasDerivAt_cubic _ _ _ _)

/-- **`D_z∇B = (4, 0, 0)` at `θ_*`.** -/
theorem hasDerivAt_Yf_line : HasDerivAt (fun s : ℝ => Yf (θ1 + s • zt)) (mk 4 0 0) 0 := by
  have e : (fun s : ℝ => Yf (θ1 + s • zt)) = fun s : ℝ =>
      mk (4 + 4 * s + 0 * s ^ 2 + (-8) * s ^ 3) (2 + 0 * s + (-6) * s ^ 2 + 4 * s ^ 3)
        (0 + 0 * s + 0 * s ^ 2 + 0 * s ^ 3) := by
    funext s
    simp only [Yf, cu_line, cv_line]
    congr 1 <;> ring
  rw [e]
  exact hasDerivAt_mk (hasDerivAt_cubic _ _ _ _) (hasDerivAt_cubic _ _ _ _)
    (hasDerivAt_cubic _ _ _ _)

/-- The derivative along `z` of a function which is differentiable at `θ_*`. -/
theorem hasDerivAt_line_of_hasFDerivAt {g : CP → ℝ} {L : CP →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ1) : HasDerivAt (fun s : ℝ => g (θ1 + s • zt)) (L zt) 0 := by
  have h1 : HasFDerivAt g L (θ1 + (0 : ℝ) • zt) := by rw [line_zero]; exact hg
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line θ1 zt 0)
  simpa [Function.comp_def] using h2

/-- `A` has derivative zero along `z`. -/
theorem hasDerivAt_A_line : HasDerivAt (fun s : ℝ => A (θ1 + s • zt)) 0 0 := by
  have h := hasDerivAt_line_of_hasFDerivAt (hasGradientAt_A θ1).hasFDerivAt
  rwa [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_zt_X] at h

/-- `B` has derivative zero along `z`. -/
theorem hasDerivAt_B_line : HasDerivAt (fun s : ℝ => B (θ1 + s • zt)) 0 0 := by
  have h := hasDerivAt_line_of_hasFDerivAt (hasGradientAt_B θ1).hasFDerivAt
  rwa [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_zt_Y] at h

/-! ### The coefficients `c_x`, `b_x` -/

/-- `c_x = x/√(1 + B x²)`. -/
noncomputable def cx (c : ℝ) (θ : CP) : ℝ := ac c θ

/-- `b_x = A c_x²/2`. -/
noncomputable def bx (c : ℝ) (θ : CP) : ℝ := A θ * ac c θ ^ 2 / 2

theorem cx_eq (c : ℝ) (θ : CP) : cx c θ = c / Real.sqrt (1 + B θ * c ^ 2) := by
  rw [cx, ac, Sc, mul_comm]

theorem bc_eq (c : ℝ) (θ : CP) : bc c θ = -(cx c θ * bx c θ) := by
  have := (Sc_pos c θ).ne'
  simp only [bc, cx, bx, ac]
  field_simp

/-- **The rows of the differential of `F`**: `∇_θ f_θ(x) = c_x (∇A - b_x ∇B)`. -/
theorem grad_F (θ : CP) (x : CG.Input → ℝ) (o : CG.Output) :
    (CG.family sig ∅).field θ x o
      = cx (x inV) θ • (∇ A θ - bx (x inV) θ • ∇ B θ) := by
  rw [field_eq, bc_eq, gradient_A, gradient_B, cx, smul_sub, smul_smul, neg_smul,
    sub_eq_add_neg]

theorem ac_sq (c : ℝ) (θ : CP) : ac c θ ^ 2 = c ^ 2 / (1 + c ^ 2 * B θ) := by
  rw [ac, div_pow, Sc, Real.sq_sqrt (by have := B_nonneg θ; positivity)]

theorem cx_pos {c : ℝ} (hc : 0 < c) (θ : CP) : 0 < cx c θ := div_pos hc (Sc_pos c θ)

theorem bx_one : bx 1 θ1 = 1 / 6 := by
  rw [bx, ac_sq, A_θ1, B_θ1]; norm_num

theorem bx_two : bx 2 θ1 = 2 / 9 := by
  rw [bx, ac_sq, A_θ1, B_θ1]; norm_num

/-- `c_x` has derivative zero along `z`. -/
theorem hasDerivAt_cx_line (c : ℝ) : HasDerivAt (fun s : ℝ => cx c (θ1 + s • zt)) 0 0 := by
  have hS := hasDerivAt_line_of_hasFDerivAt (hasFDerivAt_Sc c θ1)
  have hS0 : HasDerivAt (fun s : ℝ => Sc c (θ1 + s • zt)) 0 0 := by
    have e : (InnerProductSpace.toDual ℝ CP (Yf θ1)) zt = 0 := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_zt_Y]
    convert hS using 1
    show (0 : ℝ) = (1 / (2 * Sc c θ1)) * (c ^ 2 * (InnerProductSpace.toDual ℝ CP (Yf θ1)) zt)
    rw [e, mul_zero, mul_zero]
  have h := (hasDerivAt_const (0 : ℝ) c).div hS0
    (by rw [line_zero]; exact (Sc_pos c θ1).ne')
  convert h using 1 <;> first | rfl | simp

/-- `b_x` has derivative zero along `z`. -/
theorem hasDerivAt_bx_line (c : ℝ) : HasDerivAt (fun s : ℝ => bx c (θ1 + s • zt)) 0 0 := by
  have h := (hasDerivAt_A_line.mul ((hasDerivAt_cx_line c).pow 2)).div_const 2
  convert h using 1 <;> first | rfl | simp

/-! ### The Gram matrix of `∇A`, `∇B` -/

noncomputable def gAA (θ : CP) : ℝ := ⟪∇ A θ, ∇ A θ⟫
noncomputable def gAB (θ : CP) : ℝ := ⟪∇ A θ, ∇ B θ⟫
noncomputable def gBB (θ : CP) : ℝ := ⟪∇ B θ, ∇ B θ⟫

/-- **`G(θ_*) = [[3, 6], [6, 20]]`.** -/
theorem gram_θ1 : gAA θ1 = 3 ∧ gAB θ1 = 6 ∧ gBB θ1 = 20 := by
  simp only [gAA, gAB, gBB, gradient_A, gradient_B, Xf_θ1, Yf_θ1, inner3, cu_mk, cv_mk, cw_mk]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- **`D_zG(θ_*) = [[0, 4], [4, 32]]`.** -/
theorem hasDerivAt_gram :
    HasDerivAt (fun s : ℝ => gAA (θ1 + s • zt)) 0 0 ∧
    HasDerivAt (fun s : ℝ => gAB (θ1 + s • zt)) 4 0 ∧
    HasDerivAt (fun s : ℝ => gBB (θ1 + s • zt)) 32 0 := by
  have hX := hasDerivAt_Xf_line
  have hY := hasDerivAt_Yf_line
  have v1 : ⟪Xf θ1, -zt⟫ = 0 := by rw [inner_neg_right, real_inner_comm, inner_zt_X, neg_zero]
  have v2 : ⟪-zt, Yf θ1⟫ = 0 := by rw [inner_neg_left, inner_zt_Y, neg_zero]
  have v3 : ⟪Xf θ1, mk 4 0 0⟫ = 4 := by rw [Xf_θ1, inner3]; simp
  have v4 : ⟪Yf θ1, mk 4 0 0⟫ = 16 := by rw [Yf_θ1, inner3]; simp; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := hX.inner ℝ hX
    simp only [line_zero] at h
    rw [v1, real_inner_comm, v1, add_zero] at h
    simpa only [gAA, gradient_A] using h
  · have h := hX.inner ℝ hY
    simp only [line_zero] at h
    rw [v3, v2, add_zero] at h
    simpa only [gAB, gradient_A, gradient_B] using h
  · have h := hY.inner ℝ hY
    simp only [line_zero] at h
    rw [v4, real_inner_comm, v4, show (16 : ℝ) + 16 = 32 by norm_num] at h
    simpa only [gBB, gradient_B] using h

/-! ### The entries of `DF DFᵀ` -/

/-- The entry `⟨∇F_x, ∇F_x'⟩` of `DF DFᵀ`, for the inputs `c`, `c'`. -/
noncomputable def ent (c c' : ℝ) (θ : CP) : ℝ :=
  ⟪(CG.family sig ∅).field θ (fun _ => c) outV, (CG.family sig ∅).field θ (fun _ => c') outV⟫

theorem ent_eq (c c' : ℝ) (θ : CP) :
    ent c c' θ = cx c θ * cx c' θ
      * (gAA θ - (bx c θ + bx c' θ) * gAB θ + bx c θ * bx c' θ * gBB θ) := by
  simp only [ent, grad_F, gAA, gAB, gBB, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, RCLike.conj_to_real, real_inner_comm (∇ A θ) (∇ B θ)]
  ring

theorem ent_comm (c c' : ℝ) (θ : CP) : ent c c' θ = ent c' c θ := real_inner_comm _ _

/-- **The derivative of an entry of `DF DFᵀ` along `z` at `θ_*`** is
`c_x c_x' (-4 (b_x + b_x') + 32 b_x b_x')`. -/
theorem hasDerivAt_ent (c c' : ℝ) :
    HasDerivAt (fun s : ℝ => ent c c' (θ1 + s • zt))
      (cx c θ1 * cx c' θ1 * (-4 * (bx c θ1 + bx c' θ1) + 32 * (bx c θ1 * bx c' θ1))) 0 := by
  obtain ⟨hAA, hAB, hBB⟩ := hasDerivAt_gram
  have h := ((hasDerivAt_cx_line c).mul (hasDerivAt_cx_line c')).mul
    ((hAA.sub (((hasDerivAt_bx_line c).add (hasDerivAt_bx_line c')).mul hAB)).add
      (((hasDerivAt_bx_line c).mul (hasDerivAt_bx_line c')).mul hBB))
  convert h using 1
  · funext s; exact ent_eq c c' _
  · simp only [line_zero, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    ring

/-- The entries of `DF DFᵀ` at `θ_*` are positive, for the inputs `1`, `2`. -/
theorem ent_pos : 0 < ent 1 1 θ1 ∧ 0 < ent 1 2 θ1 ∧ 0 < ent 2 2 θ1 := by
  obtain ⟨hAA, hAB, hBB⟩ := gram_θ1
  have h1 := cx_pos (c := 1) one_pos θ1
  have h2 := cx_pos (c := 2) two_pos θ1
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [ent_eq, hAA, hAB, hBB]
    simp only [bx_one, bx_two]
    first
      | exact mul_pos (mul_pos h1 h1) (by norm_num)
      | exact mul_pos (mul_pos h1 h2) (by norm_num)
      | exact mul_pos (mul_pos h2 h2) (by norm_num)

/-- The derivatives along `z` of the entries of `DF DFᵀ` at `θ_*` are negative. -/
theorem ent_deriv_neg :
    cx 1 θ1 * cx 1 θ1 * (-4 * (bx 1 θ1 + bx 1 θ1) + 32 * (bx 1 θ1 * bx 1 θ1)) < 0 ∧
    cx 1 θ1 * cx 2 θ1 * (-4 * (bx 1 θ1 + bx 2 θ1) + 32 * (bx 1 θ1 * bx 2 θ1)) < 0 ∧
    cx 2 θ1 * cx 2 θ1 * (-4 * (bx 2 θ1 + bx 2 θ1) + 32 * (bx 2 θ1 * bx 2 θ1)) < 0 := by
  have h1 := cx_pos (c := 1) one_pos θ1
  have h2 := cx_pos (c := 2) two_pos θ1
  simp only [bx_one, bx_two]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos h1 h1) (by norm_num),
    mul_neg_of_pos_of_neg (mul_pos h1 h2) (by norm_num),
    mul_neg_of_pos_of_neg (mul_pos h2 h2) (by norm_num)⟩

/-- The two rows of `DF` are independent at `θ_*`. -/
theorem linearIndependent_grad_F (o : CG.Output) :
    LinearIndependent ℝ ![(CG.family sig ∅).field θ1 (fun _ => 1) o,
      (CG.family sig ∅).field θ1 (fun _ => 2) o] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := cx_pos (c := 1) one_pos θ1
  have h2 := cx_pos (c := 2) two_pos θ1
  rw [grad_F, grad_F, gradient_A, gradient_B, Xf_θ1, Yf_θ1, bx_one, bx_two] at hab
  have hv := congrArg cv hab
  have hw := congrArg cw hab
  have z0 : cv (0 : CP) = 0 := Graph.weight_zero _ _
  have z1 : cw (0 : CP) = 0 := Graph.weight_zero _ _
  simp only [cv_add, cw_add, cv_smul, cw_smul, cv_sub, cw_sub, cv_mk, cw_mk, z0, z1] at hv hw
  have hb : b * cx 2 θ1 = 0 := by linarith
  have ha : a * cx 1 θ1 = 0 := by linarith
  exact ⟨(mul_eq_zero.mp ha).resolve_right h1.ne', (mul_eq_zero.mp hb).resolve_right h2.ne'⟩

/-! ### The largest eigenvalue of a symmetric `2 × 2` matrix -/

/-- The largest eigenvalue of `[[p, q], [q, r]]`. -/
noncomputable def lamMax (p q r : ℝ) : ℝ := (p + r + Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)) / 2

/-- `lamMax` is a root of the characteristic polynomial of `[[p, q], [q, r]]`. -/
theorem lamMax_charpoly (p q r : ℝ) :
    lamMax p q r ^ 2 - (p + r) * lamMax p q r + (p * r - q ^ 2) = 0 := by
  have h := Real.sq_sqrt (show 0 ≤ (p - r) ^ 2 + 4 * q ^ 2 by positivity)
  unfold lamMax
  nlinarith [h]

/-- `lamMax` bounds the Rayleigh quotient: `p a² + 2 q a b + r b² ≤ lamMax · (a² + b²)`.
Together with `lamMax_charpoly`: `lamMax` is the largest eigenvalue. -/
theorem rayleigh_le_lamMax (p q r a b : ℝ) :
    p * a ^ 2 + 2 * q * a * b + r * b ^ 2 ≤ lamMax p q r * (a ^ 2 + b ^ 2) := by
  have hd0 := Real.sqrt_nonneg ((p - r) ^ 2 + 4 * q ^ 2)
  have h := Real.sq_sqrt (show 0 ≤ (p - r) ^ 2 + 4 * q ^ 2 by positivity)
  set d := Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)
  have key : 0 ≤ (d - (p - r)) * a ^ 2 - 4 * q * a * b + (d + (p - r)) * b ^ 2 := by
    rcases hd0.eq_or_lt with h0 | hpos
    · have hz : (p - r) ^ 2 + 4 * q ^ 2 = 0 := by rw [← h, ← h0]; ring
      have hq : q = 0 := by nlinarith [sq_nonneg (p - r), sq_nonneg q]
      have he : p - r = 0 := by nlinarith [sq_nonneg (p - r), sq_nonneg q]
      rw [← h0, hq, he]; simp
    · have h2 : 0 ≤ 2 * d * ((d - (p - r)) * a ^ 2 - 4 * q * a * b + (d + (p - r)) * b ^ 2) := by
        have e : 2 * d * ((d - (p - r)) * a ^ 2 - 4 * q * a * b + (d + (p - r)) * b ^ 2)
            = ((d + (p - r)) * b - 2 * q * a) ^ 2 + ((d - (p - r)) * a - 2 * q * b) ^ 2
              + (d ^ 2 - ((p - r) ^ 2 + 4 * q ^ 2)) * (a ^ 2 + b ^ 2) := by ring
        rw [e, h]
        have := sq_nonneg ((d + (p - r)) * b - 2 * q * a)
        have := sq_nonneg ((d - (p - r)) * a - 2 * q * b)
        simp only [sub_self, zero_mul, add_zero]
        positivity
      exact nonneg_of_mul_nonneg_right h2 (by positivity)
  unfold lamMax
  nlinarith [key]

/-- If `p`, `q`, `r` have negative derivatives at `t` and `q t > 0`, the largest eigenvalue of
`[[p, q], [q, r]]` has a negative derivative at `t`. -/
theorem lamMax_deriv_neg {p q r : ℝ → ℝ} {p' q' r' t : ℝ} (hp : HasDerivAt p p' t)
    (hq : HasDerivAt q q' t) (hr : HasDerivAt r r' t) (hp' : p' < 0) (hq' : q' < 0)
    (hr' : r' < 0) (hqt : 0 < q t) :
    ∃ d, d < 0 ∧ HasDerivAt (fun s => lamMax (p s) (q s) (r s)) d t := by
  have hR : HasDerivAt (fun s => (p s - r s) ^ 2 + 4 * q s ^ 2)
      (2 * (p t - r t) * (p' - r') + 8 * q t * q') t := by
    have h := ((hp.sub hr).pow 2).add ((hq.pow 2).const_mul 4)
    convert h using 1
    simp
    ring
  have hpos : 0 < (p t - r t) ^ 2 + 4 * q t ^ 2 := by positivity
  have hS := hR.sqrt hpos.ne'
  have h := ((hp.add hr).add hS).div_const 2
  refine ⟨_, ?_, h⟩
  have hd := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  set d := Real.sqrt ((p t - r t) ^ 2 + 4 * q t ^ 2)
  have habs : |p t - r t| ≤ d := Real.abs_le_sqrt (by nlinarith [sq_nonneg (q t)])
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have h1 : p' * (d + (p t - r t)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp'.le (by linarith)
  have h2 : r' * (d - (p t - r t)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr'.le (by linarith)
  have h3 : q t * q' < 0 := mul_neg_of_pos_of_neg hqt hq'
  have h4 : (2 * (p t - r t) * (p' - r') + 8 * q t * q') / (2 * d) < -(p' + r') := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [h1, h2, h3]
  linarith

/-! ### The sharpness -/

/-- **The derivative of the sharpness** (Appendix `sec:app-selection`): the largest eigenvalue
of `DF DFᵀ` at `θ_* + s z`, for `F = (f_θ(1), f_θ(2))`, `θ_* = (1,1,1)`, `z = (-1,2,-1)`, has
a strictly negative derivative at `s = 0`. -/
theorem sharpness_deriv_neg :
    ∃ d, d < 0 ∧ HasDerivAt (fun s : ℝ => lamMax (ent 1 1 (θ1 + s • zt))
      (ent 1 2 (θ1 + s • zt)) (ent 2 2 (θ1 + s • zt))) d 0 := by
  obtain ⟨n11, n12, n22⟩ := ent_deriv_neg
  refine lamMax_deriv_neg (hasDerivAt_ent 1 1) (hasDerivAt_ent 1 2) (hasDerivAt_ent 2 2)
    n11 n12 n22 ?_
  rw [line_zero]
  exact ent_pos.2.1

end Sharpness

end Selection

end ConservationLaws
