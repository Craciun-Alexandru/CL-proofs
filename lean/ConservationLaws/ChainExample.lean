/-
The example after Theorem `an-main` (sections/appendix/c2-analytic.tex, paragraph after the
statement; main text, paragraph "Kernel versus laws"): the chain `(1,1,1,1)` without biases with
the activation `σ(z) = z/√(1+z²)`.

With the weights `u, v, w` the chain computes `w v u x / √(1 + u²(1+v²) x²)`. Put `A = w v u`,
`B = u²(1+v²)`, `X = ∇A`, `Y = ∇B`. Then every field `∇_θ f_θ(x)` is a combination of `X` and
`Y`, so the tangent kernel is not zero; but at `(1,1,1)` we have `X = (1,1,1)`, `Y = (4,2,0)`,
`[X,Y] = (6,2,-6)` (convention `[X,Y] = DY X - DX Y`, which is Mathlib's), the determinant is
`8`, and the Lie rank is `3 = D`. Hence the chain has no nonconstant conservation law.

Everything is done on the parameter space of the graph `layered ![1,1,1,1] False`, with the
coordinates `u = w_{01}`, `v = w_{12}`, `w = w_{23}` (the weights of the three edges).
-/
import ConservationLaws.NoLaw
import ConservationLaws.SubNetwork
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module VectorField

namespace ChainExample

/-! ### A general fact on brackets of combinations with variable coefficients -/

section abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `[aX + bY, cX + dY] ≡ (ad - bc) [X, Y]` modulo the span of `X` and `Y`, for functions
`a, b, c, d`. -/
theorem lieBracket_combo {X Y : E → E} {a b c d : E → ℝ} {p : E}
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hc : DifferentiableAt ℝ c p) (hd : DifferentiableAt ℝ d p) :
    lieBracket ℝ (fun q => a q • X q + b q • Y q) (fun q => c q • X q + d q • Y q) p
        - (a p * d p - b p * c p) • lieBracket ℝ X Y p
      ∈ Submodule.span ℝ {X p, Y p} := by
  have h1 := ((ha.hasFDerivAt.smul hX.hasFDerivAt).add (hb.hasFDerivAt.smul hY.hasFDerivAt))
  have h2 := ((hc.hasFDerivAt.smul hX.hasFDerivAt).add (hd.hasFDerivAt.smul hY.hasFDerivAt))
  have e1 : fderiv ℝ (fun q => a q • X q + b q • Y q) p = _ := h1.fderiv
  have e2 : fderiv ℝ (fun q => c q • X q + d q • Y q) p = _ := h2.fderiv
  rw [lieBracket, lieBracket, e1, e2]
  refine Submodule.mem_span_pair.mpr
    ⟨fderiv ℝ c p (a p • X p + b p • Y p) - fderiv ℝ a p (c p • X p + d p • Y p),
     fderiv ℝ d p (a p • X p + b p • Y p) - fderiv ℝ b p (c p • X p + d p • Y p), ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, map_add, map_smul,
    ContinuousLinearMap.smulRight_apply]
  simp
  module

end abstract

/-! ### The chain -/

/-- The widths `(1,1,1,1)`. -/
abbrev dd : Fin 4 → ℕ := ![1, 1, 1, 1]

theorem dd_eq (ℓ : Fin 4) : dd ℓ = 1 := by fin_cases ℓ <;> rfl

theorem dd_pos (ℓ : Fin 4) : 0 < dd ℓ := by rw [dd_eq]; exact one_pos

/-- The chain `(1,1,1,1)` without biases. -/
abbrev CG : Graph (LayeredVertex dd) := layered dd False

abbrev CP : Type := CG.Param

/-- The vertex of the layer `ℓ`. -/
def vx (ℓ : Fin 4) : LayeredVertex dd := ⟨ℓ, ⟨0, dd_pos ℓ⟩⟩

theorem eq_vx (a : LayeredVertex dd) : a = vx a.1 := by
  obtain ⟨ℓ, k⟩ := a
  have hk : k = ⟨0, dd_pos ℓ⟩ := by
    apply Fin.ext
    have := k.isLt
    have h1 := dd_eq ℓ
    show k.val = 0
    omega
  rw [hk]; rfl

theorem adj_vx (i j : Fin 4) : CG.adj (vx i) (vx j) ↔ i.val + 1 = j.val := Iff.rfl

/-- The coordinates `u, v, w`. -/
noncomputable def cu (θ : CP) : ℝ := Graph.weight θ (vx 0) (vx 1)
noncomputable def cv (θ : CP) : ℝ := Graph.weight θ (vx 1) (vx 2)
noncomputable def cw (θ : CP) : ℝ := Graph.weight θ (vx 2) (vx 3)

/-- The parameter with the coordinates `(x, y, z)`. -/
noncomputable def mk (x y z : ℝ) : CP :=
  Graph.paramOf (G := CG)
    (fun a _ => if a.1 = 0 then x else if a.1 = 1 then y else if a.1 = 2 then z else 0)
    (fun _ => 0)

@[simp] theorem cu_mk (x y z : ℝ) : cu (mk x y z) = x := by
  rw [cu, mk, Graph.weight_paramOf, if_pos (show CG.adj (vx 0) (vx 1) from rfl)]
  simp [vx]

@[simp] theorem cv_mk (x y z : ℝ) : cv (mk x y z) = y := by
  rw [cv, mk, Graph.weight_paramOf, if_pos (show CG.adj (vx 1) (vx 2) from rfl)]
  simp [vx]

@[simp] theorem cw_mk (x y z : ℝ) : cw (mk x y z) = z := by
  rw [cw, mk, Graph.weight_paramOf, if_pos (show CG.adj (vx 2) (vx 3) from rfl)]
  simp [vx]

theorem weight_vx (θ : CP) (i j : Fin 4) :
    Graph.weight θ (vx i) (vx j)
      = if i = 0 ∧ j = 1 then cu θ else if i = 1 ∧ j = 2 then cv θ
        else if i = 2 ∧ j = 3 then cw θ else 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | (rw [Graph.weight_of_not_adj θ (by rw [adj_vx]; decide)]; simp)
    | simp [cu, cv, cw]

/-- Every weight is one of the three coordinates. -/
theorem weight_cases (θ : CP) (a t : LayeredVertex dd) :
    Graph.weight θ a t
      = if a.1 = 0 ∧ t.1 = 1 then cu θ else if a.1 = 1 ∧ t.1 = 2 then cv θ
        else if a.1 = 2 ∧ t.1 = 3 then cw θ else 0 := by
  rw [eq_vx a, eq_vx t]
  exact weight_vx θ a.1 t.1

/-- A parameter is determined by its three coordinates. -/
theorem ext3 {θ ξ : CP} (hu : cu θ = cu ξ) (hv : cv θ = cv ξ) (hw : cw θ = cw ξ) : θ = ξ := by
  refine Graph.ext_weight_bias (fun a t => ?_) (fun v => ?_)
  · rw [weight_cases θ, weight_cases ξ, hu, hv, hw]
  · rw [Graph.bias_of_not_biased θ (layered.withoutBiases dd v),
      Graph.bias_of_not_biased ξ (layered.withoutBiases dd v)]

theorem eq_mk (θ : CP) : θ = mk (cu θ) (cv θ) (cw θ) := ext3 (by simp) (by simp) (by simp)

@[simp] theorem cu_add (θ ξ : CP) : cu (θ + ξ) = cu θ + cu ξ := Graph.weight_add _ _ _ _
@[simp] theorem cv_add (θ ξ : CP) : cv (θ + ξ) = cv θ + cv ξ := Graph.weight_add _ _ _ _
@[simp] theorem cw_add (θ ξ : CP) : cw (θ + ξ) = cw θ + cw ξ := Graph.weight_add _ _ _ _
@[simp] theorem cu_smul (c : ℝ) (θ : CP) : cu (c • θ) = c * cu θ := Graph.weight_smul _ _ _ _
@[simp] theorem cv_smul (c : ℝ) (θ : CP) : cv (c • θ) = c * cv θ := Graph.weight_smul _ _ _ _
@[simp] theorem cw_smul (c : ℝ) (θ : CP) : cw (c • θ) = c * cw θ := Graph.weight_smul _ _ _ _

/-- The inner product in the coordinates. -/
theorem inner3 (ζ ξ : CP) : ⟪ζ, ξ⟫ = cu ζ * cu ξ + cv ζ * cv ξ + cw ζ * cw ξ := by
  rw [eq_mk ζ, eq_mk ξ]
  simp only [cu_mk, cv_mk, cw_mk]
  rw [Graph.inner_eq]
  have hb : ∀ (η : CP) (v : LayeredVertex dd), Graph.bias η v = 0 := fun η v =>
    Graph.bias_of_not_biased η (layered.withoutBiases dd v)
  simp only [hb, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, weight_cases, cu_mk, cv_mk, cw_mk]
  simp [Fin.sum_univ_four, Finset.sum_const, dd_eq]

/-! ### The functions `A`, `B` and the fields `X = ∇A`, `Y = ∇B` -/

/-- `A = w v u`. -/
noncomputable def A (θ : CP) : ℝ := cw θ * cv θ * cu θ

/-- `B = u² (1 + v²)`. -/
noncomputable def B (θ : CP) : ℝ := cu θ ^ 2 * (1 + cv θ ^ 2)

/-- `X = ∇A = (v w, u w, u v)`. -/
noncomputable def Xf (θ : CP) : CP := mk (cv θ * cw θ) (cu θ * cw θ) (cu θ * cv θ)

/-- `Y = ∇B = (2u(1+v²), 2u²v, 0)`. -/
noncomputable def Yf (θ : CP) : CP := mk (2 * cu θ * (1 + cv θ ^ 2)) (2 * cu θ ^ 2 * cv θ) 0

theorem hasFDerivAt_cu (θ : CP) : HasFDerivAt cu (Graph.weightL (G := CG) (vx 0) (vx 1)) θ :=
  Graph.hasFDerivAt_weight _ _ θ
theorem hasFDerivAt_cv (θ : CP) : HasFDerivAt cv (Graph.weightL (G := CG) (vx 1) (vx 2)) θ :=
  Graph.hasFDerivAt_weight _ _ θ
theorem hasFDerivAt_cw (θ : CP) : HasFDerivAt cw (Graph.weightL (G := CG) (vx 2) (vx 3)) θ :=
  Graph.hasFDerivAt_weight _ _ θ

theorem wL01 (ξ : CP) : Graph.weightL (G := CG) (vx 0) (vx 1) ξ = cu ξ := Graph.weightL_apply _ _ _
theorem wL12 (ξ : CP) : Graph.weightL (G := CG) (vx 1) (vx 2) ξ = cv ξ := Graph.weightL_apply _ _ _
theorem wL23 (ξ : CP) : Graph.weightL (G := CG) (vx 2) (vx 3) ξ = cw ξ := Graph.weightL_apply _ _ _

theorem cu_sub (θ ξ : CP) : cu (θ - ξ) = cu θ - cu ξ := by rw [← wL01, map_sub, wL01, wL01]
theorem cv_sub (θ ξ : CP) : cv (θ - ξ) = cv θ - cv ξ := by rw [← wL12, map_sub, wL12, wL12]
theorem cw_sub (θ ξ : CP) : cw (θ - ξ) = cw θ - cw ξ := by rw [← wL23, map_sub, wL23, wL23]

theorem contDiff_cu {n : WithTop ℕ∞} : ContDiff ℝ n cu := Graph.contDiff_weight _ _
theorem contDiff_cv {n : WithTop ℕ∞} : ContDiff ℝ n cv := Graph.contDiff_weight _ _
theorem contDiff_cw {n : WithTop ℕ∞} : ContDiff ℝ n cw := Graph.contDiff_weight _ _

theorem contDiff_mk {n : WithTop ℕ∞} {f g k : CP → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hk : ContDiff ℝ n k) : ContDiff ℝ n fun θ => mk (f θ) (g θ) (k θ) := by
  refine Graph.contDiff_paramOf (fun a v => ?_) (fun v => contDiff_const)
  split_ifs
  · exact hf
  · exact hg
  · exact hk
  · exact contDiff_const

theorem contDiff_A {n : WithTop ℕ∞} : ContDiff ℝ n A := (contDiff_cw.mul contDiff_cv).mul contDiff_cu

theorem contDiff_B {n : WithTop ℕ∞} : ContDiff ℝ n B :=
  (contDiff_cu.pow 2).mul (contDiff_const.add (contDiff_cv.pow 2))

theorem contDiff_Xf {n : WithTop ℕ∞} : ContDiff ℝ n Xf :=
  contDiff_mk (contDiff_cv.mul contDiff_cw) (contDiff_cu.mul contDiff_cw)
    (contDiff_cu.mul contDiff_cv)

theorem contDiff_Yf {n : WithTop ℕ∞} : ContDiff ℝ n Yf :=
  contDiff_mk ((contDiff_const.mul contDiff_cu).mul (contDiff_const.add (contDiff_cv.pow 2)))
    ((contDiff_const.mul (contDiff_cu.pow 2)).mul contDiff_cv) contDiff_const

/-- `X = ∇A`. -/
theorem hasGradientAt_A (θ : CP) : HasGradientAt A (Xf θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_cw θ).mul (hasFDerivAt_cv θ)).mul (hasFDerivAt_cu θ)
  refine h.congr_fderiv ?_
  ext ξ
  rw [InnerProductSpace.toDual_apply_apply, inner3]
  simp [Xf]
  simp only [cu, cv, cw]
  ring

/-- `Y = ∇B`. -/
theorem hasGradientAt_B (θ : CP) : HasGradientAt B (Yf θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := ((hasFDerivAt_cu θ).pow 2).mul (((hasFDerivAt_cv θ).pow 2).const_add 1)
  refine h.congr_fderiv ?_
  ext ξ
  rw [InnerProductSpace.toDual_apply_apply, inner3]
  simp [Yf]
  simp only [cu, cv]
  ring

theorem gradient_A (θ : CP) : ∇ A θ = Xf θ := (hasGradientAt_A θ).gradient

theorem gradient_B (θ : CP) : ∇ B θ = Yf θ := (hasGradientAt_B θ).gradient

/-! ### The calculation at `(1,1,1)` -/

/-- The parameter `(u, v, w) = (1, 1, 1)`. -/
noncomputable def θ1 : CP := mk 1 1 1

/-- `X(1,1,1) = (1,1,1)`. -/
theorem Xf_θ1 : Xf θ1 = mk 1 1 1 := by simp [Xf, θ1]

/-- `Y(1,1,1) = (4,2,0)`. -/
theorem Yf_θ1 : Yf θ1 = mk 4 2 0 := by
  simp only [Yf, θ1, cu_mk, cv_mk]
  norm_num

theorem hasDerivAt_weightL_line {V : CP → CP} (hV : Differentiable ℝ V) (θ ξ : CP)
    (a t : LayeredVertex dd) :
    HasDerivAt (fun s : ℝ => Graph.weightL (G := CG) a t (V (θ + s • ξ)))
      (Graph.weightL (G := CG) a t (fderiv ℝ V θ ξ)) 0 := by
  have h1 : HasFDerivAt V (fderiv ℝ V θ) (θ + (0 : ℝ) • ξ) := by simpa using (hV θ).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line θ ξ 0)
  have h3 := (Graph.weightL (G := CG) a t).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  simpa [Function.comp_def] using h3

theorem hasDerivAt_cubic (c0 c1 c2 c3 : ℝ) :
    HasDerivAt (fun s : ℝ => c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) c1 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul c1).const_add c0).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c2)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul c3)
  convert h using 1
  · funext s; simp
  · simp

/-- `[X, Y](1,1,1) = (6, 2, -6)`, with `[X, Y] = DY X - DX Y`. -/
theorem lieBracket_θ1 : lieBracket ℝ Xf Yf θ1 = mk 6 2 (-6) := by
  have hX : Differentiable ℝ Xf := (contDiff_Xf (n := 1)).differentiable one_ne_zero
  have hY : Differentiable ℝ Yf := (contDiff_Yf (n := 1)).differentiable one_ne_zero
  have key : ∀ (a t : LayeredVertex dd) (c0 c1 c2 c3 e0 e1 e2 e3 : ℝ),
      (∀ s : ℝ, Graph.weightL (G := CG) a t (Yf (θ1 + s • Xf θ1))
        = c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3) →
      (∀ s : ℝ, Graph.weightL (G := CG) a t (Xf (θ1 + s • Yf θ1))
        = e0 + e1 * s + e2 * s ^ 2 + e3 * s ^ 3) →
      Graph.weightL (G := CG) a t (lieBracket ℝ Xf Yf θ1) = c1 - e1 := by
    intro a t c0 c1 c2 c3 e0 e1 e2 e3 h1 h2
    have d1 := hasDerivAt_weightL_line hY θ1 (Xf θ1) a t
    have d2 := hasDerivAt_weightL_line hX θ1 (Yf θ1) a t
    rw [funext h1] at d1
    rw [funext h2] at d2
    rw [lieBracket, map_sub, d1.unique (hasDerivAt_cubic _ _ _ _),
      d2.unique (hasDerivAt_cubic _ _ _ _)]
  refine ext3 ?_ ?_ ?_
  · rw [← wL01, key _ _ 4 8 6 2 1 2 0 0, cu_mk]
    · norm_num
    · intro s; rw [wL01, Xf_θ1]; simp [Yf, θ1]; ring
    · intro s; rw [wL01, Yf_θ1]; simp [Xf, θ1]; ring
  · rw [← wL12, key _ _ 2 6 6 2 1 4 0 0, cv_mk]
    · norm_num
    · intro s; rw [wL12, Xf_θ1]; simp [Yf, θ1]; ring
    · intro s; rw [wL12, Yf_θ1]; simp [Xf, θ1]; ring
  · rw [← wL23, key _ _ 0 0 0 0 1 6 8 0, cw_mk]
    · norm_num
    · intro s; rw [wL23, Xf_θ1]; simp [Yf, θ1]
    · intro s; rw [wL23, Yf_θ1]; simp [Xf, θ1]; ring

/-- The three vectors `(1,1,1)`, `(4,2,0)`, `(6,2,-6)` span the parameter space (their
determinant is `8`). -/
theorem span_three : Submodule.span ℝ {mk 1 1 1, mk 4 2 0, mk 6 2 (-6)} = (⊤ : Submodule ℝ CP) := by
  rw [eq_top_iff]
  intro ξ _
  have h : ξ = (-(3 / 2) * cu ξ + 3 * cv ξ - cw ξ / 2) • mk 1 1 1
      + (cu ξ - 3 / 2 * cv ξ + cw ξ / 2) • mk 4 2 0
      + ((2 * cv ξ - cw ξ - cu ξ) / 4) • mk 6 2 (-6) := by
    refine ext3 ?_ ?_ ?_ <;> simp <;> ring
  rw [h]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **The calculation of the example**: `X`, `Y` and `[X, Y]` span the parameter space at
`(1,1,1)`. -/
theorem span_X_Y_bracket :
    Submodule.span ℝ {Xf θ1, Yf θ1, lieBracket ℝ Xf Yf θ1} = (⊤ : Submodule ℝ CP) := by
  rw [Xf_θ1, Yf_θ1, lieBracket_θ1, span_three]

/-! ### The network -/

/-- The activation `σ(z) = z / √(1 + z²)`. -/
noncomputable def sig (z : ℝ) : ℝ := z / Real.sqrt (1 + z ^ 2)

theorem sqrt_eq_exp (z : ℝ) : Real.sqrt (1 + z ^ 2) = Real.exp (Real.log (1 + z ^ 2) / 2) := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have h : Real.exp (Real.log (1 + z ^ 2) / 2) ^ 2 = 1 + z ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hpos]
  calc Real.sqrt (1 + z ^ 2) = Real.sqrt (Real.exp (Real.log (1 + z ^ 2) / 2) ^ 2) := by rw [h]
    _ = Real.exp (Real.log (1 + z ^ 2) / 2) := Real.sqrt_sq (Real.exp_pos _).le

/-- `σ` is real-analytic. -/
theorem analytic_sig : AnalyticOnNhd ℝ sig univ := by
  have h : sig = fun z => z / Real.exp (Real.log (1 + z ^ 2) / 2) := by
    funext z; rw [sig, sqrt_eq_exp]
  rw [h]
  intro z _
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have h1 : AnalyticAt ℝ (fun z : ℝ => 1 + z ^ 2) z := analyticAt_const.add (analyticAt_id.pow 2)
  have h2 : AnalyticAt ℝ (fun z : ℝ => Real.log (1 + z ^ 2) / 2) z :=
    (AnalyticAt.log h1 hpos).div analyticAt_const two_ne_zero
  exact analyticAt_id.div (AnalyticAt.rexp' h2) (Real.exp_pos _).ne'

/-- `σ(v σ(u c)) = c v u / √(1 + c² u² (1 + v²))`. -/
theorem sig_sig (u v c : ℝ) :
    sig (v * sig (u * c)) = c * v * u / Real.sqrt (1 + c ^ 2 * (u ^ 2 * (1 + v ^ 2))) := by
  have hs : 0 < Real.sqrt (1 + (u * c) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (1 + (u * c) ^ 2) ^ 2 = 1 + (u * c) ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 0 < Real.sqrt (1 + c ^ 2 * (u ^ 2 * (1 + v ^ 2))) := Real.sqrt_pos.mpr (by positivity)
  have key : Real.sqrt (1 + (v * (u * c / Real.sqrt (1 + (u * c) ^ 2))) ^ 2)
      = Real.sqrt (1 + c ^ 2 * (u ^ 2 * (1 + v ^ 2))) / Real.sqrt (1 + (u * c) ^ 2) := by
    rw [← Real.sqrt_sq (div_pos hn hs).le]
    congr 1
    have hs2' : Real.sqrt (1 + u ^ 2 * c ^ 2) ^ 2 = 1 + u ^ 2 * c ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [div_pow, Real.sq_sqrt (by positivity), hs2]
    field_simp
    rw [hs2']
    ring
  simp only [sig]
  rw [key]
  field_simp

/-- A sum over a layer has one term. -/
theorem sum_dd (ℓ : Fin 4) (f : Fin (dd ℓ) → ℝ) : ∑ j, f j = f ⟨0, dd_pos ℓ⟩ := by
  refine Finset.sum_eq_single _ (fun j _ hj => absurd (Fin.ext ?_) hj)
    (fun h => absurd (Finset.mem_univ _) h)
  have := j.isLt
  have h1 := dd_eq ℓ
  show j.val = 0
  omega

theorem pre_vx (σ : ℝ → ℝ) (θ : CP) (x : CG.Input → ℝ) {i j : Fin 4} (h : i.val + 1 = j.val) :
    CG.pre σ θ x (vx j) = Graph.weight θ (vx i) (vx j) * CG.act σ θ x (vx i) := by
  have h1 := layered.pre_eq_layer (d := dd) (withBias := False) σ θ x h ⟨0, dd_pos j⟩
  rw [sum_dd, Graph.bias_of_not_biased θ (layered.withoutBiases dd _), add_zero] at h1
  exact h1

theorem act_vx (σ : ℝ → ℝ) (θ : CP) (x : CG.Input → ℝ) {j : Fin 4} (h : 0 < j.val) :
    CG.act σ θ x (vx j) = σ (CG.pre σ θ x (vx j)) :=
  layered.act_layer_pos dd_pos σ θ x (vx j) h

theorem isInput_vx0 : CG.IsInput (vx 0) := (layered.isInput_iff dd_pos (vx 0)).mpr rfl

theorem isOutput_vx3 : CG.IsOutput (vx 3) :=
  (layered.isOutput_iff dd_pos (by norm_num) (vx 3)).mpr rfl

/-- The input node and the output node. -/
def inV : CG.Input := ⟨vx 0, isInput_vx0⟩
def outV : CG.Output := ⟨vx 3, isOutput_vx3⟩

theorem output_eq (o : CG.Output) : o = outV := by
  apply Subtype.ext
  have h := (layered.isOutput_iff dd_pos (by norm_num) o.1).mp o.2
  rw [eq_vx o.1]
  show vx o.1.1 = vx 3
  congr 1
  exact Fin.ext h

/-- **The function of the chain**: `f_θ(x) = w v u x / √(1 + u² (1 + v²) x²)`. -/
theorem pre_out (θ : CP) (x : CG.Input → ℝ) (o : CG.Output) :
    CG.pre sig θ x o
      = x inV * A θ / Real.sqrt (1 + x inV ^ 2 * B θ) := by
  rw [output_eq o]
  show CG.pre sig θ x (vx 3) = _
  rw [pre_vx sig θ x (i := 2) (j := 3) rfl, act_vx sig θ x (j := 2) (by decide),
    pre_vx sig θ x (i := 1) (j := 2) rfl, act_vx sig θ x (j := 1) (by decide),
    pre_vx sig θ x (i := 0) (j := 1) rfl, Graph.act_of_isInput sig θ x isInput_vx0]
  show cw θ * sig (cv θ * sig (cu θ * x inV)) = _
  rw [sig_sig, A, B]
  ring

/-- `S_c = √(1 + c² B)`. -/
noncomputable def Sc (c : ℝ) (θ : CP) : ℝ := Real.sqrt (1 + c ^ 2 * B θ)

/-- The coefficient of `X` in `∇_θ f_θ(c)`. -/
noncomputable def ac (c : ℝ) (θ : CP) : ℝ := c / Sc c θ

/-- The coefficient of `Y` in `∇_θ f_θ(c)`. -/
noncomputable def bc (c : ℝ) (θ : CP) : ℝ := -(c ^ 3 * A θ) / (2 * Sc c θ ^ 3)

theorem B_nonneg (θ : CP) : 0 ≤ B θ := by unfold B; positivity

theorem Sc_pos (c : ℝ) (θ : CP) : 0 < Sc c θ :=
  Real.sqrt_pos.mpr (by have := B_nonneg θ; positivity)

theorem hasFDerivAt_Sc (c : ℝ) (θ : CP) :
    HasFDerivAt (Sc c)
      ((1 / (2 * Sc c θ)) • (c ^ 2 • InnerProductSpace.toDual ℝ CP (Yf θ))) θ := by
  have hB := (hasGradientAt_B θ).hasFDerivAt
  have h := ((hB.const_mul (c ^ 2)).const_add 1).sqrt
    (by have := B_nonneg θ; positivity)
  exact h

/-- `∇_θ f_θ(c) = a_c X + b_c Y`. -/
theorem hasGradientAt_f (c : ℝ) (θ : CP) :
    HasGradientAt (fun θ => c * A θ / Sc c θ) (ac c θ • Xf θ + bc c θ • Yf θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hA := (hasGradientAt_A θ).hasFDerivAt
  have hS := hasFDerivAt_Sc c θ
  have hpos := Sc_pos c θ
  have h := (hA.const_mul c).mul ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt θ hS)
  have e : (fun θ => c * A θ / Sc c θ) = fun θ => c * A θ * (Sc c θ)⁻¹ := by
    funext θ; rw [div_eq_mul_inv]
  rw [e]
  refine h.congr_fderiv ?_
  ext ξ
  simp only [map_add, map_smul, ac, bc]
  simp
  field_simp
  ring

/-- **Every field `∇_θ f_θ(x)` of the chain is a combination of `X = ∇A` and `Y = ∇B`.** -/
theorem field_eq (θ : CP) (x : CG.Input → ℝ) (o : CG.Output) :
    (CG.family sig ∅).field θ x o = ac (x inV) θ • Xf θ + bc (x inV) θ • Yf θ := by
  have e : (fun θ' => (CG.family sig ∅).f θ' x o) = fun θ' => x inV * A θ' / Sc (x inV) θ' := by
    funext θ'
    exact pre_out θ' x o
  unfold Family.field
  rw [e]
  exact (hasGradientAt_f (x inV) θ).gradient

/-- A vector orthogonal to `X` and `Y`. -/
noncomputable def nvec (θ : CP) : CP :=
  mk (-(cu θ * cv θ ^ 2)) (cv θ * (1 + cv θ ^ 2)) (-cw θ)

/-- **The tangent kernel of the chain is not zero**: the vector `(-u v², v (1 + v²), -w)` is
orthogonal to all fields `∇_θ f_θ(x)`; it is not zero if `w ≠ 0`. -/
theorem nvec_mem_kernel (θ : CP) : nvec θ ∈ (CG.family sig ∅).kernel θ := by
  intro x _ o
  rw [field_eq, inner_add_right, inner_smul_right, inner_smul_right, inner3, inner3]
  simp [nvec, Xf, Yf]
  ring

theorem nvec_ne_zero {θ : CP} (hw : cw θ ≠ 0) : nvec θ ≠ 0 := by
  intro h
  have := congrArg cw h
  rw [nvec, cw_mk] at this
  have h0 : cw (0 : CP) = 0 := Graph.weight_zero _ _
  rw [h0] at this
  exact hw (neg_eq_zero.mp this)

/-! ### Full Lie rank at `(1,1,1)` -/

theorem differentiableAt_Sc (c : ℝ) (θ : CP) : DifferentiableAt ℝ (Sc c) θ :=
  (hasFDerivAt_Sc c θ).differentiableAt

theorem differentiableAt_ac (c : ℝ) (θ : CP) : DifferentiableAt ℝ (ac c) θ := by
  have e : ac c = fun q => c * (Sc c q)⁻¹ := funext fun q => div_eq_mul_inv _ _
  rw [e]
  exact ((differentiableAt_Sc c θ).inv (Sc_pos c θ).ne').const_mul c

theorem differentiableAt_bc (c : ℝ) (θ : CP) : DifferentiableAt ℝ (bc c) θ := by
  have hA : DifferentiableAt ℝ A θ := (contDiff_A (n := 1)).differentiable one_ne_zero θ
  have hpos := Sc_pos c θ
  have e : bc c = fun q => -(c ^ 3 * A q) * (2 * Sc c q ^ 3)⁻¹ :=
    funext fun q => div_eq_mul_inv _ _
  rw [e]
  exact ((hA.const_mul (c ^ 3)).neg).mul
    ((((differentiableAt_Sc c θ).pow 3).const_mul (2 : ℝ)).inv
      (mul_pos two_pos (pow_pos hpos 3)).ne')

theorem B_θ1 : B θ1 = 2 := by simp [B, θ1]; norm_num

theorem A_θ1 : A θ1 = 1 := by simp [A, θ1]

theorem Sc_two : Sc 2 θ1 = 3 := by
  rw [Sc, B_θ1, show (1 + 2 ^ 2 * 2 : ℝ) = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem Sc_twelve : Sc 12 θ1 = 17 := by
  rw [Sc, B_θ1, show (1 + 12 ^ 2 * 2 : ℝ) = 17 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **The Lie rank of the chain at `(1,1,1)` is `3 = D`** (the example after Theorem
`an-main`): the fields at the inputs `2` and `12` and their bracket span the parameter space. -/
theorem lieEval_θ1 : (CG.family sig ∅).lieEval θ1 = ⊤ := by
  set F := CG.family sig ∅ with hF
  have g1 : F.LieGen (fun q => ac 2 q • Xf q + bc 2 q • Yf q) := by
    have := Family.LieGen.field (F := F) (fun _ => (2 : ℝ)) outV
    have e : (fun θ => F.field θ (fun _ => (2 : ℝ)) outV)
        = fun q => ac 2 q • Xf q + bc 2 q • Yf q := funext fun q => field_eq q _ _
    rwa [e] at this
  have g2 : F.LieGen (fun q => ac 12 q • Xf q + bc 12 q • Yf q) := by
    have := Family.LieGen.field (F := F) (fun _ => (12 : ℝ)) outV
    have e : (fun θ => F.field θ (fun _ => (12 : ℝ)) outV)
        = fun q => ac 12 q • Xf q + bc 12 q • Yf q := funext fun q => field_eq q _ _
    rwa [e] at this
  have m1 := g1.mem_lieEval θ1
  have m2 := g2.mem_lieEval θ1
  have m3 := (Family.LieGen.bracket g1 g2).mem_lieEval θ1
  have hXd : DifferentiableAt ℝ Xf θ1 := (contDiff_Xf (n := 1)).differentiable one_ne_zero θ1
  have hYd : DifferentiableAt ℝ Yf θ1 := (contDiff_Yf (n := 1)).differentiable one_ne_zero θ1
  have hc := lieBracket_combo hXd hYd (differentiableAt_ac 2 θ1) (differentiableAt_bc 2 θ1)
    (differentiableAt_ac 12 θ1) (differentiableAt_bc 12 θ1)
  have a1 : ac 2 θ1 = 2 / 3 := by rw [ac, Sc_two]
  have b1 : bc 2 θ1 = -(4 / 27) := by rw [bc, Sc_two, A_θ1]; norm_num
  have a2 : ac 12 θ1 = 12 / 17 := by rw [ac, Sc_twelve]
  have b2 : bc 12 θ1 = -(864 / 4913) := by rw [bc, Sc_twelve, A_θ1]; norm_num
  rw [a1, b1, a2, b2] at hc
  simp only [a1, b1, a2, b2] at m1 m2
  set S := F.lieEval θ1 with hS
  have hX : Xf θ1 ∈ S := by
    have h := S.sub_mem (S.smul_mem (-(864 / 4913) : ℝ) m1) (S.smul_mem (-(4 / 27) : ℝ) m2)
    have e : (-(864 / 4913) : ℝ) • ((2 / 3 : ℝ) • Xf θ1 + (-(4 / 27) : ℝ) • Yf θ1)
        - (-(4 / 27) : ℝ) • ((12 / 17 : ℝ) • Xf θ1 + (-(864 / 4913) : ℝ) • Yf θ1)
        = (-(1680 / 132651) : ℝ) • Xf θ1 := by module
    rw [e] at h
    exact (S.smul_mem_iff (by norm_num)).mp h
  have hY : Yf θ1 ∈ S := by
    have h := S.sub_mem (S.smul_mem (2 / 3 : ℝ) m2) (S.smul_mem (12 / 17 : ℝ) m1)
    have e : (2 / 3 : ℝ) • ((12 / 17 : ℝ) • Xf θ1 + (-(864 / 4913) : ℝ) • Yf θ1)
        - (12 / 17 : ℝ) • ((2 / 3 : ℝ) • Xf θ1 + (-(4 / 27) : ℝ) • Yf θ1)
        = (-(1680 / 132651) : ℝ) • Yf θ1 := by module
    rw [e] at h
    exact (S.smul_mem_iff (by norm_num)).mp h
  have hZ : lieBracket ℝ Xf Yf θ1 ∈ S := by
    have hle : Submodule.span ℝ {Xf θ1, Yf θ1} ≤ S := by
      rw [Submodule.span_le]
      intro w hw
      rcases hw with rfl | rfl
      · exact hX
      · exact hY
    have h := S.sub_mem m3 (hle hc)
    rw [sub_sub_cancel] at h
    refine (S.smul_mem_iff (?_ : (2 / 3 * -(864 / 4913) - -(4 / 27) * (12 / 17) : ℝ) ≠ 0)).mp h
    norm_num
  rw [eq_top_iff, ← span_X_Y_bracket, Submodule.span_le]
  intro w hw
  rcases hw with rfl | rfl | rfl
  · exact hX
  · exact hY
  · exact hZ

theorem lieRank_θ1 : (CG.family sig ∅).lieRank θ1 = finrank ℝ CP := by
  unfold Family.lieRank
  rw [lieEval_θ1, finrank_top]

/-- **The chain `(1,1,1,1)` with `σ(z) = z/√(1+z²)` has no nonconstant conservation law**,
although its tangent kernel is not zero (`nvec_mem_kernel`): every `C²` function on a connected
open set of parameters whose gradient is orthogonal to all `∇_θ f_θ(x)` is constant. -/
theorem noLaw {U : Set CP} (hU : IsOpen U) (hconn : IsPreconnected U) {H : CP → ℝ}
    (hH : ContDiffOn ℝ 2 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, (CG.family sig ∅).field θ x o⟫ = 0) {θ θ' : CP}
    (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  CG.eq_of_lieRank_eq_finrank analytic_sig lieRank_θ1 hU hconn hH horth hθ hθ'

end ChainExample

end ConservationLaws
