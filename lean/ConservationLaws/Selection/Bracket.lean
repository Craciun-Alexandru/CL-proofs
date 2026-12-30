/-
How reweighting changes the limit: Proposition `prop:bracket`
(sections/appendix/i-selection.tex, Section `sec:weight-bracket`).
-/
import ConservationLaws.Selection.Gap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff
open Set Filter Asymptotics

namespace Selection

/-! ### Two general lemmas -/

section general

variable {E E₂ E₃ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

/-- If `A` is continuous at `x` and `g` is differentiable at `x` with `g x = 0`, then
`θ ↦ A θ (g θ)` is differentiable at `x`, with derivative `A x ∘ g'`. No differentiability of
`A` is needed. -/
theorem hasFDerivAt_clm_apply_of_eq_zero {A : E → E₂ →L[ℝ] E₃} {g : E → E₂} {g' : E →L[ℝ] E₂}
    {x : E} (hA : ContinuousAt A x) (hg : HasFDerivAt g g' x) (h0 : g x = 0) :
    HasFDerivAt (fun θ => A θ (g θ)) ((A x).comp g') x := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hg' := hg.isLittleO
  rw [isLittleO_iff] at hg'
  have hc1 : 0 < c / (2 * (‖A x‖ + 1)) := by positivity
  have hc2 : 0 < c / (2 * (‖g'‖ + 1)) := by positivity
  have hb : ∀ᶠ θ in 𝓝 x, dist (A θ) (A x) < min 1 (c / (2 * (‖g'‖ + 1))) :=
    Metric.tendsto_nhds.mp hA _ (lt_min one_pos hc2)
  filter_upwards [hb, hg' hc1] with θ hθ hrem
  rw [dist_eq_norm] at hθ
  have hθ1 : ‖A θ - A x‖ < 1 := hθ.trans_le (min_le_left _ _)
  have hθ2 : ‖A θ - A x‖ < c / (2 * (‖g'‖ + 1)) := hθ.trans_le (min_le_right _ _)
  have hAθ : ‖A θ‖ ≤ ‖A x‖ + 1 := by
    have := norm_add_le (A θ - A x) (A x)
    rw [sub_add_cancel] at this
    linarith
  have heq : A θ (g θ) - A x (g x) - ((A x).comp g') (θ - x)
      = A θ (g θ - g x - g' (θ - x)) + (A θ - A x) (g' (θ - x)) := by
    simp only [h0, map_zero, sub_zero, ContinuousLinearMap.comp_apply, map_sub,
      sub_apply]
    abel
  rw [heq]
  have h1 : ‖A θ (g θ - g x - g' (θ - x))‖ ≤ (c / 2) * ‖θ - x‖ := by
    calc ‖A θ (g θ - g x - g' (θ - x))‖ ≤ ‖A θ‖ * ‖g θ - g x - g' (θ - x)‖ := (A θ).le_opNorm _
      _ ≤ (‖A x‖ + 1) * (c / (2 * (‖A x‖ + 1)) * ‖θ - x‖) := by gcongr
      _ = (c / 2) * ‖θ - x‖ := by field_simp
  have h2 : ‖(A θ - A x) (g' (θ - x))‖ ≤ (c / 2) * ‖θ - x‖ := by
    calc ‖(A θ - A x) (g' (θ - x))‖ ≤ ‖A θ - A x‖ * ‖g' (θ - x)‖ := (A θ - A x).le_opNorm _
      _ ≤ c / (2 * (‖g'‖ + 1)) * (‖g'‖ * ‖θ - x‖) := by
        gcongr
        exact g'.le_opNorm _
      _ ≤ c / (2 * (‖g'‖ + 1)) * ((‖g'‖ + 1) * ‖θ - x‖) := by gcongr; linarith
      _ = (c / 2) * ‖θ - x‖ := by field_simp
  calc ‖A θ (g θ - g x - g' (θ - x)) + (A θ - A x) (g' (θ - x))‖
      ≤ ‖A θ (g θ - g x - g' (θ - x))‖ + ‖(A θ - A x) (g' (θ - x))‖ := norm_add_le _ _
    _ ≤ c * ‖θ - x‖ := by linarith

/-- **Taylor's formula of order two along a line**, with Peano remainder, for a map which is
differentiable on an open set and whose derivative is differentiable at the point. -/
theorem taylor_two {f : E → E₂} {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    (hf : ∀ θ ∈ U, DifferentiableAt ℝ f θ) (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    (fun t : ℝ => f (x + t • v) - f x - t • fderiv ℝ f x v
      - (t ^ 2 / 2) • fderiv ℝ (fderiv ℝ f) x v v) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
  set D2 := fderiv ℝ (fderiv ℝ f) x with hD2
  set φ : ℝ → E₂ := fun t => f (x + t • v) - f x - t • fderiv ℝ f x v - (t ^ 2 / 2) • D2 v v
    with hφ
  set φ' : ℝ → E₂ := fun t => fderiv ℝ f (x + t • v) v - fderiv ℝ f x v - t • D2 v v with hφ'
  have hderiv : ∀ t : ℝ, x + t • v ∈ U → HasDerivAt φ (φ' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t :=
      (hf _ ht).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ => t • fderiv ℝ f x v) (fderiv ℝ f x v) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f x v)
    have h4 : HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • D2 v v) (t • D2 v v) t := by
      have : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        simpa using this
      exact this.smul_const _
    exact ((h2.sub_const _).sub h3).sub h4
  rw [isLittleO_iff]
  intro c hc
  have h2 := hf2.hasFDerivAt.isLittleO
  rw [isLittleO_iff] at h2
  have hc' : 0 < c / (‖v‖ ^ 2 + 1) := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp ((h2 hc').and (hU.mem_nhds hx))
  have hδ0 : 0 < δ / (‖v‖ + 1) := by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / (‖v‖ + 1), hδ0, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have hin : ∀ s : ℝ, |s| ≤ |t| → dist (x + s • v) x < δ := by
    intro s hs
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by gcongr; linarith
      _ < δ / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
      _ = δ := by field_simp
  have hbound : ∀ s ∈ Icc (-|t|) |t|, ‖φ' s‖ ≤ c * |t| := by
    intro s hs
    have hs' : |s| ≤ |t| := abs_le.mpr hs
    have := (hδ' (hin s hs')).1
    rw [add_sub_cancel_left] at this
    have heq : φ' s = (fderiv ℝ f (x + s • v) - fderiv ℝ f x - D2 (s • v)) v := by
      simp only [hφ', sub_apply, map_smul,
        smul_apply]
    rw [heq]
    calc ‖(fderiv ℝ f (x + s • v) - fderiv ℝ f x - D2 (s • v)) v‖
        ≤ ‖fderiv ℝ f (x + s • v) - fderiv ℝ f x - D2 (s • v)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / (‖v‖ ^ 2 + 1) * ‖s • v‖) * ‖v‖ := by gcongr
      _ = c / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 * |s| := by rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ c / (‖v‖ ^ 2 + 1) * (‖v‖ ^ 2 + 1) * |t| := by gcongr; linarith
      _ = c * |t| := by field_simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ')
    (s := Icc (-|t|) |t|) (x := 0) (y := t) (C := c * |t|)
    (fun s hs => (hderiv s (hδ' (hin s (abs_le.mpr hs))).2).hasDerivWithinAt) hbound
    (convex_Icc _ _) ⟨by simp, abs_nonneg t⟩ ⟨neg_abs_le t, le_abs_self t⟩
  have h0 : φ 0 = 0 := by simp [hφ]
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  calc ‖φ t‖ ≤ c * |t| * |t| := hmv
    _ = c * ‖t ^ 2‖ := by rw [Real.norm_eq_abs, abs_pow, pow_two, mul_assoc]

end general

/-! ### The setting -/

section setting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}
  {F : Fin m → E → ℝ} {y lam : Fin m → ℝ} {U : Set E} {θs : E} {Pi : E → E}

/-- The field `X_k = ∇F_k`. -/
noncomputable abbrev X (F : Fin m → E → ℝ) (k : Fin m) : E → E := fun θ => ∇ (F k) θ

/-- The map `P w = w - ∑_k ⟨X_k(θ_*), w⟩ X_k(θ_*)`. If the `X_k(θ_*)` are orthonormal, this is
the orthogonal projection onto `T_{θ_*}ℳ = (span X_k(θ_*))ᗮ` (`projT_mem_tangent`,
`projT_of_mem_tangent`, `projT_X`). -/
noncomputable def projT (F : Fin m → E → ℝ) (θs : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ∑ k, (innerSL ℝ (X F k θs)).smulRight (X F k θs)

theorem projT_apply (F : Fin m → E → ℝ) (θs w : E) :
    projT F θs w = w - ∑ k, ⟪X F k θs, w⟫ • X F k θs := by
  simp [projT, sum_apply]

/-- The derivative of `∇L_λ` (an explicit formula). -/
noncomputable def DG (F : Fin m → E → ℝ) (y lam : Fin m → ℝ) (θ : E) : E →L[ℝ] E :=
  ∑ k, ((lam k • innerSL ℝ (X F k θ)).smulRight (X F k θ)
    + (lam k * (F k θ - y k)) • fderiv ℝ (X F k) θ)

theorem DG_apply (F : Fin m → E → ℝ) (y lam : Fin m → ℝ) (θ u : E) :
    DG F y lam θ u = ∑ k, ((lam k * ⟪X F k θ, u⟫) • X F k θ
      + (lam k * (F k θ - y k)) • fderiv ℝ (X F k) θ u) := by
  simp [DG, sum_apply, mul_smul]

theorem contDiffOn_X (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U) (k : Fin m) :
    ContDiffOn ℝ 2 (X F k) U := by
  have h := (hF k).fderiv_of_isOpen (m := 2) hU (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn h

theorem hasGradientAt_F (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U) {θ : E}
    (hθ : θ ∈ U) (k : Fin m) : HasGradientAt (F k) (X F k θ) θ :=
  (((hF k).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hθ)).hasGradientAt

theorem differentiableAt_X (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U) {θ : E}
    (hθ : θ ∈ U) (k : Fin m) : DifferentiableAt ℝ (X F k) θ :=
  ((contDiffOn_X hU hF k).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hθ)

/-- `DG` is the derivative of `∇L_λ` on `U`. -/
theorem hasFDerivAt_gradLoss (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (y lam : Fin m → ℝ) {θ : E} (hθ : θ ∈ U) :
    HasFDerivAt (gradLoss F y lam) (DG F y lam θ) θ := by
  unfold gradLoss DG
  refine HasFDerivAt.fun_sum fun k _ => ?_
  have h1 : HasFDerivAt (fun θ => lam k * (F k θ - y k)) (lam k • innerSL ℝ (X F k θ)) θ := by
    have := (((hasGradientAt_F hU hF hθ k).hasFDerivAt).sub_const (y k)).const_mul (lam k)
    convert this using 1
    congr 1
  have h2 := h1.smul (differentiableAt_X hU hF hθ k).hasFDerivAt
  convert h2 using 1
  abel

/-! ### Steps (a), (b), (c) -/

/-- **Step (a)**: `DΠ_λ(θ) ∇L_λ(θ) = 0` on `U` ("`DΠ_λ G = 0`"). -/
theorem fderiv_limitMap_gradLoss (hU : IsOpen U) {n : ℕ} (hn : n ≠ 0)
    (hPi : IsLimitMap F y lam U n Pi) {θ : E} (hθ : θ ∈ U) :
    fderiv ℝ Pi θ (gradLoss F y lam θ) = 0 := by
  obtain ⟨γ, hγ0, hγU, -, hγd, -, hγc⟩ := hPi.traj θ hθ
  have hd : DifferentiableAt ℝ Pi θ :=
    (hPi.contDiffOn.differentiableOn (by exact_mod_cast hn)).differentiableAt (hU.mem_nhds hθ)
  have h1 := hγd 0 le_rfl
  rw [hγ0] at h1
  have hd' : HasFDerivAt Pi (fderiv ℝ Pi θ) (γ 0) := by rw [hγ0]; exact hd.hasFDerivAt
  have h2 : HasDerivWithinAt (fun t => Pi (γ t)) (fderiv ℝ Pi θ (-gradLoss F y lam θ)) (Ici 0) 0 :=
    hd'.comp_hasDerivWithinAt 0 h1
  have h3 : HasDerivWithinAt (fun t => Pi (γ t)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (Pi θ)).congr (fun t ht => hγc t ht)
      (hγc 0 le_rfl)
  have := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 h3
  rwa [map_neg, neg_eq_zero] at this

/-- **Step (b)**: `∇L_λ(θ_*) = 0`. -/
theorem gradLoss_eq_zero (hy : θs ∈ interp F y) : gradLoss F y lam θs = 0 := by
  unfold gradLoss
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hy k, sub_self, mul_zero, zero_smul]

/-- **Step (b)**: `DG(θ_*) u = ∑_k λ_k ⟨X_k, u⟩ X_k`. -/
theorem DG_star (hy : θs ∈ interp F y) (u : E) :
    DG F y lam θs u = ∑ k, (lam k * ⟪X F k θs, u⟫) • X F k θs := by
  rw [DG_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hy k, sub_self, mul_zero, zero_smul, add_zero]

/-- **Step (b)**: `DG(θ_*) X_i = λ_i X_i` ("At `θ_*`, `DG X_i = λ_i X_i`"). -/
theorem DG_star_X (hy : θs ∈ interp F y)
    (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0) (i : Fin m) :
    DG F y lam θs (X F i θs) = lam i • X F i θs := by
  rw [DG_star hy]
  simp [hon, Finset.sum_ite_eq']

theorem projT_X (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0) (i : Fin m) :
    projT F θs (X F i θs) = 0 := by
  rw [projT_apply]
  simp [hon, Finset.sum_ite_eq']

theorem projT_mem_tangent (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0) (w : E) :
    projT F θs w ∈ tangent F θs := by
  rw [mem_orthogonal_span_range]
  intro j
  rw [projT_apply, inner_sub_right, inner_sum]
  simp [inner_smul_right, hon, Finset.sum_ite_eq]

theorem projT_of_mem_tangent {w : E} (hw : w ∈ tangent F θs) : projT F θs w = w := by
  rw [projT_apply]
  have := (mem_orthogonal_span_range (fun j => ∇ (F j) θs) w).mp hw
  simp [X, this]

theorem linearIndependent_X (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0) :
    LinearIndependent ℝ fun j => ∇ (F j) θs := by
  have : Orthonormal ℝ fun j => ∇ (F j) θs := by
    rw [orthonormal_iff_ite]
    exact hon
  exact this.linearIndependent

/-- `DΠ_λ(θ_*) ∘ DG(θ_*) = 0` ("`DΠ_λ(θ_*) DG(θ_*) = 0`"). Only the continuity of `DΠ_λ` is
used, since `G(θ_*) = 0`. -/
theorem fderiv_limitMap_DG (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U) (hθ : θs ∈ U)
    (hy : θs ∈ interp F y) {n : ℕ} (hn : n ≠ 0) (hPi : IsLimitMap F y lam U n Pi) (u : E) :
    fderiv ℝ Pi θs (DG F y lam θs u) = 0 := by
  have hc : ContinuousAt (fderiv ℝ Pi) θs :=
    (hPi.contDiffOn.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).continuousAt
      (hU.mem_nhds hθ)
  have h1 := hasFDerivAt_clm_apply_of_eq_zero hc (hasFDerivAt_gradLoss hU hF y lam hθ)
    (gradLoss_eq_zero hy)
  have h2 : HasFDerivAt (fun θ => fderiv ℝ Pi θ (gradLoss F y lam θ)) (0 : E →L[ℝ] E) θs :=
    (hasFDerivAt_const (0 : E) θs).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hθ] with θ hθ' using fderiv_limitMap_gradLoss hU hn hPi hθ')
  have := h1.unique h2
  have := congrArg (fun L : E →L[ℝ] E => L u) this
  simpa using this

/-- `DΠ_λ(θ_*) X_i(θ_*) = 0`. -/
theorem fderiv_limitMap_X (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U) (hθ : θs ∈ U)
    (hy : θs ∈ interp F y) (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0)
    (hlam : ∀ k, lam k ≠ 0) {n : ℕ} (hn : n ≠ 0) (hPi : IsLimitMap F y lam U n Pi) (i : Fin m) :
    fderiv ℝ Pi θs (X F i θs) = 0 := by
  have := fderiv_limitMap_DG hU hF hθ hy hn hPi (X F i θs)
  rw [DG_star_X hy hon, map_smul] at this
  exact (smul_eq_zero.mp this).resolve_left (hlam i)

theorem IsLimitMap.one {n : ℕ} (hn : n ≠ 0) (hPi : IsLimitMap F y lam U n Pi) :
    IsLimitMap F y lam U 1 Pi :=
  ⟨hPi.traj, hPi.mem, hPi.fix,
    hPi.contDiffOn.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)⟩

variable [FiniteDimensional ℝ E]

/-- **Step (c)**: `DΠ_λ(θ_*) = P` ("`Π_λ` is the identity on `ℳ`, so `DΠ_λ(θ_*) = P`"). -/
theorem fderiv_limitMap_eq_projT (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y)
    (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0)
    (hlam : ∀ k, lam k ≠ 0) {n : ℕ} (hn : n ≠ 0) (hPi : IsLimitMap F y lam U n Pi) :
    fderiv ℝ Pi θs = projT F θs := by
  ext w
  have hw : w = projT F θs w + ∑ k, ⟪X F k θs, w⟫ • X F k θs := by
    rw [projT_apply]; abel
  have h1 : fderiv ℝ Pi θs (projT F θs w) = projT F θs w :=
    fderiv_limitMap_eq_self hU (fun j => (hF j).of_le (by norm_num)) hθ hy
      (linearIndependent_X hon) (hPi.one hn) (projT_mem_tangent hon w)
  conv_lhs => rw [hw]
  rw [map_add, h1, map_sum]
  simp [fderiv_limitMap_X hU hF hθ hy hon hlam hn hPi]

/-! ### Step (d): the second derivative of `Π_λ` at `θ_*` -/

/-- The first derivative of the identity `DΠ_λ G = 0`, on `U`:
`D²Π_λ(θ)(u, G(θ)) + DΠ_λ(θ)(DG(θ) u) = 0`. -/
theorem snd_fderiv_limitMap_gradLoss (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hPi : IsLimitMap F y lam U 2 Pi) {θ : E} (hθ : θ ∈ U) (u : E) :
    fderiv ℝ (fderiv ℝ Pi) θ u (gradLoss F y lam θ) + fderiv ℝ Pi θ (DG F y lam θ u) = 0 := by
  have hPi1 : ContDiffOn ℝ 1 (fderiv ℝ Pi) U :=
    hPi.contDiffOn.fderiv_of_isOpen (m := 1) hU (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ Pi) (fderiv ℝ (fderiv ℝ Pi) θ) θ :=
    ((hPi1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hθ)).hasFDerivAt
  have h1 := hd.clm_apply (hasFDerivAt_gradLoss hU hF y lam hθ)
  have h2 : HasFDerivAt (fun θ => fderiv ℝ Pi θ (gradLoss F y lam θ)) (0 : E →L[ℝ] E) θ :=
    (hasFDerivAt_const (0 : E) θ).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hθ] with θ' hθ' using
        fderiv_limitMap_gradLoss hU two_ne_zero hPi hθ')
  have := congrArg (fun L : E →L[ℝ] E => L u) (h1.unique h2)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at this
  rw [add_comm]
  exact this

/-- The derivative at `θ_*` of `θ ↦ DG(θ) u` (this is `D²G(θ_*)(·, u)`). -/
theorem exists_hasFDerivAt_DG (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U) (hθ : θs ∈ U)
    (hy : θs ∈ interp F y) (lam : Fin m → ℝ) (u : E) :
    ∃ Lu : E →L[ℝ] E, HasFDerivAt (fun θ => DG F y lam θ u) Lu θs ∧
      ∀ w, Lu w = ∑ k, ((lam k * ⟪fderiv ℝ (X F k) θs w, u⟫) • X F k θs
        + (lam k * ⟪X F k θs, u⟫) • fderiv ℝ (X F k) θs w
        + (lam k * ⟪X F k θs, w⟫) • fderiv ℝ (X F k) θs u) := by
  have hX : ∀ k, HasFDerivAt (X F k) (fderiv ℝ (X F k) θs) θs :=
    fun k => (differentiableAt_X hU hF hθ k).hasFDerivAt
  have hX2 : ∀ k, DifferentiableAt ℝ (fderiv ℝ (X F k)) θs := fun k =>
    ((((contDiffOn_X hU hF k).fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hθ))
  have hc : ∀ k, HasFDerivAt (fun θ => lam k * ⟪X F k θ, u⟫)
      (lam k • (innerSL ℝ u).comp (fderiv ℝ (X F k) θs)) θs := by
    intro k
    have := (((innerSL ℝ u).hasFDerivAt.comp θs (hX k))).const_mul (lam k)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp
  have hc2 : ∀ k, HasFDerivAt (fun θ => lam k * (F k θ - y k))
      (lam k • innerSL ℝ (X F k θs)) θs := by
    intro k
    have := (((hasGradientAt_F hU hF hθ k).hasFDerivAt).sub_const (y k)).const_mul (lam k)
    convert this using 1
    congr 1
  have hB : ∀ k, HasFDerivAt (fun θ => fderiv ℝ (X F k) θ u)
      ((fderiv ℝ (fderiv ℝ (X F k)) θs).flip u) θs := by
    intro k
    have := (hX2 k).hasFDerivAt.clm_apply (hasFDerivAt_const u θs)
    simpa using this
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    ((hc k).smul (hX k)).add ((hc2 k).smul (hB k))
  refine ⟨_, hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ => DG_apply F y lam θ u),
    fun w => ?_⟩
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : F k θs - y k = 0 := by rw [hy k, sub_self]
  rw [h0]
  simp only [mul_zero, zero_smul, zero_add]
  rw [real_inner_comm (fderiv ℝ (X F k) θs w) u]
  abel

/-- The second derivative of the identity `DΠ_λ G = 0` at `θ_*`:
`D²Π_λ(u, DG w) + D²Π_λ(w, DG u) + DΠ_λ(D²G(w, u)) = 0`, where `D²G(w, u) = L_u w`.
Here `Π_λ` is only of class `C²`: the term `θ ↦ D²Π_λ(θ)(u, G(θ))` is differentiable at `θ_*`
because `G(θ_*) = 0` (`hasFDerivAt_clm_apply_of_eq_zero`). -/
theorem snd_fderiv_limitMap_identity (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y) (hPi : IsLimitMap F y lam U 2 Pi) (u w : E)
    {Lu : E →L[ℝ] E} (hLu : HasFDerivAt (fun θ => DG F y lam θ u) Lu θs) :
    fderiv ℝ (fderiv ℝ Pi) θs u (DG F y lam θs w) + fderiv ℝ (fderiv ℝ Pi) θs w (DG F y lam θs u)
      + fderiv ℝ Pi θs (Lu w) = 0 := by
  have hPi1 : ContDiffOn ℝ 1 (fderiv ℝ Pi) U :=
    hPi.contDiffOn.fderiv_of_isOpen (m := 1) hU (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ Pi) (fderiv ℝ (fderiv ℝ Pi) θs) θs :=
    ((hPi1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hθ)).hasFDerivAt
  have hc : ContinuousAt (fun θ => fderiv ℝ (fderiv ℝ Pi) θ u) θs :=
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).continuous.continuousAt).comp
      ((hPi1.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hθ))
  have h1 := hasFDerivAt_clm_apply_of_eq_zero hc (hasFDerivAt_gradLoss hU hF y lam hθ)
    (gradLoss_eq_zero hy)
  have h2 := hd.clm_apply hLu
  have h3 : HasFDerivAt (fun θ => fderiv ℝ (fderiv ℝ Pi) θ u (gradLoss F y lam θ)
      + fderiv ℝ Pi θ (DG F y lam θ u)) (0 : E →L[ℝ] E) θs :=
    (hasFDerivAt_const (0 : E) θs).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hθ] with θ' hθ' using
        snd_fderiv_limitMap_gradLoss hU hF hPi hθ' u)
  have := congrArg (fun L : E →L[ℝ] E => L w) ((h1.add h2).unique h3)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at this
  rw [← this]
  abel

/-- **Step (d)** (the displayed formula in the proof of Proposition `prop:bracket`):
`(λ_i + λ_j) D²Π_λ(X_i, X_j) = -P (λ_i DX_i X_j + λ_j DX_j X_i)` at `θ_*`. -/
theorem snd_fderiv_limitMap_X (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y)
    (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0)
    (hlam : ∀ k, lam k ≠ 0) (hPi : IsLimitMap F y lam U 2 Pi) (i j : Fin m) :
    (lam i + lam j) • fderiv ℝ (fderiv ℝ Pi) θs (X F i θs) (X F j θs)
      = -projT F θs (lam i • fderiv ℝ (X F i) θs (X F j θs)
          + lam j • fderiv ℝ (X F j) θs (X F i θs)) := by
  obtain ⟨Lu, hLu, hLu'⟩ := exists_hasFDerivAt_DG hU hF hθ hy lam (X F i θs)
  have h := snd_fderiv_limitMap_identity hU hF hθ hy hPi (X F i θs) (X F j θs) hLu
  have hsymm : fderiv ℝ (fderiv ℝ Pi) θs (X F j θs) (X F i θs)
      = fderiv ℝ (fderiv ℝ Pi) θs (X F i θs) (X F j θs) := by
    have hcd : ContDiffAt ℝ 2 Pi θs := hPi.contDiffOn.contDiffAt (hU.mem_nhds hθ)
    exact (hcd.isSymmSndFDerivAt (by simp)) _ _
  rw [DG_star_X hy hon, DG_star_X hy hon, map_smul, map_smul, hsymm,
    fderiv_limitMap_eq_projT hU hF hθ hy hon hlam two_ne_zero hPi, hLu'] at h
  have hP : projT F θs (∑ k, ((lam k * ⟪fderiv ℝ (X F k) θs (X F j θs), X F i θs⟫) • X F k θs
        + (lam k * ⟪X F k θs, X F i θs⟫) • fderiv ℝ (X F k) θs (X F j θs)
        + (lam k * ⟪X F k θs, X F j θs⟫) • fderiv ℝ (X F k) θs (X F i θs)))
      = projT F θs (lam i • fderiv ℝ (X F i) θs (X F j θs)
          + lam j • fderiv ℝ (X F j) θs (X F i θs)) := by
    simp only [map_sum, map_add, map_smul, projT_X hon, smul_zero, zero_add, hon]
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [hP] at h
  rw [add_smul, eq_neg_iff_add_eq_zero, ← h]
  abel

/-! ### Step (e): the difference of the second derivatives -/

/-- **Step (e)**: `D²Π_λ(X_i, X_j) - D²Π_1(X_i, X_j) = ½ (λ_i - λ_j)/(λ_i + λ_j) P [X_i, X_j]`
at `θ_*`, with `[X, Y] = DY X - DX Y`. -/
theorem snd_fderiv_sub (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y)
    (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0)
    (hlam : ∀ k, 0 < lam k) (hPi : IsLimitMap F y lam U 2 Pi) {Pi₁ : E → E}
    (hPi₁ : IsLimitMap F y (fun _ => 1) U 2 Pi₁) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ Pi) θs (X F i θs) (X F j θs)
        - fderiv ℝ (fderiv ℝ Pi₁) θs (X F i θs) (X F j θs)
      = (1 / 2 * ((lam i - lam j) / (lam i + lam j)))
          • projT F θs (VectorField.lieBracket ℝ (X F i) (X F j) θs) := by
  have h1 := snd_fderiv_limitMap_X hU hF hθ hy hon (fun k => (hlam k).ne') hPi i j
  have h2 := snd_fderiv_limitMap_X hU hF hθ hy hon (fun _ => one_ne_zero) hPi₁ i j
  have hs : lam i + lam j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
  simp only [one_smul, map_add, map_smul] at h1 h2
  rw [VectorField.lieBracket, map_sub]
  set a := projT F θs (fderiv ℝ (X F i) θs (X F j θs))
  set b := projT F θs (fderiv ℝ (X F j) θs (X F i θs))
  set d := fderiv ℝ (fderiv ℝ Pi) θs (X F i θs) (X F j θs)
  set d₁ := fderiv ℝ (fderiv ℝ Pi₁) θs (X F i θs) (X F j θs)
  have hd : d = (lam i + lam j)⁻¹ • -(lam i • a + lam j • b) := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hd₁ : d₁ = (2 : ℝ)⁻¹ • -(a + b) := by
    have : ((1 : ℝ) + 1) • d₁ = -(a + b) := h2
    rw [← this, smul_smul]
    norm_num
  rw [hd, hd₁]
  match_scalars <;> field_simp <;> ring

/-! ### Step (f): Proposition `prop:bracket` -/

/-- A double sum of a symmetric family with zero diagonal is twice the sum over `i < j`. -/
theorem sum_sum_eq_two_smul_of_symm {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    (s : Fin m → Fin m → E') (hs : ∀ i j, s i j = s j i) (h0 : ∀ i, s i i = 0) :
    ∑ i, ∑ j, s i j = (2 : ℝ) • ∑ i, ∑ j, if i < j then s i j else 0 := by
  have h1 : ∀ i j, s i j = (if i < j then s i j else 0) + (if j < i then s j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; simp [h0]
    · simp [h, not_lt.mpr h.le, hs i j]
  have h2 : ∑ i, ∑ j, (if j < i then s j i else 0) = ∑ i, ∑ j, if i < j then s i j else 0 :=
    Finset.sum_comm
  calc ∑ i, ∑ j, s i j
      = ∑ i, ∑ j, ((if i < j then s i j else 0) + (if j < i then s j i else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = (2 : ℝ) • ∑ i, ∑ j, if i < j then s i j else 0 := by
        simp only [Finset.sum_add_distrib, h2, two_smul]

/-- **Proposition `prop:bracket`.** Let `F_1, …, F_m` be of class `C³` on the open set `U`,
`θ_* ∈ U ∩ ℳ`, and let the gradients `X_i = ∇F_i` be orthonormal at `θ_*`. Let `Π_λ` and `Π_1`
be limit maps of class `C²` on `U` for the weights `λ` (positive) and `1`, and
`v = ∑_i a_i X_i(θ_*)`. Then, as `t → 0`,
`Π_λ(θ_* + t v) - Π_1(θ_* + t v) = t²/2 ∑_{i<j} a_i a_j (λ_i - λ_j)/(λ_i + λ_j) P[X_i, X_j](θ_*)
+ o(t²)`. -/
theorem bracket (hU : IsOpen U) (hF : ∀ k, ContDiffOn ℝ 3 (F k) U)
    (hθ : θs ∈ U) (hy : θs ∈ interp F y)
    (hon : ∀ i j, ⟪X F i θs, X F j θs⟫ = if i = j then 1 else 0)
    (hlam : ∀ k, 0 < lam k) (hPi : IsLimitMap F y lam U 2 Pi) {Pi₁ : E → E}
    (hPi₁ : IsLimitMap F y (fun _ => 1) U 2 Pi₁) (a : Fin m → ℝ) :
    (fun t : ℝ => Pi (θs + t • ∑ i, a i • X F i θs) - Pi₁ (θs + t • ∑ i, a i • X F i θs)
        - (t ^ 2 / 2) • ∑ i, ∑ j, if i < j then
            (a i * a j * ((lam i - lam j) / (lam i + lam j)))
              • projT F θs (VectorField.lieBracket ℝ (X F i) (X F j) θs) else 0)
      =o[𝓝 0] fun t : ℝ => t ^ 2 := by
  set v := ∑ i, a i • X F i θs with hv
  have key : ∀ {lam' : Fin m → ℝ} {Pi' : E → E}, IsLimitMap F y lam' U 2 Pi' →
      (fun t : ℝ => Pi' (θs + t • v) - Pi' θs - t • fderiv ℝ Pi' θs v
        - (t ^ 2 / 2) • fderiv ℝ (fderiv ℝ Pi') θs v v) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
    intro lam' Pi' h
    refine taylor_two hU hθ (fun θ hθ' => (h.contDiffOn.differentiableOn two_ne_zero).differentiableAt
      (hU.mem_nhds hθ')) ?_ v
    exact ((h.contDiffOn.fderiv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hθ)
  have hsub := (key hPi).sub (key hPi₁)
  refine hsub.congr_left fun t => ?_
  have e1 : Pi θs = Pi₁ θs := by rw [hPi.fix θs ⟨hθ, hy⟩, hPi₁.fix θs ⟨hθ, hy⟩]
  have e2 : fderiv ℝ Pi θs = fderiv ℝ Pi₁ θs := by
    rw [fderiv_limitMap_eq_projT hU hF hθ hy hon (fun k => (hlam k).ne') two_ne_zero hPi,
      fderiv_limitMap_eq_projT hU hF hθ hy hon (fun _ => one_ne_zero) two_ne_zero hPi₁]
  have e3 : fderiv ℝ (fderiv ℝ Pi) θs v v - fderiv ℝ (fderiv ℝ Pi₁) θs v v
      = ∑ i, ∑ j, if i < j then (a i * a j * ((lam i - lam j) / (lam i + lam j)))
          • projT F θs (VectorField.lieBracket ℝ (X F i) (X F j) θs) else 0 := by
    have hexp : ∀ L : E →L[ℝ] E →L[ℝ] E, L v v
        = ∑ i, ∑ j, (a i * a j) • L (X F i θs) (X F j θs) := by
      intro L
      simp only [hv, map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [hexp, hexp, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← smul_sub,
      snd_fderiv_sub hU hF hθ hy hon hlam hPi hPi₁, smul_smul]
    rw [sum_sum_eq_two_smul_of_symm]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [smul_smul]; congr 1; ring
      · rw [smul_zero]
    · intro i j
      rw [VectorField.lieBracket_swap (V := X F i), map_neg, smul_neg,
        ← neg_smul]
      congr 1
      have hs : lam i + lam j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
      have hs' : lam j + lam i ≠ 0 := by rwa [add_comm]
      field_simp
      ring
    · intro i
      simp
  rw [← e3, e1, e2]
  module

end setting

end Selection

end ConservationLaws
