/-
The derivatives `∂_t^k φ` in the proof of Lemma `na-lem:single` (b), second assertion
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), for the scalar network without
biases ending at a neuron `v` of the layer `m + 2` above the single neuron `v'` of the layer
`m + 1`. Here `u_v = ω σ(u_{v'})`, `t = ω² / 2`, and `F^x = σ(u_{v'}) ∂_ω + ω σ'(u_{v'}) F'^x`.

The paper writes `φ = ∑_{i ≤ M+1} t^i φ_i(θ')` and compares coefficients of `t^i`. We work with
the derivatives `f_k = ∂_t^k φ`, where `∂_t = ω⁻¹ ∂_ω` (`tower`), on an open set where `ω ≠ 0`:

* `fderiv_gradient_tower`: `F^x f_k = ω (σ(u') f_{k+1} + σ'(u') F'^x f_k)`.
* `tower_step`: if `σ(u') f_{k+1} + σ'(u') F'^x f_k = σ(u') P(σ(u'), t)` for all parameters of an
  open set, then `σ(u') f_{k+2} + σ'(u') F'^x f_{k+1} = σ(u') ∂_t P(σ(u'), t)`. The proof
  differentiates along `ω`; `F'^x` and `∂_ω` commute because `∇_θ u_{v'}` does not depend on `ω`.
* `hk`: the function `∂_t^k h_y(t)` for `h_y(t) = ∑_i (α_i + β_i t) (2t)^i y^{2i}`, which belongs
  to the pair `A = ∑ α_i z^{2i+1}`, `B = ∑ β_i z^{2i+1}`; `hk_zero` is
  `A(ω y) + (ω²/2) B(ω y) = ω y h_y(ω²/2)`.
* `tower_identity` (**equation `na-eq:descent`, cleared form**): if `(A, B)` is exact with `φ`,
  then `σ(u') f_{k+1} + σ'(u') F'^x f_k = σ(u') ∂_t^k h_{σ(u')}(t)` for all `k`. With
  `f_k = ∑_{i ≥ k} i!/(i-k)! t^{i-k} φ_i` this is the paper's equation, summed over `i`.
-/
import ConservationLaws.NonPoly.DescentLaurent

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Metric Polynomial

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### The functions of `t` -/

/-- The `i`-th term of `h_y(t)` without `y^{2i}`: `2^i α_i t^i + 2^i β_i t^{i+1}`. -/
noncomputable def qPoly (α β : ℕ → ℝ) (i : ℕ) : ℝ[X] :=
  C (2 ^ i * α i) * X ^ i + C (2 ^ i * β i) * X ^ (i + 1)

/-- `∂_t^k h_y(t)`, where `h_y(t) = ∑_{i < K} (α_i + β_i t) (2t)^i y^{2i}`. -/
noncomputable def htk (K : ℕ) (α β : ℕ → ℝ) (k : ℕ) (y t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, y ^ (2 * i) * (derivative^[k] (qPoly α β i)).eval t

theorem hasDerivAt_htk (K : ℕ) (α β : ℕ → ℝ) (k : ℕ) (y t : ℝ) :
    HasDerivAt (htk K α β k y) (htk K α β (k + 1) y t) t := by
  unfold htk
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [Function.iterate_succ_apply']
  exact ((derivative^[k] (qPoly α β i)).hasDerivAt t).const_mul _

/-- `A(ω y) + (ω²/2) B(ω y) = ω y h_y(ω²/2)`. -/
theorem htk_zero (K : ℕ) (α β : ℕ → ℝ) (w₀ y : ℝ) :
    (∑ i ∈ Finset.range K, α i * (w₀ * y) ^ (2 * i + 1))
      + w₀ ^ 2 / 2 * ∑ i ∈ Finset.range K, β i * (w₀ * y) ^ (2 * i + 1)
      = w₀ * y * htk K α β 0 y (w₀ ^ 2 / 2) := by
  simp only [htk, qPoly, Function.iterate_zero, id, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ (w₀ ^ 2 / 2) i, div_pow (w₀ ^ 2) 2 i, ← pow_mul]
  field_simp
  ring

/-- The degree of `qPoly` in `t`. -/
theorem natDegree_qPoly_le {α β : ℕ → ℝ} {i M : ℕ} (hα : α i ≠ 0 → i ≤ M)
    (hβ : β i ≠ 0 → i + 1 ≤ M) : (qPoly α β i).natDegree ≤ M := by
  unfold qPoly
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · by_cases h0 : α i = 0
    · simp [h0]
    · exact (natDegree_C_mul_X_pow_le _ _).trans (hα h0)
  · by_cases h0 : β i = 0
    · simp [h0]
    · exact (natDegree_C_mul_X_pow_le _ _).trans (hβ h0)

theorem coeff_qPoly (α β : ℕ → ℝ) (i M : ℕ) :
    (qPoly α β i).coeff M = (if M = i then 2 ^ i * α i else 0)
      + (if M = i + 1 then 2 ^ i * β i else 0) := by
  rw [qPoly, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]

/-- **`∂_t^{M+1} h_y = 0`** if `h_y` has degree at most `M` in `t`. -/
theorem htk_eq_zero {K : ℕ} {α β : ℕ → ℝ} {M : ℕ}
    (hdeg : ∀ i < K, (α i ≠ 0 → i ≤ M) ∧ (β i ≠ 0 → i + 1 ≤ M)) (y t : ℝ) :
    htk K α β (M + 1) y t = 0 := by
  unfold htk
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [iterate_derivative_eq_zero (Nat.lt_succ_of_le
    (natDegree_qPoly_le (hdeg i hi').1 (hdeg i hi').2)), eval_zero, mul_zero]

/-- **`∂_t^M h_y = M! p_M(y)`** if `h_y` has degree at most `M` in `t`. -/
theorem htk_top {K : ℕ} {α β : ℕ → ℝ} {M : ℕ}
    (hdeg : ∀ i < K, (α i ≠ 0 → i ≤ M) ∧ (β i ≠ 0 → i + 1 ≤ M)) (y t : ℝ) :
    htk K α β M y t
      = ∑ i ∈ Finset.range K, y ^ (2 * i) * (M.factorial * (qPoly α β i).coeff M) := by
  unfold htk
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hle := natDegree_qPoly_le (hdeg i hi').1 (hdeg i hi').2
  have h0 : (derivative^[M] (qPoly α β i)).natDegree ≤ 0 :=
    (natDegree_iterate_derivative _ M).trans (by omega)
  rw [eq_C_of_natDegree_le_zero h0, eval_C, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

/-- `h_y` is a polynomial in `y`. -/
theorem analyticOnNhd_htk (K : ℕ) (α β : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    AnalyticOnNhd ℝ (fun y => htk K α β k y t) univ := fun y _ => by
  unfold htk
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow _).mul analyticAt_const

/-! ### The derivatives `∂_t^k φ` -/

section tower

variable {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ} (hk : m + 2 < h + 1)
  (j : Fin (d ⟨m + 2, hk⟩))

/-- The unit vector of the weight `ω` of the edge `v' → v`. -/
noncomputable def eW : (layered d False).Param := EuclideanSpace.single (edgeIdx hd hk j) 1

/-- `f_k = ∂_t^k φ` with `∂_t = ω⁻¹ ∂_ω`. -/
noncomputable def tower (φ : (layered d False).Param → ℝ) :
    ℕ → (layered d False).Param → ℝ
  | 0 => φ
  | k + 1 => fun θ => fderiv ℝ (tower φ k) θ (eW hd hk j)
      / Graph.weight θ (lowV hd hk) (topV hk j)

theorem weight_add_eW (θ : (layered d False).Param) (s : ℝ) :
    Graph.weight (θ + s • eW hd hk j) (lowV hd hk) (topV hk j)
      = Graph.weight θ (lowV hd hk) (topV hk j) + s := by
  rw [weight_eq_edgeIdx, weight_eq_edgeIdx]
  simp [eW]

theorem add_eW_apply_of_inNet {i : (layered d False).Index} (hi : InNet (lowV hd hk) i)
    (θ : (layered d False).Param) (s : ℝ) : (θ + s • eW hd hk j) i = θ i := by
  have hne : i ≠ edgeIdx hd hk j := fun he => edgeIdx_not_inNet hd hk j (he ▸ hi)
  simp [eW, hne]

/-- The weight coordinate of `∇_θ u_{v'}(x)` vanishes. -/
theorem weight_gradient_lowV (hσ : Differentiable ℝ σ) (θ : (layered d False).Param) (x : ℝ) :
    Graph.weight (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ) (lowV hd hk) (topV hk j) = 0 := by
  rw [weight_eq_edgeIdx]
  exact gradient_pa_apply_eq_zero hσ θ x _ (edgeIdx_not_inNet hd hk j)

theorem contDiffOn_tower {φ : (layered d False).Param → ℝ} {O : Set (layered d False).Param}
    (hO : IsOpen O) (hwO : ∀ θ ∈ O, Graph.weight θ (lowV hd hk) (topV hk j) ≠ 0)
    (hφ : ContDiffOn ℝ ∞ φ O) : ∀ k, ContDiffOn ℝ ∞ (tower hd hk j φ k) O
  | 0 => hφ
  | k + 1 => by
    have h1 := ((contDiffOn_tower hO hwO hφ k).fderiv_of_isOpen hO (m := ∞) le_rfl).clm_apply
      (contDiffOn_const (c := eW hd hk j))
    exact h1.div (Graph.contDiff_weight _ _).contDiffOn hwO

variable (hd1 : d ⟨m + 1, by omega⟩ = 1)

include hd1 in
/-- **`F^x f_k = ω (σ(u') f_{k+1} + σ'(u') F'^x f_k)`** where `ω ≠ 0`. -/
theorem fderiv_gradient_tower (hσ : Differentiable ℝ σ) (φ : (layered d False).Param → ℝ)
    (k : ℕ) {θ : (layered d False).Param} (hwO : Graph.weight θ (lowV hd hk) (topV hk j) ≠ 0)
    (x : ℝ) :
    fderiv ℝ (tower hd hk j φ k) θ (∇ (fun θ' => pa σ θ' x (topV hk j)) θ)
      = Graph.weight θ (lowV hd hk) (topV hk j)
        * (σ (pa σ θ x (lowV hd hk)) * tower hd hk j φ (k + 1) θ
          + deriv σ (pa σ θ x (lowV hd hk))
            * fderiv ℝ (tower hd hk j φ k) θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ)) := by
  have hnb : ¬ (layered d False).biased (topV hk j) :=
    fun h' => (biased_iff hd (v := topV hk j) (by simp [topV])).mp h'
  rw [fderiv_gradient_pa_single hd hk hd1 hσ j, Graph.bias_of_not_biased _ hnb, add_zero]
  show _ = _ * (_ * (fderiv ℝ (tower hd hk j φ k) θ (eW hd hk j)
    / Graph.weight θ (lowV hd hk) (topV hk j)) + _)
  rw [eW]
  field_simp

/-- **One step of the descent.** If `σ(u') f_{k+1} + σ'(u') F'^x f_k = σ(u') P(σ(u'), t)` on an
open set where `ω ≠ 0`, then `σ(u') f_{k+2} + σ'(u') F'^x f_{k+1} = σ(u') P'(σ(u'), t)`, where
`P'` is the derivative of `P` in `t`. -/
theorem tower_step (hσ : AnalyticOnNhd ℝ σ univ) {φ : (layered d False).Param → ℝ}
    {O : Set (layered d False).Param} (hO : IsOpen O)
    (hwO : ∀ θ ∈ O, Graph.weight θ (lowV hd hk) (topV hk j) ≠ 0) (hφ : ContDiffOn ℝ ∞ φ O)
    (k : ℕ) (x : ℝ) {P P' : ℝ → ℝ → ℝ} (hP : ∀ y t, HasDerivAt (P y) (P' y t) t)
    (hid : ∀ θ ∈ O, σ (pa σ θ x (lowV hd hk)) * tower hd hk j φ (k + 1) θ
      + deriv σ (pa σ θ x (lowV hd hk))
        * fderiv ℝ (tower hd hk j φ k) θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ)
      = σ (pa σ θ x (lowV hd hk))
        * P (σ (pa σ θ x (lowV hd hk))) (Graph.weight θ (lowV hd hk) (topV hk j) ^ 2 / 2)) :
    ∀ θ ∈ O, σ (pa σ θ x (lowV hd hk)) * tower hd hk j φ (k + 2) θ
      + deriv σ (pa σ θ x (lowV hd hk))
        * fderiv ℝ (tower hd hk j φ (k + 1)) θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ)
      = σ (pa σ θ x (lowV hd hk))
        * P' (σ (pa σ θ x (lowV hd hk))) (Graph.weight θ (lowV hd hk) (topV hk j) ^ 2 / 2) := by
  intro θ hθ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set f := tower hd hk j φ k with hf_def
  set f₁ := tower hd hk j φ (k + 1) with hf₁_def
  set e := eW hd hk j with he_def
  set V := ∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ with hV_def
  set y := σ (pa σ θ x (lowV hd hk)) with hy_def
  set a := deriv σ (pa σ θ x (lowV hd hk)) with ha_def
  set w₀ := Graph.weight θ (lowV hd hk) (topV hk j) with hw_def
  have hw0 : w₀ ≠ 0 := hwO θ hθ
  have hfc : ContDiffOn ℝ ∞ f O := contDiffOn_tower hd hk j hO hwO hφ k
  have hf₁c : ContDiffOn ℝ ∞ f₁ O := contDiffOn_tower hd hk j hO hwO hφ (k + 1)
  have hfθ : ContDiffAt ℝ ∞ f θ := hfc.contDiffAt (hO.mem_nhds hθ)
  have hf₁d : DifferentiableAt ℝ f₁ θ :=
    (hf₁c.contDiffAt (hO.mem_nhds hθ)).differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    ((hfc.fderiv_of_isOpen hO (m := ∞) le_rfl).contDiffAt (hO.mem_nhds hθ)).differentiableAt
      (by simp)
  -- the line `s ↦ θ + s e`
  have hl : HasDerivAt (fun s : ℝ => θ + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
  have hline : ∀ᶠ s in 𝓝 (0 : ℝ), θ + s • e ∈ O :=
    hl.continuousAt.eventually_mem (by simpa using hO.mem_nhds hθ)
  have hL : (fun s : ℝ => y * f₁ (θ + s • e) + a * fderiv ℝ f (θ + s • e) V)
      =ᶠ[𝓝 0] fun s => y * P y ((w₀ + s) ^ 2 / 2) := by
    filter_upwards [hline] with s hs
    have h1 := hid _ hs
    have hc : ∀ i, InNet (lowV hd hk) i → (θ + s • e) i = θ i := fun i hi =>
      add_eW_apply_of_inNet hd hk j hi θ s
    rw [pa_congr σ x _ hc, gradient_pa_congr σ x _ hc, weight_add_eW] at h1
    exact h1
  -- the derivatives at `s = 0`
  have hD1 : HasDerivAt (fun s : ℝ => f₁ (θ + s • e)) (fderiv ℝ f₁ θ e) 0 := by
    have h1 : HasFDerivAt f₁ (fderiv ℝ f₁ θ) (θ + (0 : ℝ) • e) := by
      simpa using hf₁d.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hl
  have hD2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (θ + s • e) V)
      (fderiv ℝ (fderiv ℝ f) θ e V) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) θ) (θ + (0 : ℝ) • e) := by
      simpa using hdf.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (θ + s • e)) (fderiv ℝ (fderiv ℝ f) θ e) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) hl
    have h3 := HasDerivAt.clm_apply (c := fun s : ℝ => fderiv ℝ f (θ + s • e))
      (u := fun _ : ℝ => V) h2 (hasDerivAt_const (0 : ℝ) V)
    convert h3 using 1
    rw [map_zero, add_zero]
  have hin : HasDerivAt (fun s : ℝ => (w₀ + s) ^ 2 / 2) w₀ 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add w₀).pow 2).div_const 2
    simpa using this
  have hD3 : HasDerivAt (fun s : ℝ => y * P y ((w₀ + s) ^ 2 / 2))
      (y * (P' y (w₀ ^ 2 / 2) * w₀)) 0 := by
    have h1 : HasDerivAt (P y) (P' y (w₀ ^ 2 / 2)) ((fun s : ℝ => (w₀ + s) ^ 2 / 2) 0) := by
      simpa using hP y (w₀ ^ 2 / 2)
    exact (h1.comp (0 : ℝ) hin).const_mul y
  have hLd := (hD1.const_mul y).add (hD2.const_mul a)
  have huniq := hLd.unique (hD3.congr_of_eventuallyEq hL)
  -- `∂_ω f₁ = ω f_{k+2}`
  have he1 : fderiv ℝ f₁ θ e = w₀ * tower hd hk j φ (k + 2) θ := by
    show _ = w₀ * (fderiv ℝ f₁ θ e / w₀)
    field_simp
  -- `∂_ω F'^x f = F'^x ∂_ω f = ω F'^x f₁`
  have hsymm : fderiv ℝ (fderiv ℝ f) θ e V = fderiv ℝ (fderiv ℝ f) θ V e :=
    (hfθ.isSymmSndFDerivAt (by simp)) e V
  have hev : (fun θ' => fderiv ℝ f θ' e)
      =ᶠ[𝓝 θ] fun θ' => Graph.weight θ' (lowV hd hk) (topV hk j) * f₁ θ' := by
    filter_upwards [hO.mem_nhds hθ] with θ' hθ'
    have := hwO θ' hθ'
    show _ = _ * (fderiv ℝ f θ' e / _)
    field_simp
  have hA : HasFDerivAt (fun θ' => fderiv ℝ f θ' e)
      ((fderiv ℝ f θ).comp 0 + (fderiv ℝ (fderiv ℝ f) θ).flip e) θ :=
    hdf.hasFDerivAt.clm_apply (hasFDerivAt_const e θ)
  have hB : HasFDerivAt (fun θ' => Graph.weight θ' (lowV hd hk) (topV hk j) * f₁ θ')
      (w₀ • fderiv ℝ f₁ θ + f₁ θ • Graph.weightL (G := layered d False) (lowV hd hk) (topV hk j))
      θ :=
    (Graph.hasFDerivAt_weight _ _ θ).mul hf₁d.hasFDerivAt
  have hV0 : Graph.weight V (lowV hd hk) (topV hk j) = 0 := weight_gradient_lowV hd hk j hσd θ x
  have hAB := congrArg (fun L => L V) (hA.fderiv.symm.trans (hev.fderiv_eq.trans hB.fderiv))
  simp only [add_apply, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.flip_apply, zero_add,
    smul_apply, smul_eq_mul, Graph.weightL_apply,
    hV0, mul_zero, add_zero] at hAB
  rw [he1, hsymm, hAB] at huniq
  apply mul_left_cancel₀ hw0
  linear_combination huniq

include hd1 in
/-- **Equation `na-eq:descent`, cleared form.** Let `(A, B)` be exact at `v` by means of `φ` on
`O × J`, with `A = ∑_{i<K} α_i z^{2i+1}`, `B = ∑_{i<K} β_i z^{2i+1}`, and `ω ≠ 0` on `O`. Then
`σ(u') f_{k+1} + σ'(u') F'^x f_k = σ(u') ∂_t^k h_{σ(u')}(t)` on `O × J` for every `k`. -/
theorem tower_identity (hσ : AnalyticOnNhd ℝ σ univ) {φ : (layered d False).Param → ℝ}
    {O : Set (layered d False).Param} (hO : IsOpen O)
    (hwO : ∀ θ ∈ O, Graph.weight θ (lowV hd hk) (topV hk j) ≠ 0) (hφ : ContDiffOn ℝ ∞ φ O)
    {J : Set ℝ} {K : ℕ} {α β : ℕ → ℝ}
    (hex : ∀ θ ∈ O, ∀ x ∈ J, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x (topV hk j)) θ)
      = (∑ i ∈ Finset.range K, α i * pa σ θ x (topV hk j) ^ (2 * i + 1))
        + tw θ (topV hk j) * ∑ i ∈ Finset.range K, β i * pa σ θ x (topV hk j) ^ (2 * i + 1))
    (k : ℕ) : ∀ x ∈ J, ∀ θ ∈ O, σ (pa σ θ x (lowV hd hk)) * tower hd hk j φ (k + 1) θ
      + deriv σ (pa σ θ x (lowV hd hk))
        * fderiv ℝ (tower hd hk j φ k) θ (∇ (fun θ' => pa σ θ' x (lowV hd hk)) θ)
      = σ (pa σ θ x (lowV hd hk))
        * htk K α β k (σ (pa σ θ x (lowV hd hk)))
          (Graph.weight θ (lowV hd hk) (topV hk j) ^ 2 / 2) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  induction k with
  | zero =>
    intro x hx θ hθ
    have h1 := hex θ hθ x hx
    have h2 : fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x (topV hk j)) θ) = _ :=
      fderiv_gradient_tower hd hk j hd1 hσd φ 0 (hwO θ hθ) x
    rw [h2, pa_single hd hk hd1,
      tw_single hd hk hd1, Graph.bias_of_not_biased _
        (fun h' => (biased_iff hd (v := topV hk j) (by simp [topV])).mp h'), add_zero,
      show Graph.weight θ (lowV hd hk) (topV hk j) ^ 2 / 2
        * ∑ i ∈ Finset.range K, β i * (Graph.weight θ (lowV hd hk) (topV hk j)
          * σ (pa σ θ x (lowV hd hk))) ^ (2 * i + 1)
        = Graph.weight θ (lowV hd hk) (topV hk j) ^ 2 / 2
        * ∑ i ∈ Finset.range K, β i * (Graph.weight θ (lowV hd hk) (topV hk j)
          * σ (pa σ θ x (lowV hd hk))) ^ (2 * i + 1) from rfl, htk_zero] at h1
    apply mul_left_cancel₀ (hwO θ hθ)
    linear_combination h1
  | succ k ih =>
    intro x hx
    exact tower_step hd hk j hσ hO hwO hφ k x (hasDerivAt_htk K α β k) (ih x hx)

end tower

end NonPoly

end ConservationLaws
