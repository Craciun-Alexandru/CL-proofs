/-
The case `z₀ ≠ 0`, `q ≥ 2` of the splitting at a layer of width one.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Theorem
`app-thm:analytic` for polynomials without biases, paragraph "Splitting at a layer of width one",
the last case.

Let `σ = s = a (z - z₀)^r + c` with `z₀ ≠ 0`, so that `σ_{r-1} ≠ 0` and `p = r - 1`. On an open set
`U` of parameters a law `H` satisfies, with `π = ∇_ϑ H`, `ν = ∇_s H` and `β ≠ 0`,

  `⟨π, ∇_ϑ z_ϑ(x)⟩ = β (z_ϑ(x) - z₀)`,  `⟨ν, ∇_s F(ξ; s)⟩ = -r β (ξ - c) F'(ξ; s)`.

Instead of the first integrals of a vector field on the parameters `s` of the tail, one extra
variable suffices. Fix `ξ₁` with `ξ₁ ≠ c` and `F'(ξ₁; s₀) ≠ 0`, and let `μ ↦ s(μ)` be an integral
curve of `w(s) = ∇_s F(ξ₁; s) / (r (ξ₁ - c) F'(ξ₁; s))` with `s(0) = s₀` (Picard–Lindelöf). By the
second equation `⟨ν, w⟩ = -β`. Put `K(ϑ) = H(ϑ, s(½‖W_q‖² - ½‖W_q(ϑ₀)‖²))`. Then
`∇K = π - β W_q` (the vector `W_q` in the coordinates of the last layer of the head), and by
Euler's identity for that layer `⟨∇K, ∇_ϑ z_ϑ(x)⟩ = β (z_ϑ(x) - z₀) - β z_ϑ(x) = -β z₀`, a constant
in `x`. So `K` is a law of the coefficient fields of case (S) of the head, and near a generic
`ϑ₀` its gradient is `∑ t_{ℓ,k} ζ_{ℓ,k}` with continuous `t_{ℓ,k}` which are functions of the
`Λ_{ℓ,k}` (`layered.gradient_eq_sum_zeta_of_const`). By equation `pt-defect` the equation reads
`∑ t_{ℓ,k} S_{ℓ,k}(x) Δ(u_{ℓ,k}(x)) = -β z₀`, and Lemma `pt-insert` (with `p = r - 1 ≥ 1`) gives
`t_{ℓ,k} = 0`, hence `β z₀ = 0`, a contradiction.

* `Graph.inner_zeta_field_of_out`: Euler's identity `⟨ζ_o, ∇_θ f^o_θ(x)⟩ = u_o(x)` at an output.
* `layered.hasGradientAt_comp_split`: the gradient of `ϑ ↦ H(ϑ, s(μ(ϑ)))`.
* `layered.shiftedSplitExcluded`: the statement `ShiftedSplitExcluded s` for every polynomial
  `s` of degree at least `2`.
-/
import ConservationLaws.Poly.SplitHead
import ConservationLaws.Poly.SplitLaw
import ConservationLaws.Poly.NoWidthOneMain

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set Metric
open _root_.Polynomial
open scoped Classical RealInnerProductSpace Gradient

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **Euler's identity for the weights into an output** without bias and without outgoing
edges: `⟨ζ_o, ∇_θ f^o_θ(x)⟩ = u_o(x)`. -/
theorem inner_zeta_field_of_out {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (r : ℝ) (θ : G.Param)
    (x : G.Input → ℝ) (o : G.Output) (hout : ∀ t, ¬ G.adj o t) (hnb : ¬ G.biased o) :
    ⟪zeta 1 0 r (o : V) θ, (G.family σ ∅).field θ x o⟫ = G.pre σ θ x o := by
  rw [inner_eq]
  have hb : ∑ v, bias (zeta 1 0 r (o : V) θ) v * bias ((G.family σ ∅).field θ x o) v = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [bias_zeta]
      by_cases hv : v = (o : V)
      · subst hv; rw [ite_eq_left rfl, ite_eq_right hnb, zero_mul]
      · rw [ite_eq_right hv, zero_mul]
  rw [hb, add_zero]
  simp_rw [weight_zeta_mul_weight_field hσ]
  have h2 : ∀ a t, (if a = (o : V) then -(r * G.act σ θ x a * (weight θ a t * G.back σ θ x o t))
      else 0) = 0 := by
    intro a t
    by_cases ha : a = (o : V)
    · subst ha; rw [ite_eq_left rfl, weight_of_not_adj θ (hout t)]; ring
    · rw [ite_eq_right ha]
  simp only [h2, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, back_self, mul_one,
    one_mul]
  rw [pre_eq, bias_of_not_biased θ hnb, add_zero]

end Graph

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

section split

variable {q m : ℕ} (hqm : q + m = h) (hq : q < h)

/-- The head part of an extension from the tail vanishes. -/
theorem headPar_ext_tail (s' : (layered (tailArch d q m hqm) False).Param) :
    headPar hq (Graph.ext (G := layered d False) (embTail d q m hqm) s') = 0 := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_headPar, Graph.weight_zero]
    by_cases hav : (layered (headArch d q hq) False).adj a v
    · have hav' : a.1.val + 1 = v.1.val := hav
      have hv := v.1.isLt
      refine Graph.weight_ext_of_notMem_left _ (notMem_range_embTail hqm ?_) _
      show (embHead d q hq a).1.val < q
      simp [embHead]; omega
    · rw [Graph.weight_of_not_adj _ ((embHead_adj d q hq a v).not.mp hav)]
  · rw [Graph.bias_of_not_biased (G := layered (headArch d q hq) False) _ (fun h => h.1),
      Graph.bias_zero]

/-- The tail part of an extension from the head vanishes. -/
theorem tailPar_ext_head (ϑ : (layered (headArch d q hq) False).Param) :
    tailPar hqm (Graph.ext (G := layered d False) (embHead d q hq) ϑ) = 0 := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_tailPar, Graph.weight_zero]
    by_cases hav : (layered (tailArch d q m hqm) False).adj a v
    · have hav' : a.1.val + 1 = v.1.val := hav
      refine Graph.weight_ext_of_notMem_right _ _ (notMem_range_embHead ?_)
      rw [embTail_fst]; omega
    · rw [Graph.weight_of_not_adj _ ((embTail_adj hqm a v).not.mp hav)]
  · rw [Graph.bias_of_not_biased (G := layered (tailArch d q m hqm) False) _ (fun h => h.1),
      Graph.bias_zero]

theorem headPar_split (ϑ : (layered (headArch d q hq) False).Param)
    (s' : (layered (tailArch d q m hqm) False).Param) :
    headPar hq (Graph.ext (G := layered d False) (embHead d q hq) ϑ
      + Graph.ext (G := layered d False) (embTail d q m hqm) s') = ϑ := by
  rw [headPar, ← Graph.restrL_apply, map_add, Graph.restrL_apply, Graph.restrL_apply,
    Graph.restr_ext (embHead_injective d q hq) (embHead_adj d q hq) (fun v h => h.1), ← headPar,
    headPar_ext_tail hqm hq, add_zero]

theorem tailPar_split (ϑ : (layered (headArch d q hq) False).Param)
    (s' : (layered (tailArch d q m hqm) False).Param) :
    tailPar hqm (Graph.ext (G := layered d False) (embHead d q hq) ϑ
      + Graph.ext (G := layered d False) (embTail d q m hqm) s') = s' := by
  rw [tailPar, ← Graph.restrL_apply, map_add, Graph.restrL_apply, Graph.restrL_apply,
    Graph.restr_ext (embTail_injective hqm) (embTail_adj hqm) (fun v h => h.1), ← tailPar,
    tailPar_ext_head hqm hq, zero_add]

/-- **The gradient of `ϑ ↦ H(ϑ, s(μ(ϑ)))`**: if `μ` has the gradient `μ'` at `ϑ` and the curve
`s` has the velocity `s'` at `μ(ϑ)`, the gradient is `∇_ϑ H + ⟨∇_s H, s'⟩ μ'`. -/
theorem hasGradientAt_comp_split {H : (layered d False).Param → ℝ}
    {μ : (layered (headArch d q hq) False).Param → ℝ}
    {α : ℝ → (layered (tailArch d q m hqm) False).Param}
    {ϑ μ' : (layered (headArch d q hq) False).Param}
    {α' : (layered (tailArch d q m hqm) False).Param} (hμ : HasGradientAt μ μ' ϑ)
    (hα : HasDerivAt α α' (μ ϑ))
    (hH : DifferentiableAt ℝ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
      + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ)))) :
    HasGradientAt (fun ϑ => H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
        + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ))))
      (headPar hq (∇ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
          + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ))))
        + ⟪tailPar hqm (∇ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
          + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ)))), α'⟫ • μ') ϑ := by
  set J := fun ϑ => Graph.ext (G := layered d False) (embHead d q hq) ϑ
    + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ)) with hJ
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (Graph.extL (G := layered d False) (embHead d q hq)).hasFDerivAt (x := ϑ)
  have h2 := hα.hasFDerivAt.comp ϑ (hasGradientAt_iff_hasFDerivAt.mp hμ)
  have h3 := (Graph.extL (G := layered d False) (embTail d q m hqm)).hasFDerivAt.comp ϑ h2
  have hJd := h1.add h3
  have hHd := hasGradientAt_iff_hasFDerivAt.mp hH.hasGradientAt
  refine (hHd.comp ϑ hJd).congr_fderiv ?_
  have k1 : ∀ η, ⟪∇ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
        + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ))), Graph.ext (G := layered d False) (embHead d q hq) η⟫
      = ⟪headPar hq (∇ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
        + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ)))), η⟫ := fun η => by
    rw [real_inner_comm, Graph.inner_ext (embHead_injective d q hq) (embHead_adj d q hq),
      real_inner_comm]; rfl
  have k2 : ∀ η, ⟪∇ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
        + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ))), Graph.ext (G := layered d False) (embTail d q m hqm) η⟫
      = ⟪tailPar hqm (∇ H (Graph.ext (G := layered d False) (embHead d q hq) ϑ
        + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ)))), η⟫ := fun η => by
    rw [real_inner_comm, Graph.inner_ext (embTail_injective hqm) (embTail_adj hqm),
      real_inner_comm]; rfl
  ext η
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  simp [inner_add_right]
  rw [← inner_gradient_left, ← inner_gradient_left, k1, k2, inner_add_left, real_inner_smul_left]
  ring

end split

/-- **The case `z₀ ≠ 0`, `q ≥ 2` of the splitting** (paragraph "Splitting at a layer of width
one", last case): for every polynomial `s` of degree `r ≥ 2` the statement
`ShiftedSplitExcluded s` holds. -/
theorem shiftedSplitExcluded {s : ℝ[X]} (hr : 2 ≤ s.natDegree) : ShiftedSplitExcluded s := by
  intro h q m d hqm hq2 hm2 hpos hd0 hdq hlast hmin z₀ c hz₀ hs U hU hUne H hH horth hgen
  have hq : q < h := by omega
  have hm : 1 ≤ m := by omega
  have hq1 : 1 ≤ q := by omega
  set r := s.natDegree with hrdef
  -- the second exponent is `r - 1`
  have hsp : s.coeff (r - 1) ≠ 0 := by
    intro h0
    have e := shift_eq hr hs
    rw [← hrdef, h0, neg_zero, zero_div] at e
    exact hz₀ e
  have hp : r - 1 < r := by omega
  have hgap : ∀ i, r - 1 < i → i < r → s.coeff i = 0 := fun i h1 h2 => by omega
  have hσd : Differentiable ℝ fun z => s.eval z := Polynomial.differentiable s
  have hσa : AnalyticOnNhd ℝ (fun z => s.eval z) univ :=
    AnalyticStatement.IsPoly.analyticOnNhd ⟨s, rfl⟩
  -- the head
  set e := headArch d q hq with he
  have hposH : ∀ ℓ, 0 < e ℓ := headArch_pos hpos q hq
  have hfirstH : e 0 = 1 := (congrArg d (Fin.ext (by simp))).trans hd0
  have hlastH : e (Fin.last q) = 1 := (congrArg d (Fin.ext (by simp))).trans hdq
  have hdH : ∀ ℓ : Fin (q + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ q → 2 ≤ e ℓ :=
    fun ℓ h1 h2 => hmin ⟨ℓ, by omega⟩ h1 (show (ℓ : ℕ) < q by omega)
  have hNR : r * (r - (r - 1)) ≤ r ^ (q - 1) := by
    rw [show r - (r - 1) = 1 by omega, mul_one]
    exact Nat.le_self_pow (by omega) r
  obtain ⟨g, hg, ⟨ϑg, hϑg⟩, hgen'⟩ :=
    gradient_eq_sum_zeta_of_const (by omega : 2 ≤ q) e hfirstH hlastH hposH hdH hr hp hsp hgap hNR
  set oH := headOut d hpos q hq with hoHdef
  have hoH : (layered e False).IsOutput oH := isOutput_headOut hpos hq1 hq
  have hnbH : ∀ v, ¬ (layered e False).biased v := fun v h => h.1
  -- a generic parameter in `U`
  have hgH : AnalyticOnNhd ℝ (fun θ => g (headPar hq θ)) univ := fun θ _ =>
    (hg _ (mem_univ _)).comp
      ((Graph.restrL (G := layered d False) (G' := layered e False) (embHead d q hq)).analyticAt θ)
  have hgH0 : g (headPar hq (Graph.ext (G := layered d False) (embHead d q hq) ϑg)) ≠ 0 := by
    rw [headPar, Graph.restr_ext (embHead_injective d q hq) (embHead_adj d q hq) hnbH]
    exact hϑg
  obtain ⟨θ₀, hθ₀U, hθ₀g⟩ :=
    (Family.dense_ne_zero_of_analytic hgH hgH0).inter_open_nonempty U hU hUne
  -- the coefficient `β`
  set βθ : (layered d False).Param → ℝ := fun θ =>
    if hθ : θ ∈ U then (hgen θ hθ).2.choose else 0 with hβθ
  have hβ : ∀ θ (hθ : θ ∈ U), βθ θ ≠ 0 ∧
      (splitPolys hqm hm hpos s θ (∇ H θ)).P
        = C (βθ θ) * ((splitPolys hqm hm hpos s θ (∇ H θ)).Z - C z₀) ∧
      (splitPolys hqm hm hpos s θ (∇ H θ)).Q
        = -(C ((r : ℝ) * βθ θ) * (X - C c) * (splitPolys hqm hm hpos s θ (∇ H θ)).B) := by
    intro θ hθ
    have e1 : βθ θ = (hgen θ hθ).2.choose := by simp only [hβθ, dite_eq_left hθ]
    rw [e1]
    exact (hgen θ hθ).2.choose_spec
  -- the point `ξ₁`
  set s₀ := tailPar hqm θ₀ with hs₀
  set oT := tailOut hqm hpos with hoTdef
  set iT := tailIn hqm hpos with hiTdef
  have hoT : (layered (tailArch d q m hqm) False).IsOutput oT :=
    (isOutput_iff (tailArch_pos hqm hpos) (by omega) _).2 rfl
  have hB₀ : (splitPolys hqm hm hpos s θ₀ (∇ H θ₀)).B ≠ 0 :=
    (splitGen_props hqm hq1 hm hpos hdq hlast (by omega) (hgen θ₀ hθ₀U).1 _).2.2
  obtain ⟨ξ₁, hξ₁⟩ : ∃ ξ, ((X - C c) * (splitPolys hqm hm hpos s θ₀ (∇ H θ₀)).B).eval ξ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero (X_sub_C_ne_zero c) hB₀ (Polynomial.funext fun ξ => by simpa using hcon ξ)
  rw [eval_mul, eval_sub, eval_X, eval_C] at hξ₁
  have hξc : ξ₁ - c ≠ 0 := left_ne_zero_of_mul hξ₁
  have hB₁ : (splitPolys hqm hm hpos s θ₀ (∇ H θ₀)).B.eval ξ₁ ≠ 0 := right_ne_zero_of_mul hξ₁
  -- the vector field `w` on the parameters of the tail
  set bs : (layered (tailArch d q m hqm) False).Param → ℝ := fun s' =>
    backSum (fun z => s.eval z) s' ξ₁ oT iT with hbs
  set fT : (layered (tailArch d q m hqm) False).Param → (layered (tailArch d q m hqm) False).Param :=
    fun s' => ((layered (tailArch d q m hqm) False).family (fun z => s.eval z) ∅).field s'
      (inp ξ₁) ⟨oT, hoT⟩ with hfT
  set wv : (layered (tailArch d q m hqm) False).Param → (layered (tailArch d q m hqm) False).Param :=
    fun s' => ((r : ℝ) * (ξ₁ - c) * bs s')⁻¹ • fT s' with hwv
  have hbsa : ∀ s', AnalyticAt ℝ bs s' := by
    intro s'
    simp only [hbs, backSum]
    refine Finset.analyticAt_fun_sum _ fun t _ => AnalyticAt.fun_mul ?_ ?_
    · rw [Graph.weight_eq_weightL]; exact (Graph.weightL _ _).analyticAt s'
    · exact analyticAt_back hσa _ _ _ _
  have hbsc : Continuous bs := continuous_iff_continuousAt.2 fun s' => (hbsa s').continuousAt
  have hfTc : ContDiff ℝ 1 fT := Graph.contDiff_field _ hσa _ _
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hwvd : ∀ s', bs s' ≠ 0 → ContDiffAt ℝ 1 wv s' := by
    intro s' hs'
    have h1 : ContDiffAt ℝ 1 (fun s' => ((r : ℝ) * (ξ₁ - c) * bs s')⁻¹) s' :=
      (contDiffAt_const.mul (hbsa s').contDiffAt).inv (mul_ne_zero (mul_ne_zero hr0 hξc) hs')
    exact h1.smul hfTc.contDiffAt
  have hbs₀ : bs s₀ ≠ 0 := by
    have : (splitPolys hqm hm hpos s θ₀ (∇ H θ₀)).B.eval ξ₁ = bs s₀ := eval_backSumPoly _ _ _ _ _
    rwa [← this]
  -- the integral curve
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (hwvd s₀ hbs₀).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hαc0 : ContinuousAt α 0 :=
    (hα 0 (by constructor <;> linarith)).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), bs (α t) ≠ 0 := by
    have hmem : {s' | bs s' ≠ 0} ∈ 𝓝 (α 0) := by
      rw [hα0]; exact (isOpen_ne_fun hbsc continuous_const).mem_nhds hbs₀
    exact hαc0 hmem
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  set ε' := min ε δ with hε'
  have hε'0 : 0 < ε' := lt_min hε hδ
  have hα' : ∀ t ∈ Ioo (-ε') ε', HasDerivAt α (wv (α t)) t := fun t ht =>
    hα t ⟨by have := min_le_left ε δ; linarith [ht.1], by
      have := min_le_left ε δ; linarith [ht.2]⟩
  have hαbs : ∀ t ∈ Ioo (-ε') ε', bs (α t) ≠ 0 := fun t ht => hδev (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    have := min_le_right ε δ
    constructor <;> linarith [ht.1, ht.2])
  have hαC : ContDiffOn ℝ 1 α (Ioo (-ε') ε') := by
    have e1 : ((1 : ℕ) : WithTop ℕ∞) = 0 + 1 := by norm_num
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from e1, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (hα' t ht).differentiableAt.differentiableWithinAt, fun h => ?_, ?_⟩
    · exact absurd h (by decide)
    · rw [contDiffOn_zero]
      refine ContinuousOn.congr (f := wv ∘ α) (fun t ht => ?_) fun t ht => (hα' t ht).deriv
      exact ((hwvd _ (hαbs t ht)).continuousAt.comp
        (hα' t ht).continuousAt).continuousWithinAt
  -- the function `K`
  set ϑ₀ := headPar hq θ₀ with hϑ₀
  set Λo : (layered e False).Param → ℝ := Graph.Lambda 1 0 (r : ℝ) oH with hΛo
  set μ : (layered e False).Param → ℝ := fun ϑ => Λo ϑ - Λo ϑ₀ with hμ
  have hμg : ∀ ϑ, HasGradientAt μ (Graph.zeta 1 0 (r : ℝ) oH ϑ) ϑ := fun ϑ =>
    (Graph.hasGradientAt_Lambda 1 0 (r : ℝ) oH ϑ).sub_const _
  have hμc : ContDiff ℝ 1 μ := (Graph.contDiff_Lambda 1 0 (r : ℝ) oH).sub contDiff_const
  set J : (layered e False).Param → (layered d False).Param := fun ϑ =>
    Graph.ext (G := layered d False) (embHead d q hq) ϑ
      + Graph.ext (G := layered d False) (embTail d q m hqm) (α (μ ϑ)) with hJ
  set K : (layered e False).Param → ℝ := fun ϑ => H (J ϑ) with hK
  set O₁ : Set (layered e False).Param := μ ⁻¹' Ioo (-ε') ε' ∩ J ⁻¹' U with hO₁
  have hJC : ContDiffOn ℝ 1 J (μ ⁻¹' Ioo (-ε') ε') := by
    have h1 : ContDiffOn ℝ 1 (fun ϑ => α (μ ϑ)) (μ ⁻¹' Ioo (-ε') ε') :=
      hαC.comp hμc.contDiffOn fun ϑ hϑ => hϑ
    exact (Graph.extL (G := layered d False) (embHead d q hq)).contDiff.contDiffOn.add
      ((Graph.extL (G := layered d False) (embTail d q m hqm)).contDiff.comp_contDiffOn h1)
  have hO₁ : IsOpen O₁ :=
    hJC.continuousOn.isOpen_inter_preimage (isOpen_Ioo.preimage hμc.continuous) hU
  have hJ₀ : J ϑ₀ = θ₀ := by
    simp only [hJ, hμ, sub_self, hα0]
    exact (eq_ext_headPar_add_ext_tailPar hqm hm θ₀).symm
  have hϑ₀O : ϑ₀ ∈ O₁ := ⟨by simp [hμ, hε'0], by show J ϑ₀ ∈ U; rw [hJ₀]; exact hθ₀U⟩
  have hKC : ContDiffOn ℝ 1 K O₁ :=
    hH.comp (hJC.mono inter_subset_left) fun ϑ hϑ => hϑ.2
  -- the gradient of `K` pairs to the constant `-β z₀` with the fields of the head
  have hconst : ∀ ϑ ∈ O₁, ∀ x : ℝ,
      ⟪∇ K ϑ, ((layered e False).family (fun z => s.eval z) ∅).field ϑ (inp x) ⟨oH, hoH⟩⟫
        = -(βθ (J ϑ) * z₀) := by
    intro ϑ hϑ x
    have hJU : J ϑ ∈ U := hϑ.2
    have hHd : DifferentiableAt ℝ H (J ϑ) :=
      (hH.differentiableOn one_ne_zero _ hJU).differentiableAt (hU.mem_nhds hJU)
    have hgrad : ∇ K ϑ = headPar hq (∇ H (J ϑ))
        + ⟪tailPar hqm (∇ H (J ϑ)), wv (α (μ ϑ))⟫ • Graph.zeta 1 0 (r : ℝ) oH ϑ :=
      (hasGradientAt_comp_split hqm hq (hμg ϑ) (hα' (μ ϑ) hϑ.1) hHd).gradient
    have hhead : headPar hq (J ϑ) = ϑ := headPar_split hqm hq _ _
    have htail : tailPar hqm (J ϑ) = α (μ ϑ) := tailPar_split hqm hq _ _
    obtain ⟨hβ0, hP, hQ⟩ := hβ (J ϑ) hJU
    -- the tail: `⟨ν, w⟩ = -β`
    have hQ1 := congrArg (fun P => P.eval ξ₁) hQ
    simp only [splitPolys] at hQ1
    rw [eval_fieldPoly _ _ _ hoT, eval_neg, eval_mul, eval_mul, eval_C, eval_sub, eval_X, eval_C,
      eval_backSumPoly, htail] at hQ1
    have hνw : ⟪tailPar hqm (∇ H (J ϑ)), wv (α (μ ϑ))⟫ = -βθ (J ϑ) := by
      have hb := hαbs _ hϑ.1
      simp only [hwv, real_inner_smul_right]
      rw [show ⟪tailPar hqm (∇ H (J ϑ)), fT (α (μ ϑ))⟫ = _ from hQ1]
      field_simp
      simp only [hbs]
      ring
    -- the head: `P = β (Z - z₀)` and Euler's identity
    have hP1 := congrArg (fun P => P.eval x) hP
    simp only [splitPolys] at hP1
    rw [eval_fieldPoly _ _ _ hoH, eval_mul, eval_C, eval_sub, eval_C, eval_prePoly, hhead] at hP1
    have heul := Graph.inner_zeta_field_of_out hσd (r : ℝ) ϑ (inp x) ⟨oH, hoH⟩
      (fun t ht => by
        have h1 : oH.1.val + 1 = t.1.val := ht
        have h2 := t.1.isLt
        simp [hoHdef, headOut] at h1; omega)
      (hnbH _)
    rw [hgrad, inner_add_left, real_inner_smul_left, hνw, hP1]
    rw [show ⟪Graph.zeta 1 0 (r : ℝ) oH ϑ, _⟫ = _ from heul]
    ring
  have hlaw : ∀ ϑ ∈ O₁, ∃ κ : ℝ, ∀ x o,
      ⟪∇ K ϑ, ((layered e False).family (fun z => s.eval z) ∅).field ϑ x o⟫ = κ := by
    intro ϑ hϑ
    refine ⟨-(βθ (J ϑ) * z₀), fun x o => ?_⟩
    obtain ⟨x', rfl⟩ := exists_eq_inp hposH hfirstH x
    obtain ⟨o, ho⟩ := o
    obtain rfl := eq_headOut_of_isOutput hpos hq1 hq hdq o ho
    exact hconst ϑ hϑ x'
  -- near `ϑ₀` the gradient of `K` is a combination of the `ζ_{ℓ,k}`
  obtain ⟨V, hVo, hϑ₀V, hVO, W, -, T, hT, hVW⟩ := hgen' ϑ₀ hθ₀g O₁ hO₁ hϑ₀O K hKC hlaw
  set Λ : (layered e False).Param → UpperHidden e → ℝ :=
    fun ϑ u => Graph.Lambda 1 0 (r : ℝ) u.1 ϑ with hΛ
  set Pv : LayeredVertex e → Prop := fun v => 2 ≤ v.1.val ∧ v.1.val < q with hPv
  set t : LayeredVertex e → (layered e False).Param → ℝ :=
    fun v ϑ => if hv : Pv v then T ⟨v, hv⟩ (Λ ϑ) else 0 with ht
  have hsupp : ∀ v ϑ, t v ϑ ≠ 0 → 2 ≤ v.1.val ∧ v.1.val < q := by
    intro v ϑ hv
    by_contra hnot
    exact hv (by simp only [ht]; exact dite_eq_right (show ¬ Pv v from hnot))
  have hgrad : ∀ ϑ ∈ V, ∇ K ϑ = ∑ v, t v ϑ • Graph.zeta 1 0 (r : ℝ) v ϑ := by
    intro ϑ hϑ
    rw [(hVW ϑ hϑ).2]
    symm
    rw [← Finset.sum_filter_of_ne (p := Pv) fun v _ hv => by
      by_contra hnot
      exact hv (by simp only [ht, dite_eq_right hnot, zero_smul])]
    rw [Finset.sum_subtype (p := Pv) (Finset.univ.filter Pv) (fun v => by simp)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [ht]
    rw [dite_eq_left u.2]
  have hΛc : Continuous Λ :=
    continuous_pi fun u => (Graph.contDiff_Lambda (n := 0) 1 0 (r : ℝ) u.1).continuous
  have hcont : ∀ v, ContinuousOn (t v) V := by
    intro v
    by_cases hv : Pv v
    · have e1 : t v = fun ϑ => T ⟨v, hv⟩ (Λ ϑ) :=
        funext fun ϑ => by simp only [ht, dite_eq_left hv]
      rw [e1]
      exact (hT ⟨v, hv⟩).comp hΛc.continuousOn fun ϑ hϑ => (hVW ϑ hϑ).1
    · have e1 : t v = fun _ => 0 := funext fun ϑ => by simp only [ht, dite_eq_right hv]
      rw [e1]
      exact continuousOn_const
  have hdep : ∀ v, ∀ ϑ ∈ V, ∀ ϑ' ∈ V,
      (∀ u : UpperHidden e, Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 ϑ
        = Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 ϑ') → outSq ϑ oH = outSq ϑ' oH →
      t v ϑ = t v ϑ' := by
    intro v ϑ _ ϑ' _ hΛeq _
    have e1 : Λ ϑ = Λ ϑ' := funext fun u => hΛeq u
    show (if hv : Pv v then T ⟨v, hv⟩ (Λ ϑ) else 0) = (if hv : Pv v then T ⟨v, hv⟩ (Λ ϑ') else 0)
    rw [e1]
  have hsum : ∀ ϑ ∈ V, ∀ x, ∑ v, t v ϑ * (backSum (fun z => s.eval z) ϑ x oH v
      * (defectPoly s).eval ((layered e False).pre (fun z => s.eval z) ϑ (inp x) v))
        = -(βθ (J ϑ) * z₀) := by
    intro ϑ hϑ x
    have h0 := hconst ϑ (hVO hϑ) x
    rw [hgrad ϑ hϑ, sum_inner] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [real_inner_smul_left]
    by_cases hv : Pv v
    · have hv1 : 2 ≤ v.1.val := hv.1
      rw [Graph.inner_zeta_field_poly s (r : ℝ) ((isHidden_iff hposH v).2 ⟨by omega, hv.2⟩)]
      rfl
    · simp only [ht, dite_eq_right hv, zero_mul]
  have ht0 := ptInsert_main hposH hlastH hdH hr hp hsp hgap oH rfl hVo t
    (fun ϑ => -(βθ (J ϑ) * z₀)) hsupp hcont hdep hsum (Or.inr (by omega))
  have h0 := hsum ϑ₀ hϑ₀V 0
  simp only [ht0 _ ϑ₀ hϑ₀V, zero_mul, Finset.sum_const_zero, hJ₀] at h0
  exact (hβ θ₀ hθ₀U).1 (by
    have := mul_eq_zero.1 (neg_eq_zero.1 h0.symm)
    exact this.resolve_right hz₀)

end layered

end ConservationLaws
