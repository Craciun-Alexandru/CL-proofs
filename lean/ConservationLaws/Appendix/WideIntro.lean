/-
The wide quadratic example of the introduction.
Paper: sections/introduction.tex, "A network with `σ(z) = z² + z`, one hidden layer of width
`100`, scalar input and output, and no biases has `200` weights and computes a polynomial
`A x² + B x`. At any parameter, at least `198` independent directions preserve the output to
first order. Yet every conservation law on a connected open set is constant."

For the network `(1, m, 1)` without biases, with the input weights `w_k` and the output weights
`a_k`, the output is `f_θ(x) = A x² + B x` with `A = ∑ a_k w_k²` and `B = ∑ a_k w_k`
(`output_eq_quadratic`). Hence `∇_θ f_θ(x) = x² ∇A + x ∇B`, and `N(θ)` is the orthogonal
complement of the span of `∇A(θ), ∇B(θ)` (`kernel_eq`); its dimension is at least `2m - 2`, with
equality exactly where `∇A(θ), ∇B(θ)` are linearly independent. Full Lie rank at one parameter
(Proposition `prop:wide`) makes every law on a connected open set constant.
-/
import ConservationLaws.Wide.Network
import ConservationLaws.NoLawC1

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace WideIntro

open scoped RealInnerProductSpace Gradient Classical
open Module Graph ConservationLaws.Wide

variable {m : ℕ}

/-- The coefficient `A = ∑_k a_k w_k²` of `x²`. -/
noncomputable def coefA (θ : (layered ![1, m, 1] False).Param) : ℝ :=
  ∑ k : Fin m, weight θ (vHid k) vOut * weight θ vIn (vHid k) ^ 2

/-- The coefficient `B = ∑_k a_k w_k` of `x`. -/
noncomputable def coefB (θ : (layered ![1, m, 1] False).Param) : ℝ :=
  ∑ k : Fin m, weight θ (vHid k) vOut * weight θ vIn (vHid k)

/-- **The output is `A x² + B x`.** -/
theorem output_eq_quadratic (hm : 0 < m) (θ : (layered ![1, m, 1] False).Param)
    (x : (layered ![1, m, 1] False).Input → ℝ) (o : (layered ![1, m, 1] False).Output) :
    ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).f θ x o
      = coefA θ * x xIn ^ 2 + coefB θ * x xIn := by
  show (net m).pre act2 θ x o = _
  rw [output_eq hm o]
  show (layered (dims m) False).pre act2 θ x ⟨2, ⟨0, by simp⟩⟩ = _
  rw [layered.pre_eq_layer act2 θ x (ℓ' := 1) (ℓ := 2) rfl,
    bias_of_not_biased θ (fun h => h.1), add_zero, coefA, coefB, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (layered ![1, m, 1] False).act act2 θ x ⟨1, k⟩
      = act2 (weight θ vIn (vHid k) * x xIn) := act_vHid θ x k
  rw [e, act2]
  show weight θ (vHid k) vOut * _ = _
  ring

theorem differentiableAt_coefA (θ : (layered ![1, m, 1] False).Param) :
    DifferentiableAt ℝ coefA θ := by
  unfold coefA
  exact DifferentiableAt.fun_sum fun k _ =>
    (differentiableAt_weight _ _ θ).mul ((differentiableAt_weight _ _ θ).pow 2)

theorem differentiableAt_coefB (θ : (layered ![1, m, 1] False).Param) :
    DifferentiableAt ℝ coefB θ := by
  unfold coefB
  exact DifferentiableAt.fun_sum fun k _ =>
    (differentiableAt_weight _ _ θ).mul (differentiableAt_weight _ _ θ)

/-- **The training gradients**: `∇_θ f_θ(x) = x² ∇A(θ) + x ∇B(θ)`. -/
theorem field_eq (hm : 0 < m) (θ : (layered ![1, m, 1] False).Param)
    (x : (layered ![1, m, 1] False).Input → ℝ) (o : (layered ![1, m, 1] False).Output) :
    ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).field θ x o
      = x xIn ^ 2 • ∇ coefA θ + x xIn • ∇ coefB θ := by
  unfold Family.field
  have e : (fun θ' => ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).f θ' x o)
      = fun θ' => x xIn ^ 2 * coefA θ' + x xIn * coefB θ' :=
    funext fun θ' => by rw [output_eq_quadratic hm]; ring
  rw [e, gradient, fderiv_fun_add ((differentiableAt_coefA θ).const_mul _)
    ((differentiableAt_coefB θ).const_mul _), fderiv_const_mul (differentiableAt_coefA θ),
    fderiv_const_mul (differentiableAt_coefB θ), map_add, map_smul, map_smul]
  rfl

/-- The gradients `∇A(θ)`, `∇B(θ)`. -/
noncomputable def gradAB (θ : (layered ![1, m, 1] False).Param) :
    Fin 2 → (layered ![1, m, 1] False).Param :=
  ![∇ coefA θ, ∇ coefB θ]

/-- **`N(θ)` is the orthogonal complement of `span {∇A(θ), ∇B(θ)}`**, at every parameter. -/
theorem kernel_eq (hm : 0 < m) (θ : (layered ![1, m, 1] False).Param) :
    ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).kernel θ
      = (Submodule.span ℝ (Set.range (gradAB θ)))ᗮ := by
  rw [Family.kernel_eq_orthogonal]
  have o : (layered ![1, m, 1] False).Output :=
    ⟨vOut, (layered.isOutput_iff (dims_pos hm) (by norm_num) _).mpr rfl⟩
  have hx : ∀ c : ℝ, c ^ 2 • ∇ coefA θ + c • ∇ coefB θ ∈
      ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).fields θ := by
    intro c
    refine ⟨fun _ => c, fun _ _ => Set.notMem_empty _, o, ?_⟩
    rw [field_eq hm θ _ o]
  have hspan : Submodule.span ℝ (((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).fields θ)
      = Submodule.span ℝ (Set.range (gradAB θ)) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, -, i, rfl⟩
      rw [field_eq hm]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · refine Submodule.span_le.mpr ?_
      have h1 := Submodule.subset_span (R := ℝ) (hx 1)
      have h2 := Submodule.subset_span (R := ℝ) (hx (-1))
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h3 := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ h1 h2)
        have e : (1 / 2 : ℝ) • ((1 : ℝ) ^ 2 • ∇ coefA θ + (1 : ℝ) • ∇ coefB θ
            + ((-1 : ℝ) ^ 2 • ∇ coefA θ + (-1 : ℝ) • ∇ coefB θ)) = ∇ coefA θ := by module
        rw [e] at h3
        exact h3
      · have h3 := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.sub_mem _ h1 h2)
        have e : (1 / 2 : ℝ) • ((1 : ℝ) ^ 2 • ∇ coefA θ + (1 : ℝ) • ∇ coefB θ
            - ((-1 : ℝ) ^ 2 • ∇ coefA θ + (-1 : ℝ) • ∇ coefB θ)) = ∇ coefB θ := by module
        rw [e] at h3
        exact h3
  rw [hspan]

/-- The network `(1, m, 1)` without biases has `2m` weights. -/
theorem finrank_param : finrank ℝ (layered ![1, m, 1] False).Param = 2 * m :=
  finrank_param_net

/-- `dim N(θ) = 2m - dim span {∇A(θ), ∇B(θ)}`. -/
theorem finrank_kernel_add (hm : 0 < m) (θ : (layered ![1, m, 1] False).Param) :
    finrank ℝ (Submodule.span ℝ (Set.range (gradAB θ)))
      + finrank ℝ (((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).kernel θ)
      = 2 * m := by
  rw [kernel_eq hm, Submodule.finrank_add_finrank_orthogonal, finrank_param]

/-- **At every parameter, at least `2m - 2` independent directions preserve the output to first
order**: `dim N(θ) ≥ 2m - 2`. -/
theorem finrank_kernel_ge (hm : 0 < m) (θ : (layered ![1, m, 1] False).Param) :
    2 * m - 2 ≤ finrank ℝ (((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).kernel θ) := by
  have h := finrank_kernel_add hm θ
  have h2 : finrank ℝ (Submodule.span ℝ (Set.range (gradAB θ))) ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) (gradAB θ)
    rw [Fintype.card_fin] at this
    exact this
  omega

/-- **`dim N(θ) = 2m - 2` exactly where `∇A(θ)`, `∇B(θ)` are linearly independent.** -/
theorem finrank_kernel_eq_iff (hm : 0 < m) (θ : (layered ![1, m, 1] False).Param) :
    finrank ℝ (((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).kernel θ) = 2 * m - 2
      ↔ LinearIndependent ℝ (gradAB θ) := by
  have h := finrank_kernel_add hm θ
  have h2 : finrank ℝ (Submodule.span ℝ (Set.range (gradAB θ))) ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) (gradAB θ)
    rw [Fintype.card_fin] at this
    exact this
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  constructor
  · intro h'
    have : 2 ≤ 2 * m := by omega
    unfold Set.finrank
    omega
  · intro h'
    unfold Set.finrank at h'
    omega

/-- **Every conservation law on a connected open set is constant.** -/
theorem isLaw_eq {U : Set (layered ![1, m, 1] False).Param} {H : (layered ![1, m, 1] False).Param → ℝ}
    (hH : ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).IsLaw U H)
    (hU : IsPreconnected U) {θ θ' : (layered ![1, m, 1] False).Param} (hθ : θ ∈ U)
    (hθ' : θ' ∈ U) : H θ = H θ' := by
  obtain ⟨θ₀, h0⟩ := exists_lieRank_eq_finrank m
  exact (layered ![1, m, 1] False).eq_of_lieRank_eq_finrank_one
    analytic_act2 h0 hH.isOpen hU hH.contDiffOn
    (fun θ hθ x o => hH.orth θ hθ x (fun _ _ => Set.notMem_empty _) o) hθ hθ'

/-- **The example of the introduction**, `m = 100`: the network `(1, 100, 1)` without biases and
with `σ(z) = z² + z` has `200` weights and computes `A x² + B x`; at every parameter
`dim N(θ) ≥ 198`; and every conservation law on a connected open set is constant. -/
theorem intro_example :
    finrank ℝ (layered ![1, 100, 1] False).Param = 200 ∧
    (∀ θ x o, ((layered ![1, 100, 1] False).family (fun z => z ^ 2 + z) ∅).f θ x o
      = coefA θ * x xIn ^ 2 + coefB θ * x xIn) ∧
    (∀ θ, 198 ≤
      finrank ℝ (((layered ![1, 100, 1] False).family (fun z => z ^ 2 + z) ∅).kernel θ)) ∧
    ∀ (U : Set (layered ![1, 100, 1] False).Param) (H : (layered ![1, 100, 1] False).Param → ℝ),
      ((layered ![1, 100, 1] False).family (fun z => z ^ 2 + z) ∅).IsLaw U H →
      IsPreconnected U → ∀ θ ∈ U, ∀ θ' ∈ U, H θ = H θ' :=
  ⟨finrank_param, output_eq_quadratic (by norm_num), fun θ => finrank_kernel_ge (by norm_num) θ,
    fun _ _ hH hU _ hθ _ hθ' => isLaw_eq hH hU hθ hθ'⟩

end WideIntro

end Appendix

end ConservationLaws
