/-
The case "`R ∉ 𝒯` with biases" of the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, proof of the theorem), and the theorem with biases.

"Suppose that `R` is exact at depth `k ≤ h - 1` by means of `φ`. [...] So `R` [...] is a
polynomial, of degree `r ≥ 2`. As `∂_b` commutes with `F^x`, the function `R^{(r-2)}` is exact by
means of `∂_b^{r-2} φ`, and by `(na-eq:trivial)` so is `z²`. If layer `k - 1` has one neuron,
this contradicts Lemma `na-lem:single` (a). Otherwise `u² = (Σ_i ω_i a_i + b)²` lies in `V_k`,
which does not depend on `ω`, and hence `a₁ a₂ ∈ V_k`. By Lemma `na-lem:several` with `Q = z`
the function `σ` is a polynomial, which is excluded."

* `exact_quadratic`: `R` is a polynomial `T` (`exactCl_poly`); if `deg T ≤ 1`, then `R ∈ 𝒯`;
  otherwise `T^{(r-2)} = c₂ z² + c₁ z + c₀` with `c₂ ≠ 0` is exact by means of `∂_b^{r-2} φ`
  (`exact_iterate_deriv_bias`).
* `sq_mem_lowSpace`: then `u² ∈ V_k` on an open set of parameters, with `V_k` taken at any
  parameter which agrees on the layers below.
* `not_quadratic_depth_one`: the case `k = 1`, which the paper excludes by "At depth one every
  exact function lies in `𝒯`": `V_1 = span{1, x}` contains `u` and `u²` only if `u` is constant.
* `prod_mem_lowSpace`: the coefficient of `ω₁ ω₂` in `u²`: `a₁ a₂ ∈ V_k`.
* `notExactBelow_biased`: `R ∉ 𝒯` is not exact below a layer where the induction hypothesis
  holds.
* `noLaw_withBiases_nonPoly_unified`: **Theorem `app-thm:nonpoly` with biases**, in the form about
  `C¹` laws on a connected open set.
-/
import ConservationLaws.NonPoly.BiasedRNet
import ConservationLaws.NonPoly.SingleNet
import ConservationLaws.NonPoly.StepT

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial Metric AnalyticStatement

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### The quadratic -/

/-- **`T^{(r-2)}` is a quadratic with nonzero leading coefficient** if `r = deg T ≥ 2`. -/
theorem iterate_derivative_quadratic {T : ℝ[X]} (hT : 2 ≤ T.natDegree) :
    ∃ c₂ c₁ c₀ : ℝ, c₂ ≠ 0 ∧
      ∀ z, (derivative^[T.natDegree - 2] T).eval z = c₂ * z ^ 2 + c₁ * z + c₀ := by
  set Q := derivative^[T.natDegree - 2] T with hQ
  have hQdeg : Q.natDegree < 3 :=
    lt_of_le_of_lt (natDegree_iterate_derivative T _) (by omega)
  have hT0 : T ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hT; omega
  have h2 : Q.coeff 2 ≠ 0 := by
    rw [hQ, coeff_iterate_derivative, show 2 + (T.natDegree - 2) = T.natDegree by omega,
      nsmul_eq_mul]
    refine mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr hT0)
    exact Nat.cast_ne_zero.mpr fun h0 => by
      rw [Nat.descFactorial_eq_zero_iff_lt] at h0
      omega
  refine ⟨Q.coeff 2, Q.coeff 1, Q.coeff 0, h2, fun z => ?_⟩
  rw [eval_eq_sum_range' hQdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- **`R` is a polynomial, and if `R ∉ 𝒯`, a quadratic is exact.** -/
theorem exact_quadratic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (A : RelData σ) (hT : ¬ RInT True A) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ}
    (hm1 : m + 1 < h + 1) (l : Fin (d ⟨m + 1, hm1⟩))
    (hex : ExactCl True σ ⟨⟨m + 1, hm1⟩, l⟩ A.P1 (-A.P2)) :
    ∃ O : Set (layered d True).Param, IsOpen O ∧ O.Nonempty ∧
      (∀ θ ∈ O, ∃ x x', pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩ ≠ pa σ θ x' ⟨⟨m + 1, hm1⟩, l⟩) ∧
      ∃ ψ : (layered d True).Param → ℝ, ContDiffOn ℝ ∞ ψ O ∧ ∃ c₂ c₁ c₀ : ℝ, c₂ ≠ 0 ∧
        ∀ θ ∈ O, ∀ x, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) θ)
          = c₂ * pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩ ^ 2 + c₁ * pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩ + c₀ := by
  have hb : (layered d True).biased ⟨⟨m + 1, hm1⟩, l⟩ := (biased_iff hd (by simp)).mpr trivial
  obtain ⟨T, hPT, O, hO, hOne, hnc, φ, hφ, hid⟩ := exactCl_poly hσ hc hd hd0 hm1 l hb A.hP1 hex
  by_cases hdeg : T.natDegree ≤ 1
  · exfalso
    apply hT
    refine ⟨-T.coeff 1, -T.coeff 0, fun h0 => absurd trivial h0, ?_⟩
    have e : A.P2 = -(A.P1 * T) := by rw [← hPT, neg_neg]
    set a := T.coeff 1
    set b := T.coeff 0
    have eT : T = C a * X + C b := eq_X_add_C_of_natDegree_le_one hdeg
    rw [e, eT, C_neg, C_neg]
    ring
  push Not at hdeg
  obtain ⟨c₂, c₁, c₀, hc₂, hQ⟩ := iterate_derivative_quadratic (T := T) (by omega)
  obtain ⟨ψ, hψ, hψid⟩ := exact_iterate_deriv_bias hσ hb hO hφ hid (T.natDegree - 2)
  exact ⟨O, hO, hOne, hnc, ψ, hψ, c₂, c₁, c₀, hc₂, fun θ hθ x => by rw [hψid θ hθ x, hQ]⟩

/-- **`u² ∈ V_k`**, with `V_k` at any parameter which agrees on the layers below `v`. -/
theorem sq_mem_lowSpace {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ}
    (hm1 : m + 1 < h + 1) (l : Fin (d ⟨m + 1, hm1⟩)) {ψ : (layered d True).Param → ℝ}
    {c₂ c₁ c₀ : ℝ} (hc₂ : c₂ ≠ 0) {θ θ' : (layered d True).Param}
    (hid : ∀ x, fderiv ℝ ψ θ' (∇ (fun θ'' => pa σ θ'' x ⟨⟨m + 1, hm1⟩, l⟩) θ')
      = c₂ * pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩ ^ 2 + c₁ * pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩ + c₀)
    (hagree : ∀ i, (tgt i).1.val ≤ m → θ' i = θ i) :
    (fun x => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩) ∈ lowSpace σ θ m (by omega) ∧
      (fun x => pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩ ^ 2) ∈ lowSpace σ θ m (by omega) := by
  set v : LayeredVertex d := ⟨⟨m + 1, hm1⟩, l⟩ with hv
  have hb : (layered d True).biased v := (biased_iff hd (by simp [hv])).mpr trivial
  have hw := fderiv_mem_lowSpace hσd hd hm1 l hagree (∇ ψ θ')
  obtain ⟨φ₁, -, hφ₁⟩ := exactAt_trivial_biased (σ := σ) hσd hb 0 1
  have hu := fderiv_mem_lowSpace hσd hd hm1 l hagree (∇ φ₁ θ')
  have eu : (fun x => fderiv ℝ (fun ζ => pa σ ζ x v) θ' (∇ φ₁ θ'))
      = fun x => pa σ θ' x v := by
    funext x
    rw [← fderiv_gradient_comm, hφ₁ θ' x]
    ring
  rw [eu] at hu
  refine ⟨hu, ?_⟩
  have e : (fun x => pa σ θ' x v ^ 2) = c₂⁻¹ • ((fun x => fderiv ℝ (fun ζ => pa σ ζ x v) θ'
      (∇ ψ θ')) - c₁ • (fun x => pa σ θ' x v) - c₀ • (fun _ => (1 : ℝ))) := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
    rw [← fderiv_gradient_comm, hid x]
    field_simp
    ring
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hw
    (Submodule.smul_mem _ _ hu)) (Submodule.smul_mem _ _ (const_mem_lowSpace σ θ m _ 1)))

/-! ### Depth one -/

/-- `V_1 ⊆ span{1, x}`. -/
theorem lowSpace_zero_le (σ : ℝ → ℝ) (θ : (layered d wb).Param) (hm : 0 < h + 1) :
    lowSpace σ θ 0 hm ≤ Submodule.span ℝ {fun _ => (1 : ℝ), fun x => x} := by
  unfold lowSpace
  refine sup_le ?_ (iSup_le fun l => sup_le ?_ ?_)
  · exact Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr ?_)
    simp only [↓reduceIte]
    exact Submodule.subset_span (mem_insert_of_mem _ rfl)
  · rintro _ ⟨y, -, rfl⟩
    have : (LinearMap.mulLeft ℝ fun x => if (0 : ℕ) = 0 then (0 : ℝ)
        else deriv σ (pa σ θ x ⟨⟨0, hm⟩, l⟩)) y = 0 := by
      funext x
      simp
    rw [this]
    exact Submodule.zero_mem _

/-- **At depth one no quadratic is exact**: `u` and `u²` lie in `span{1, x}` only if `u` is
constant. -/
theorem not_sq_mem_span {u : ℝ → ℝ} (hnc : ∃ x x', u x ≠ u x')
    (hu : u ∈ Submodule.span ℝ {fun _ => (1 : ℝ), fun x => x})
    (hu2 : (fun x => u x ^ 2) ∈ Submodule.span ℝ {fun _ => (1 : ℝ), fun x => x}) : False := by
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hu
  obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.mp hu2
  have eu : ∀ x, u x = a + b * x := fun x => by
    rw [← hab]; simp
  have eu2 : ∀ x, u x ^ 2 = a' + b' * x := fun x => by
    rw [← congrFun hab' x]; simp
  have hb : b ≠ 0 := by
    obtain ⟨x, x', hxx⟩ := hnc
    intro h0
    apply hxx
    rw [eu, eu, h0]
    ring
  have h1 := eu2 1
  have h0 := eu2 0
  have hm := eu2 (-1)
  rw [eu] at h1 h0 hm
  have : 2 * b ^ 2 = 0 := by linear_combination h1 + hm - 2 * h0
  exact hb (by nlinarith [sq_nonneg b])

/-! ### Several neurons -/

/-- The activations of the layer below `v` do not change when the row of `v` changes. -/
theorem act_add_of_row (σ : ℝ → ℝ) (θ ξ : (layered d wb).Param) (x : ℝ) {a v : LayeredVertex d}
    (hav : (layered d wb).adj a v) (hξ : ∀ i, tgt i ≠ v → ξ i = 0) :
    (layered d wb).act σ (θ + ξ) (fun _ => x) a = (layered d wb).act σ θ (fun _ => x) a := by
  have hlt : a.1.val < v.1.val := by
    have : a.1.val + 1 = v.1.val := hav
    omega
  unfold Graph.act
  split_ifs with hin
  · rfl
  · refine congrArg σ (pa_congr σ x a fun i hi => ?_)
    have hne := tgt_ne_of_inNet hlt.le (fun e => by rw [e] at hlt; omega) hi
    simp [hξ i hne]

/-- **`a₁ a₂ ∈ V_k`**: the coefficient of `ω₁ ω₂` in `u² ∈ V_k`. -/
theorem prod_mem_lowSpace {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ}
    (hm1 : m + 1 + 1 < h + 1) (l : Fin (d ⟨m + 1 + 1, hm1⟩)) (i₁ i₂ : Fin (d ⟨m + 1, by omega⟩))
    {O : Set (layered d True).Param} (hO : IsOpen O) {ψ : (layered d True).Param → ℝ}
    {c₂ c₁ c₀ : ℝ} (hc₂ : c₂ ≠ 0)
    (hid : ∀ θ ∈ O, ∀ x, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x ⟨⟨m + 1 + 1, hm1⟩, l⟩) θ)
      = c₂ * pa σ θ x ⟨⟨m + 1 + 1, hm1⟩, l⟩ ^ 2 + c₁ * pa σ θ x ⟨⟨m + 1 + 1, hm1⟩, l⟩ + c₀)
    {θ : (layered d True).Param} (hθ : θ ∈ O) :
    (fun x => σ (pa σ θ x ⟨⟨m + 1, by omega⟩, i₁⟩) * σ (pa σ θ x ⟨⟨m + 1, by omega⟩, i₂⟩))
      ∈ lowSpace σ θ (m + 1) (by omega) := by
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm1⟩, l⟩ with hv
  set a₁ : LayeredVertex d := ⟨⟨m + 1, by omega⟩, i₁⟩
  set a₂ : LayeredVertex d := ⟨⟨m + 1, by omega⟩, i₂⟩
  have hadj₁ : (layered d True).adj a₁ v := rfl
  have hadj₂ : (layered d True).adj a₂ v := rfl
  have hin : ∀ a : LayeredVertex d, a.1.val = m + 1 → ¬ (layered d True).IsInput a := by
    intro a ha hI
    have := (layered.isInput_iff hd a).mp hI
    omega
  have hact : ∀ (ζ : (layered d True).Param) (x : ℝ) (a : LayeredVertex d), a.1.val = m + 1 →
      (layered d True).act σ ζ (fun _ => x) a = σ (pa σ ζ x a) := fun ζ x a ha =>
    Graph.act_of_not_isInput _ _ _ (hin a ha)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO θ hθ
  set δ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  set e₁ : (layered d True).Param := EuclideanSpace.single (edgeI hadj₁) δ
  set e₂ : (layered d True).Param := EuclideanSpace.single (edgeI hadj₂) δ
  have hn₁ : ‖e₁‖ = δ := by simp [e₁, PiLp.norm_single, abs_of_pos hδ0]
  have hn₂ : ‖e₂‖ = δ := by simp [e₂, PiLp.norm_single, abs_of_pos hδ0]
  have hmem : ∀ ξ : (layered d True).Param, ‖ξ‖ < ε → θ + ξ ∈ O := fun ξ hξ =>
    hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hξ)
  have hO₁ : θ + e₁ ∈ O := hmem _ (by rw [hn₁]; linarith)
  have hO₂ : θ + e₂ ∈ O := hmem _ (by rw [hn₂]; linarith)
  have hO₁₂ : θ + e₁ + e₂ ∈ O := by
    rw [add_assoc]
    exact hmem _ (lt_of_le_of_lt (norm_add_le _ _) (by rw [hn₁, hn₂]; linarith))
  -- the shifts lie in the row of `v`
  have hrow : ∀ (a : LayeredVertex d) (hav : (layered d True).adj a v) (s : ℝ) (i),
      tgt i ≠ v → (EuclideanSpace.single (edgeI hav) s : (layered d True).Param) i = 0 := by
    intro a hav s i hi
    have : i ≠ edgeI hav := fun e => hi (e ▸ tgt_edgeI hav)
    simp [this]
  have hagree : ∀ ξ : (layered d True).Param, (∀ i, tgt i ≠ v → ξ i = 0) →
      ∀ i, (tgt i).1.val ≤ m + 1 → (θ + ξ) i = θ i := by
    intro ξ hξ i hi
    have : tgt i ≠ v := fun e => by rw [e, hv] at hi; simp at hi
    simp [hξ i this]
  have hagree₁₂ : ∀ i, (tgt i).1.val ≤ m + 1 → (θ + e₁ + e₂) i = θ i := by
    intro i hi
    rw [add_assoc]
    refine hagree _ (fun j hj => ?_) i hi
    simp only [PiLp.add_apply, e₁, e₂, hrow a₁ hadj₁ δ j hj, hrow a₂ hadj₂ δ j hj, add_zero]
  -- the four squares
  have s₀ := (sq_mem_lowSpace hσd hd hm1 l hc₂ (hid θ hθ) (fun _ _ => rfl)).2
  have s₁ := (sq_mem_lowSpace hσd hd hm1 l hc₂ (hid _ hO₁)
    (hagree _ (hrow a₁ hadj₁ δ))).2
  have s₂ := (sq_mem_lowSpace hσd hd hm1 l hc₂ (hid _ hO₂)
    (hagree _ (hrow a₂ hadj₂ δ))).2
  have s₁₂ := (sq_mem_lowSpace hσd hd hm1 l hc₂ (hid _ hO₁₂) hagree₁₂).2
  have p₁ : ∀ x, pa σ (θ + e₁) x v = pa σ θ x v + δ * σ (pa σ θ x a₁) := fun x => by
    rw [pa_add_edge σ θ x hadj₁ δ, hact θ x a₁ rfl]
  have p₂ : ∀ x, pa σ (θ + e₂) x v = pa σ θ x v + δ * σ (pa σ θ x a₂) := fun x => by
    rw [pa_add_edge σ θ x hadj₂ δ, hact θ x a₂ rfl]
  have p₁₂ : ∀ x, pa σ (θ + e₁ + e₂) x v
      = pa σ θ x v + δ * σ (pa σ θ x a₁) + δ * σ (pa σ θ x a₂) := fun x => by
    rw [pa_add_edge σ (θ + e₁) x hadj₂ δ, act_add_of_row σ θ e₁ x hadj₂ (hrow a₁ hadj₁ δ),
      hact θ x a₂ rfl, p₁]
  have e : (fun x => σ (pa σ θ x a₁) * σ (pa σ θ x a₂))
      = (2 * δ ^ 2)⁻¹ • ((fun x => pa σ (θ + e₁ + e₂) x v ^ 2) - (fun x => pa σ (θ + e₁) x v ^ 2)
        - (fun x => pa σ (θ + e₂) x v ^ 2) + (fun x => pa σ θ x v ^ 2)) := by
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, p₁, p₂, p₁₂]
    field_simp
    ring
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ s₁₂ s₁) s₂) s₀)

/-! ### The case `R ∉ 𝒯` with biases -/

/-- **The case "`R ∉ 𝒯` with biases"**: if `R = -P₂/P₁ ∉ 𝒯`, then `R` is not exact at any layer
`m + 1` such that the scalar networks ending at the layers `1, …, m + 1` have only constant
laws. -/
theorem notExactBelow_biased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ IsPoly σ)
    (A : RelData σ) (hT : ¬ RInT True A) : NotExactBelow True A := by
  intro h d hd hd0 m hm1 hlaw l hex
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact hP ⟨C c, funext fun z => by simp [hc z]⟩
  obtain ⟨O, hO, ⟨θ₀, hθ₀⟩, hnc, ψ, hψ, c₂, c₁, c₀, hc₂, hid⟩ :=
    exact_quadratic hσ hc A hT hd hd0 hm1 l hex
  rcases m with _ | m
  · -- depth one
    obtain ⟨hu, hu2⟩ := sq_mem_lowSpace hσd hd hm1 l hc₂ (hid θ₀ hθ₀) (fun _ _ => rfl)
    exact not_sq_mem_span (hnc θ₀ hθ₀) (lowSpace_zero_le σ θ₀ _ hu) (lowSpace_zero_le σ θ₀ _ hu2)
  by_cases hd1 : d ⟨m + 1, by omega⟩ = 1
  · -- one neuron in the layer below: Lemma `na-lem:single` (a)
    refine not_exactAt_quadratic hd hm1 hd1 l hσ hc hd0
      (hlaw _ (by simp [topV]) (by simp [topV])) (c₁ := c₁) (c₀ := c₀) hc₂
      ⟨O, hO, ⟨θ₀, hθ₀⟩, univ, isOpen_univ, univ_nonempty, ψ, hψ, fun θ hθ x _ => ?_⟩
    have := hid θ hθ x
    simp only [topV] at this ⊢
    rw [this]
    ring
  · -- several neurons in the layer below: Lemma `na-lem:several` with `Q = z`
    have h2 : 2 ≤ d ⟨m + 1, by omega⟩ := by
      have := hd ⟨m + 1, by omega⟩
      omega
    obtain ⟨T', hT'⟩ := several_net hσ hc A X hd hd0 (m := m) (by omega)
      (i₁ := ⟨0, by omega⟩) (i₂ := ⟨1, by omega⟩) (by simp) hO ⟨θ₀, hθ₀⟩
      (fun θ hθ => by
        simpa only [eval_X] using prod_mem_lowSpace hσd hd hm1 l _ _ hO hc₂ hid hθ)
    exact hP ⟨T', funext fun z => by simpa using hT' z⟩

/-- **Theorem `app-thm:nonpoly` with biases, in the form about `C¹` laws.** Let `σ` be real
analytic on `ℝ`, not a polynomial and without property (H) (in particular not of the form
`c e^{γ z}`). Then every `C¹` conservation law of a layered network with biases of depth at least
two on a connected open set is constant. -/
theorem noLaw_withBiases_nonPoly_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hH : ¬ ∃ p q r : ℝ, PropertyH σ p q r) (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_withBiases_nonPoly_of_notExact hσ hH hP (fun A hT => notExactBelow_biased hσ hP A hT) d
    hh hd hU hconn hH1 horth hθ hθ'

/-- **Theorem `app-thm:nonpoly` with biases**, with the hypothesis of the paper: `σ` real analytic
on `ℝ`, not a polynomial and not of the form `c e^{γ z}`. -/
theorem noLaw_withBiases_nonPoly_notExp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ) (hE : ¬ ∃ c γ : ℝ, σ = fun z => c * Real.exp (γ * z))
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d True).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d True).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d True).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d True).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' := by
  have h0 : σ ≠ 0 := fun h0 => hP ⟨0, by rw [h0]; funext z; simp⟩
  refine noLaw_withBiases_nonPoly_unified hσ (fun hH => ?_) hP d hh hd hU hconn hH1 horth hθ hθ'
  rcases (analytic_propertyH_iff hσ h0).mp hH with ⟨c, z₀, n, -, -, hσe⟩ | ⟨c, γ, -, -, hσe⟩
  · exact hP ⟨C c * (X - C z₀) ^ n, by rw [hσe]; funext z; simp⟩
  · exact hE ⟨c, γ, hσe⟩

end NonPoly

end ConservationLaws
