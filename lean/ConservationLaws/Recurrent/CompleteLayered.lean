/-
**Theorem `thm:recurrent`, the direction "complete"**, for the architecture `(d, m, n)` of the
feedforward part.

* With biases: if `σ` is analytic, not affine, and has property (H) for `(p, q, r)`, there is
  an analytic function `g` of the feedforward parameter, not identically zero, such that at
  every `θ₀ = (η₀, W₀)` with `g(η₀) ≠ 0` the gradient of every `C¹` function on a neighbourhood
  of `θ₀` which satisfies the law equations for `t = 1, 2` lies in the span of the `∇Λ_k(θ₀)`
  (`complete_withBiases`). The direction of step (iv) is `w_k = e_{U[k, j₀]} - e_{b_k}`.
* Without biases, for `σ(z) = z^r` with `r ≥ 2` and `d_0 ≥ 2` (`complete_withoutBiases_pow`).
  The direction of step (iv) is `w_k = e_{U[k, j₁]}` for a second input `j₁ ≠ j₀`.

The function `g` is the product of the function of Theorem `thm:complete` for the feedforward
network (full Lie rank) and of the squared norms `‖V[:, k]‖²`; `W₀` is arbitrary.
-/
import ConservationLaws.Recurrent.Complete
import ConservationLaws.Recurrent.NoLawLayered
import ConservationLaws.CompleteMain
import ConservationLaws.Unified.MainM

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Module

section directions

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The unit vector of the bias of a biased vertex. -/
noncomputable def biasVec {v : V} (h : G.biased v) : G.Param :=
  EuclideanSpace.single (Sum.inr ⟨v, h⟩ : G.Index) 1

theorem weight_biasVec {v : V} (h : G.biased v) (a t : V) : Graph.weight (biasVec h) a t = 0 := by
  unfold Graph.weight biasVec
  split_ifs <;> simp

theorem bias_biasVec {v : V} (h : G.biased v) (u : V) :
    Graph.bias (biasVec h) u = if u = v then 1 else 0 := by
  unfold Graph.bias biasVec
  split_ifs with h1 h2 h2
  · subst h2; simp
  · simp only [PiLp.single_apply]
    rw [ite_eq_right_iff]
    intro he
    simp only [Sum.inr.injEq, Subtype.ext_iff] at he
    exact absurd he h2
  · exact absurd (h2 ▸ h) h1
  · rfl

theorem weight_edgeVec_into {a : V} {k : G.Hidden} (hj : G.adj a k) (x : V) :
    Graph.weight (edgeVec hj) x k = if x = a then 1 else 0 := by
  rw [weight_edgeVec]; simp

theorem weight_edgeVec_out {a : V} (ha : ¬ G.IsHidden a) {k : G.Hidden} (hj : G.adj a k)
    (t : V) : Graph.weight (edgeVec hj) k t = 0 := by
  rw [weight_edgeVec, ite_eq_right_iff]
  rintro ⟨h, -⟩
  exact absurd (h ▸ k.2) ha

/-- The direction `e_{U[k, j]} - e_{b_k}` changes `L_k` by `p a² + (p (U[k, j] - b_k) - q) a`. -/
theorem Lambda_add_smul_biasDir (p q r : ℝ) (η : G.Param) {j : V} (hjh : ¬ G.IsHidden j)
    {k : G.Hidden} (hj : G.adj j k) (hb : G.biased k) (a : ℝ) :
    G.Lambda p q r k (η + a • (edgeVec hj + (-1 : ℝ) • biasVec hb))
      = G.Lambda p q r k η + p * a ^ 2 + (p * (Graph.weight η j k - Graph.bias η k) - q) * a := by
  simp only [Graph.Lambda, Graph.weight_add, Graph.weight_smul, Graph.bias_add, Graph.bias_smul,
    weight_biasVec, bias_biasVec, bias_edgeVec, weight_edgeVec_out hjh, weight_edgeVec_into,
    ↓reduceIte, mul_zero, add_zero, zero_add]
  have h := SmallQuadratic.sum_sq_add_single (fun x => Graph.weight η x k) 1 a j
  simp only [mul_ite, mul_one, mul_zero] at h ⊢
  rw [h]
  ring

/-- The direction `e_{U[k, j]}` changes `L_k` by `p/2 a² + p U[k, j] a`. -/
theorem Lambda_add_smul_edgeDir (p q r : ℝ) (η : G.Param) {j : V} (hjh : ¬ G.IsHidden j)
    {k : G.Hidden} (hj : G.adj j k) (a : ℝ) :
    G.Lambda p q r k (η + a • edgeVec hj)
      = G.Lambda p q r k η + p / 2 * a ^ 2 + p * Graph.weight η j k * a := by
  simp only [Graph.Lambda, Graph.weight_add, Graph.weight_smul, Graph.bias_add, Graph.bias_smul,
    bias_edgeVec, weight_edgeVec_out hjh, weight_edgeVec_into, mul_zero, add_zero]
  have h := SmallQuadratic.sum_sq_add_single (fun x => Graph.weight η x k) 1 a j
  simp only [mul_ite, mul_one, mul_zero] at h ⊢
  rw [h]
  ring

end directions

variable {d : Fin 3 → ℕ}

theorem input_not_hidden {wb : Prop} (j : (layered d wb).Input) :
    ¬ (layered d wb).IsHidden j := fun h => not_isInput_of_isHidden h j.2

/-- Every hidden neuron has a nonzero outgoing weight at the parameter with all entries `1`. -/
theorem outSq_one_ne {V : Type*} [Fintype V] {G : Graph V} (k : G.Hidden) :
    outSq k (WithLp.toLp 2 fun _ => (1 : ℝ) : G.Param) ≠ 0 := by
  obtain ⟨t, ht⟩ := k.2.2
  have hle : Graph.weight (WithLp.toLp 2 fun _ => (1 : ℝ) : G.Param) k t ^ 2
      ≤ outSq k (WithLp.toLp 2 fun _ => (1 : ℝ) : G.Param) :=
    Finset.single_le_sum (f := fun t => Graph.weight (WithLp.toLp 2 fun _ => (1 : ℝ) : G.Param)
      k t ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
  have h1 : Graph.weight (WithLp.toLp 2 fun _ => (1 : ℝ) : G.Param) k t = 1 := by
    simp [Graph.weight, ht]
  rw [h1] at hle
  linarith

/-- The generic set: a nonzero analytic function times `∏_k ‖V[:, k]‖²` is analytic and does
not vanish identically. -/
theorem exists_generic {V : Type*} [Fintype V] {G : Graph V} {g₀ : G.Param → ℝ}
    (hg : AnalyticOnNhd ℝ g₀ univ) (hg0 : ∃ η, g₀ η ≠ 0) :
    AnalyticOnNhd ℝ (fun η => g₀ η * ∏ k : G.Hidden, outSq k η) univ ∧
      ∃ η, g₀ η * ∏ k : G.Hidden, outSq k η ≠ 0 := by
  have hP : AnalyticOnNhd ℝ (fun η : G.Param => ∏ k : G.Hidden, outSq k η) univ := by
    refine Finset.analyticOnNhd_fun_prod _ fun k _ => ?_
    refine Finset.analyticOnNhd_fun_sum _ fun t _ => ?_
    intro η _
    have h : (fun η : G.Param => Graph.weight η k t) = fun η => Graph.weightL (k : V) t η :=
      funext fun η => (Graph.weightL_apply (k : V) t η).symm
    exact (show AnalyticAt ℝ (fun η : G.Param => Graph.weight η k t) η by
      rw [h]; exact (Graph.weightL (G := G) (k : V) t).analyticAt η).pow 2
  refine ⟨hg.mul hP, ?_⟩
  obtain ⟨η₁, h₁⟩ := hg0
  have hP1 : (fun η : G.Param => ∏ k : G.Hidden, outSq k η) (WithLp.toLp 2 fun _ => 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => outSq_one_ne k
  have hD := (Family.dense_ne_zero_of_analytic hg h₁).inter_of_isOpen_left
    (Family.dense_ne_zero_of_analytic hP hP1)
    (isOpen_ne_fun (continuousOn_univ.mp hg.continuousOn) continuous_const)
  obtain ⟨η, hη1, hη2⟩ := hD.nonempty
  exact ⟨η, mul_ne_zero hη1 hη2⟩

theorem gradient_mem_span_of_generic {V : Type*} [Fintype V] {G : Graph V}
    {g₀ : G.Param → ℝ} (hg : AnalyticOnNhd ℝ g₀ univ) {σ : ℝ → ℝ} {p q r : ℝ}
    {H : RParam G → ℝ} (hrank : ∀ η, g₀ η ≠ 0 →
      (G.family σ ∅).lieRank η + Fintype.card G.Hidden = finrank ℝ G.Param)
    {θ₀ : RParam G} (hθ₀ : g₀ (eta θ₀) * ∏ k : G.Hidden, outSq k (eta θ₀) ≠ 0)
    (hcore : ∀ (B : Set G.Param), IsOpen B →
      (∀ η ∈ B, (G.family σ ∅).lieRank η + Fintype.card G.Hidden = finrank ℝ G.Param) →
      eta θ₀ ∈ B → (∀ k : G.Hidden, outSq k (eta θ₀) ≠ 0) →
      ∇ H (embEta (eta θ₀) + embW (wpart θ₀)) ∈ Submodule.span ℝ (Set.range fun k : G.Hidden =>
        ∇ (Lambda p q r k) (embEta (eta θ₀) + embW (wpart θ₀)))) :
    ∇ H θ₀ ∈ Submodule.span ℝ (Set.range fun k : G.Hidden => ∇ (Lambda p q r k) θ₀) := by
  have h := hcore {η | g₀ η ≠ 0} (isOpen_ne_fun (continuousOn_univ.mp hg.continuousOn) continuous_const)
    (fun η hη => hrank η hη) (left_ne_zero_of_mul hθ₀)
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hθ₀) |> fun h k => h k (Finset.mem_univ k))
  rwa [embEta_add_embW] at h

/-- **Theorem `thm:recurrent`, completeness, with biases.** Let `σ` be real-analytic, not
affine, with property (H) for `(p, q, r)`, and let the feedforward part `(d_0, d_1, d_2)` have
biases. There is an analytic function `g` of the feedforward parameter, not identically zero,
such that for every `θ₀ = (η₀, W₀)` with `g(η₀) ≠ 0` and every `C¹` function `H` on an open
neighbourhood `Ω` of `θ₀` with `⟨∇H(θ), ∇_θ y^o_t⟩ = 0` for `t = 1, 2`, all input sequences and
all outputs, `∇H(θ₀)` lies in the span of the `∇Λ_k(θ₀)`. -/
theorem complete_withBiases {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hna : ¬ ∃ a b : ℝ, σ = fun z => a * z + b) {p q r : ℝ} (hH : PropertyH σ p q r)
    (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ g : (layered d True).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ η, g η ≠ 0) ∧
      ∀ θ₀ : RParam (layered d True), g (eta θ₀) ≠ 0 →
      ∀ {Ω : Set (RParam (layered d True))}, IsOpen Ω → θ₀ ∈ Ω →
      ∀ {H : RParam (layered d True) → ℝ}, ContDiffOn ℝ 1 H Ω →
      (∀ θ ∈ Ω, ∀ t < 2, ∀ xs o, ⟪∇ H θ, (family (layered d True) σ).field θ (t, xs) o⟫ = 0) →
      ∇ H θ₀ ∈ Submodule.span ℝ
        (Set.range fun k : (layered d True).Hidden => ∇ (Lambda p q r k) θ₀) := by
  obtain ⟨g₀, hg, hg0, hrank⟩ := complete_main hσ hna ⟨p, q, r, hH⟩ (h := 2) (by norm_num) d hd
  obtain ⟨hga, hgne⟩ := exists_generic hg hg0
  refine ⟨_, hga, hgne, fun θ₀ hθ₀ Ω hΩ hθΩ H hH1 horth => ?_⟩
  refine gradient_mem_span_of_generic hg hrank hθ₀ fun B hB hrB hηB hV => ?_
  set j₀ := inputVertex hd True
  have hj₀ := adj_inputVertex hd True
  have hb : ∀ k : (layered d True).Hidden, (layered d True).biased k := fun k => ⟨trivial, k.2.1⟩
  have hjh : ¬ (layered d True).IsHidden j₀ := input_not_hidden j₀
  rw [← embEta_add_embW θ₀] at hθΩ
  refine gradient_mem_span (layered_outOfHidden hd True) (layered_hiddenOfInput hd True) hj₀ hσ hna
    hH (fun k => Or.inl (hb k)) (w := fun k => edgeVec (hj₀ k) + (-1 : ℝ) • biasVec (hb k))
    ?_ ?_ ?_ ?_ hB hrB hηB hV hΩ hθΩ hH1 horth
  · intro k a t h
    by_contra ht
    apply h
    rw [Graph.weight_add, Graph.weight_smul, weight_biasVec, weight_edgeVec]
    simp [ht]
  · intro k v h
    by_contra hv
    apply h
    rw [Graph.bias_add, Graph.bias_smul, bias_biasVec, bias_edgeVec]
    simp [hv]
  · intro k v
    rw [Graph.weight_add, Graph.weight_smul, weight_biasVec, Graph.bias_add, Graph.bias_smul,
      bias_biasVec, bias_edgeVec, weight_edgeVec]
    by_cases hvk : (v : LayeredVertex d) = k
    · simp [hvk]
    · simp [hvk]
  · intro k η
    refine ⟨p, p * (Graph.weight η j₀ k - Graph.bias η k) - q, ?_,
      Lambda_add_smul_biasDir p q r η hjh (hj₀ k) (hb k)⟩
    rcases hH.pq_ne with hp | hq
    · exact Or.inl hp
    · by_cases hp : p = 0
      · right; simp [hp, hq]
      · exact Or.inl hp

/-- A second input `⟨0, 1⟩` of the architecture `(d_0, d_1, d_2)` with `d_0 ≥ 2`. -/
def inputVertex' (hd : ∀ ℓ, 0 < d ℓ) (hd0 : 2 ≤ d 0) (wb : Prop) : (layered d wb).Input :=
  ⟨⟨0, ⟨1, by omega⟩⟩, (layered.isInput_iff hd _).mpr rfl⟩

theorem adj_inputVertex' (hd : ∀ ℓ, 0 < d ℓ) (hd0 : 2 ≤ d 0) (wb : Prop)
    (v : (layered d wb).Hidden) :
    (layered d wb).adj (inputVertex' hd hd0 wb : LayeredVertex d) v := by
  show (0 : ℕ) + 1 = v.1.1.val
  rw [layer_hidden hd v]

theorem inputVertex'_ne (hd : ∀ ℓ, 0 < d ℓ) (hd0 : 2 ≤ d 0) (wb : Prop) :
    ((inputVertex hd wb : (layered d wb).Input) : LayeredVertex d)
      ≠ (inputVertex' hd hd0 wb : LayeredVertex d) := by
  intro h
  have := congrArg (fun v : LayeredVertex d => v.2.val) h
  simp [inputVertex, inputVertex'] at this

theorem not_affine_pow {r : ℕ} (hr : 2 ≤ r) : ¬ ∃ a b : ℝ, (fun z : ℝ => z ^ r) = fun z => a * z + b := by
  rintro ⟨a, b, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [zero_pow (by omega : r ≠ 0), mul_zero, zero_add, one_pow, mul_one] at h0 h1 h2
  have h4 : (2 : ℝ) ^ r ≥ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hr
  linarith

/-- **Theorem `thm:recurrent`, completeness, without biases, for `σ(z) = z^r`.** Let `r ≥ 2`
and let the feedforward part `(d_0, d_1, d_2)` have no biases, with `d_0 ≥ 2`. There is an
analytic function `g` of the feedforward parameter, not identically zero, such that for every
`θ₀ = (η₀, W₀)` with `g(η₀) ≠ 0` and every `C¹` function `H` on an open neighbourhood of `θ₀`
which satisfies the law equations for `t = 1, 2`, `∇H(θ₀)` lies in the span of the `∇Λ_k(θ₀)`,
`Λ_k = L_k + 1/2 ‖W[k, :]‖² - r/2 ‖W[:, k]‖²`. -/
theorem complete_withoutBiases_pow {r : ℕ} (hr : 2 ≤ r) (d : Fin 3 → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : 2 ≤ d 0) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ η, g η ≠ 0) ∧
      ∀ θ₀ : RParam (layered d False), g (eta θ₀) ≠ 0 →
      ∀ {Ω : Set (RParam (layered d False))}, IsOpen Ω → θ₀ ∈ Ω →
      ∀ {H : RParam (layered d False) → ℝ}, ContDiffOn ℝ 1 H Ω →
      (∀ θ ∈ Ω, ∀ t < 2, ∀ xs o,
        ⟪∇ H θ, (family (layered d False) (fun z => z ^ r)).field θ (t, xs) o⟫ = 0) →
      ∇ H θ₀ ∈ Submodule.span ℝ
        (Set.range fun k : (layered d False).Hidden => ∇ (Lambda 1 0 r k) θ₀) := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow _
  have hH : PropertyH (fun z : ℝ => z ^ r) 1 0 r := propertyH₀_monomial (by omega)
  obtain ⟨g₀, hg, hg0, hrank⟩ := layered.monomial_several_outputs_unified hr (h := 2)
    (by norm_num) d hd (fun ℓ hℓ => by
      rcases ℓ with ⟨_ | n, hn⟩
      · exact hd0
      · exact absurd hℓ (by simp))
  obtain ⟨hga, hgne⟩ := exists_generic hg hg0
  refine ⟨_, hga, hgne, fun θ₀ hθ₀ Ω hΩ hθΩ H hH1 horth => ?_⟩
  refine gradient_mem_span_of_generic hg hrank hθ₀ fun B hB hrB hηB hV => ?_
  set j₀ := inputVertex hd False
  set j₁ := inputVertex' hd hd0 False
  have hj₀ := adj_inputVertex hd False
  have hj₁ := adj_inputVertex' hd hd0 False
  have hne := inputVertex'_ne hd hd0 False
  have hjh : ¬ (layered d False).IsHidden j₁ := input_not_hidden j₁
  rw [← embEta_add_embW θ₀] at hθΩ
  refine gradient_mem_span (layered_outOfHidden hd False) (layered_hiddenOfInput hd False) hj₀ hσ
    (not_affine_pow hr) hH (fun k => Or.inr rfl) (w := fun k => edgeVec (hj₁ k))
    ?_ ?_ ?_ ?_ hB hrB hηB hV hΩ hθΩ hH1 horth
  · intro k a t h
    by_contra ht
    apply h
    simp [weight_edgeVec, ht]
  · intro k v h
    exact absurd (bias_edgeVec _ v) h
  · intro k v
    simp [weight_edgeVec, bias_edgeVec, hne]
  · intro k η
    refine ⟨1 / 2, Graph.weight η j₁ k, Or.inl (by norm_num), fun a => ?_⟩
    rw [Lambda_add_smul_edgeDir 1 0 r η hjh (hj₁ k)]
    ring

end Recurrent

end ConservationLaws
