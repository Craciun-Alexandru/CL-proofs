/-
Exact functions (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`, paragraph
"Exact functions", equation `na-eq:trivial`).

The scalar networks of the proof are the networks ending at the neurons `v` of an architecture
`d` with one input (`Net.lean`). For such a network `F^x = ∇_θ u_v(x)`, `ω` is the row of
weights of `v` and `t = ½ ‖ω‖²` (`tw`).

* `fderiv_pa_eq_zero_of_notMem`: `u_v` does not move in directions outside its own parameters.
* `fderiv_pa_single_edge`, `fderiv_pa_single_bias`: the entries of `∇_θ u_v(x)` in the row of
  `v` are the activations `a_a(x)` of the layer below and `1`.
* `fderiv_tw_gradient`, `fderiv_bias_gradient`: `F^x t = u(x) - b` and `F^x b = 1`, hence
  equation `na-eq:trivial`.
* `ExactAt wb σ v A B`: the pair `(A, B)` is exact for the network ending at `v`: there are a
  nonempty open set `O` of parameters, a nonempty open set `J` of inputs and a smooth `φ` on `O`
  with `F^x φ = A(u(x)) + t B(u(x))` for `θ ∈ O`, `x ∈ J`. `ExactDepth wb σ k A B`: exact for the
  network ending at some neuron of the layer `k`.
* `exactAt_id_of_biased`, `exactAt_const_of_biased`, `exactAt_id_of_not_biased`,
  `exactAt_t_of_not_biased`: equation `na-eq:trivial`; `exactAt_trivial_biased`,
  `exactAt_trivial_unbiased`: the functions of `𝒯`, and the trivial pairs without biases, are
  exact. `ExactAt.sub_trivial`: subtracting a trivial pair keeps a pair exact.
* `varSp θ v`: the space of the variations of `u_v` at `θ`, a finite-dimensional space of
  functions of `x`; `ExactAt.mem_varSp`: `A(u) + t B(u) ∈ V_k` on an open set of parameters.

Exactness is defined with a smooth (`C^∞`) function `φ`, not an analytic one: the first case of
Lemma `na-lem:lift` provides a smooth function (the theorem of Frobenius in the smooth
category), and only smoothness is used.
-/
import ConservationLaws.NonPoly.Net

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Locality and the entries of `∇_θ u_v(x)` in the row of `v` -/

/-- The parameters of the network ending at an antecedent of `v` are parameters of the network
ending at `v`. -/
theorem inNet_of_adj {a v : LayeredVertex d} (hav : (layered d wb).adj a v)
    {i : (layered d wb).Index} (hi : InNet a i) : InNet v i := by
  have h1 : a.1.val + 1 = v.1.val := hav
  left
  rcases hi with hi | hi
  · omega
  · rw [hi]; omega

/-- **`u_v` depends only on the parameters of the network ending at `v`**: its derivative in a
direction which vanishes on these parameters is zero. -/
theorem fderiv_pa_eq_zero_of_notMem {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ ξ : (layered d wb).Param) (x : ℝ) (v : LayeredVertex d)
    (hξ : ∀ i, InNet v i → ξ i = 0) :
    fderiv ℝ (fun θ' => pa σ θ' x v) θ ξ = 0 := by
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    unfold pa
    rw [Graph.fderiv_pre_eq hσ]
    have hb : Graph.bias ξ v = 0 := by
      unfold Graph.bias
      split_ifs with hbv
      · exact hξ _ (Or.inr rfl)
      · rfl
    rw [hb, add_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hav : (layered d wb).adj a v
    · have hw : Graph.weight ξ a v = 0 := by
        rw [show Graph.weight ξ a v = ξ (Sum.inl ⟨(a, v), hav⟩) from by
          simp [Graph.weight, hav]]
        exact hξ _ (Or.inr rfl)
      have hrec := ih a hav (fun i hi => hξ i (inNet_of_adj hav hi))
      unfold pa at hrec
      rw [hw, hrec]
      simp
    · rw [Graph.weight_of_not_adj ξ hav, Graph.weight_of_not_adj θ hav]
      simp

/-- A basis vector at a coordinate of the row of `v` vanishes on the parameters of the networks
ending at the antecedents of `v`. -/
theorem single_eq_zero_of_adj {a v : LayeredVertex d} (hav : (layered d wb).adj a v)
    {k : (layered d wb).Index} (hk : tgt k = v) (i : (layered d wb).Index) (hi : InNet a i) :
    (EuclideanSpace.single k (1 : ℝ) : (layered d wb).Param) i = 0 := by
  have h1 : a.1.val + 1 = v.1.val := hav
  by_cases hik : i = k
  · subst hik
    rcases hi with hi | hi
    · rw [hk] at hi; omega
    · rw [hk] at hi; rw [hi] at h1; omega
  · simp [hik]

/-- The bias of a basis vector at an edge. -/
theorem bias_single_inl (e : (layered d wb).Edge) (v : LayeredVertex d) :
    Graph.bias (EuclideanSpace.single (Sum.inl e : (layered d wb).Index) (1 : ℝ)) v = 0 := by
  unfold Graph.bias
  split_ifs <;> simp

/-- The bias of a basis vector at a bias. -/
theorem bias_single_inr (b : (layered d wb).Bias) (v : LayeredVertex d) :
    Graph.bias (EuclideanSpace.single (Sum.inr b : (layered d wb).Index) (1 : ℝ)) v
      = if v = b.1 then 1 else 0 := by
  unfold Graph.bias
  split_ifs with h h'
  · have : (⟨v, h⟩ : (layered d wb).Bias) = b := Subtype.ext h'
    simp [this]
  · have : (⟨v, h⟩ : (layered d wb).Bias) ≠ b := fun he => h' (congrArg Subtype.val he)
    simp [this]
  · rename_i h''
    exact absurd (by rw [h'']; exact b.2) h
  · rfl

/-- The weight of a basis vector at a bias. -/
theorem weight_single_inr (b : (layered d wb).Bias) (a v : LayeredVertex d) :
    Graph.weight (EuclideanSpace.single (Sum.inr b : (layered d wb).Index) (1 : ℝ)) a v = 0 := by
  unfold Graph.weight
  split_ifs <;> simp

/-- The weight of a basis vector at an edge. -/
theorem weight_single_inl (e : (layered d wb).Edge) (a v : LayeredVertex d) :
    Graph.weight (EuclideanSpace.single (Sum.inl e : (layered d wb).Index) (1 : ℝ)) a v
      = if (a, v) = e.1 then 1 else 0 := by
  unfold Graph.weight
  split_ifs with h h'
  · have : (⟨(a, v), h⟩ : (layered d wb).Edge) = e := Subtype.ext h'
    simp [this]
  · have : (⟨(a, v), h⟩ : (layered d wb).Edge) ≠ e := fun he => h' (congrArg Subtype.val he)
    simp [this]
  · rename_i h''
    have he2 := e.2
    rw [← show (a, v) = e.1 from h''] at he2
    exact absurd he2 h
  · rfl

/-- **The entry of `∇_θ u_v(x)` at the edge `a → v`** is the activation `a_a(x)`. -/
theorem fderiv_pa_single_edge {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ : (layered d wb).Param) (x : ℝ) (e : (layered d wb).Edge) :
    fderiv ℝ (fun θ' => pa σ θ' x e.1.2) θ (EuclideanSpace.single (Sum.inl e) 1)
      = (layered d wb).act σ θ (fun _ => x) e.1.1 := by
  unfold pa
  rw [Graph.fderiv_pre_eq hσ, bias_single_inl, add_zero]
  rw [Finset.sum_eq_single e.1.1]
  · have hrec : ∀ a, (layered d wb).adj a e.1.2 →
        fderiv ℝ (fun θ' => (layered d wb).pre σ θ' (fun _ => x) a) θ
          (EuclideanSpace.single (Sum.inl e) 1) = 0 := fun a hav =>
      fderiv_pa_eq_zero_of_notMem hσ θ _ x a (single_eq_zero_of_adj hav rfl)
    rw [weight_single_inl, hrec _ e.2]
    simp
  · intro a _ ha
    have hne : (a, e.1.2) ≠ e.1 := fun h' => ha (congrArg Prod.fst h')
    rw [weight_single_inl, ite_eq_right hne]
    by_cases hav : (layered d wb).adj a e.1.2
    · have := fderiv_pa_eq_zero_of_notMem hσ θ (EuclideanSpace.single (Sum.inl e) 1) x a
        (single_eq_zero_of_adj hav rfl)
      unfold pa at this
      rw [this]; simp
    · rw [Graph.weight_of_not_adj θ hav]; simp
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **The entry of `∇_θ u_v(x)` at the bias of `v`** is `1`. -/
theorem fderiv_pa_single_bias {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ : (layered d wb).Param) (x : ℝ) (b : (layered d wb).Bias) :
    fderiv ℝ (fun θ' => pa σ θ' x b.1) θ (EuclideanSpace.single (Sum.inr b) 1) = 1 := by
  unfold pa
  rw [Graph.fderiv_pre_eq hσ, bias_single_inr, ite_eq_left rfl]
  rw [Finset.sum_eq_zero, zero_add]
  intro a _
  rw [weight_single_inr, zero_mul, zero_add]
  by_cases hav : (layered d wb).adj a b.1
  · have := fderiv_pa_eq_zero_of_notMem hσ θ (EuclideanSpace.single (Sum.inr b) 1) x a
      (single_eq_zero_of_adj hav rfl)
    unfold pa at this
    rw [this]
    simp
  · rw [Graph.weight_of_not_adj θ hav, zero_mul]

/-- The weight of `∇_θ u_v(x)` on the edge `a → v` is `a_a(x)`. -/
theorem weight_gradient_pa {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param)
    (x : ℝ) (a v : LayeredVertex d) :
    Graph.weight (∇ (fun θ' => pa σ θ' x v) θ) a v
      = if (layered d wb).adj a v then (layered d wb).act σ θ (fun _ => x) a else 0 := by
  unfold Graph.weight
  split_ifs with hav
  · rw [← fderiv_single_eq]
    exact fderiv_pa_single_edge hσ θ x ⟨(a, v), hav⟩
  · rfl

/-- The bias of `∇_θ u_v(x)` at `v` is `1` if `v` is biased. -/
theorem bias_gradient_pa {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param)
    (x : ℝ) (v : LayeredVertex d) :
    Graph.bias (∇ (fun θ' => pa σ θ' x v) θ) v = if (layered d wb).biased v then 1 else 0 := by
  unfold Graph.bias
  split_ifs with hb
  · rw [← fderiv_single_eq]
    exact fderiv_pa_single_bias hσ θ x ⟨v, hb⟩
  · rfl

/-! ### The functions `t` and `b` -/

/-- `t = ½ ‖ω‖²`, where `ω` is the row of weights of `v`. -/
noncomputable def tw (θ : (layered d wb).Param) (v : LayeredVertex d) : ℝ :=
  (1 / 2) * ∑ a, Graph.weight θ a v ^ 2

theorem hasFDerivAt_tw (θ : (layered d wb).Param) (v : LayeredVertex d) :
    HasFDerivAt (fun θ' => tw θ' v) (∑ a, Graph.weight θ a v • (Graph.weightL a v :
      (layered d wb).Param →L[ℝ] ℝ)) θ := by
  have h1 : ∀ a, HasFDerivAt (fun θ' : (layered d wb).Param => Graph.weight θ' a v ^ 2)
      ((2 * Graph.weight θ a v) • (Graph.weightL a v : (layered d wb).Param →L[ℝ] ℝ)) θ := by
    intro a
    have := (Graph.hasFDerivAt_weight (G := layered d wb) a v θ).pow 2
    simpa [pow_one] using this
  have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => h1 a).const_mul (1 / 2 : ℝ)
  unfold tw
  convert h2 using 1
  ext ξ
  simp [Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem contDiff_tw (v : LayeredVertex d) :
    ContDiff ℝ ∞ (fun θ : (layered d wb).Param => tw θ v) := by
  unfold tw
  exact contDiff_const.mul (ContDiff.sum fun a _ => (Graph.contDiff_weight a v).pow 2)

/-- **`F^x t = u(x) - b`.** -/
theorem fderiv_tw_gradient {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param)
    (x : ℝ) (v : LayeredVertex d) :
    fderiv ℝ (fun θ' => tw θ' v) θ (∇ (fun θ' => pa σ θ' x v) θ)
      = pa σ θ x v - Graph.bias θ v := by
  rw [(hasFDerivAt_tw θ v).fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [pa, Graph.pre_eq, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Graph.weightL_apply, weight_gradient_pa hσ]
  split_ifs with hav
  · rfl
  · rw [Graph.weight_of_not_adj θ hav]; simp

/-- **`F^x b = 1`** at a biased neuron. -/
theorem fderiv_bias_gradient {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param)
    (x : ℝ) {v : LayeredVertex d} (hv : (layered d wb).biased v) :
    fderiv ℝ (fun θ' => Graph.bias θ' v) θ (∇ (fun θ' => pa σ θ' x v) θ) = 1 := by
  rw [(Graph.hasFDerivAt_bias (G := layered d wb) v θ).fderiv, Graph.biasL_apply,
    bias_gradient_pa hσ, ite_eq_left hv]

/-! ### Exact pairs -/

/-- **The pair `(A, B)` is exact for the scalar network ending at `v`** (paragraph "Exact
functions"): there are a nonempty open set `O` of parameters, a nonempty open set `J` of
inputs and a smooth function `φ` on `O` with `F^x φ = A(u(x)) + t B(u(x))` for all `θ ∈ O` and
`x ∈ J`, where `t = ½ ‖ω‖²`. -/
def ExactAt (wb : Prop) (σ : ℝ → ℝ) (v : LayeredVertex d) (A B : ℝ → ℝ) : Prop :=
  ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧ ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧
    ∃ φ : (layered d wb).Param → ℝ, ContDiffOn ℝ ∞ φ O ∧ ∀ θ ∈ O, ∀ x ∈ J,
      fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ) = A (pa σ θ x v) + tw θ v * B (pa σ θ x v)

/-- **The pair `(A, B)` is exact at depth `k`**: it is exact for the scalar network ending at
some neuron of the layer `k`. -/
def ExactDepth (wb : Prop) (σ : ℝ → ℝ) (k : ℕ) (A B : ℝ → ℝ) : Prop :=
  ∃ (hk : k < h + 1) (j : Fin (d ⟨k, hk⟩)), ExactAt (d := d) wb σ ⟨⟨k, hk⟩, j⟩ A B

/-- A neuron of a layer `ℓ ≥ 1` carries a bias exactly in a network with biases. -/
theorem biased_iff (hd : ∀ ℓ, 0 < d ℓ) {v : LayeredVertex d} (hv : 0 < v.1.val) :
    (layered d wb).biased v ↔ wb := by
  constructor
  · exact fun h' => h'.1
  · intro hw
    exact ⟨hw, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by simp; omega⟩

/-- A global identity `F^x φ = A(u) + t B(u)` with a smooth `φ` gives an exact pair. -/
theorem exactAt_of_forall {σ : ℝ → ℝ} {v : LayeredVertex d} {A B : ℝ → ℝ}
    {φ : (layered d wb).Param → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hid : ∀ θ x, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)
      = A (pa σ θ x v) + tw θ v * B (pa σ θ x v)) : ExactAt wb σ v A B :=
  ⟨univ, isOpen_univ, univ_nonempty, univ, isOpen_univ, univ_nonempty, φ, hφ.contDiffOn,
    fun θ _ x _ => hid θ x⟩

/-- **Equation `na-eq:trivial`, with biases, first identity**: `F^x (½ (‖ω‖² + b²)) = u(x)`. -/
theorem exactAt_id_of_biased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v : LayeredVertex d}
    (hv : (layered d wb).biased v) : ExactAt wb σ v (fun z => z) (fun _ => 0) := by
  refine exactAt_of_forall (φ := fun θ => tw θ v + (1 / 2) * Graph.bias θ v ^ 2)
    ((contDiff_tw v).add (contDiff_const.mul ((Graph.contDiff_bias v).pow 2))) fun θ x => ?_
  have hb := (Graph.hasFDerivAt_bias (G := layered d wb) v θ)
  have h1 : HasFDerivAt (fun θ : (layered d wb).Param => tw θ v + (1 / 2) * Graph.bias θ v ^ 2)
      ((∑ a, Graph.weight θ a v • (Graph.weightL a v : (layered d wb).Param →L[ℝ] ℝ))
        + (1 / 2 : ℝ) • ((2 * Graph.bias θ v) • (Graph.biasL v :
          (layered d wb).Param →L[ℝ] ℝ))) θ := by
    refine (hasFDerivAt_tw θ v).add ?_
    have := (hb.pow 2).const_mul (1 / 2 : ℝ)
    simpa [pow_one] using this
  rw [h1.fderiv]
  have e1 := fderiv_tw_gradient hσ θ x v
  rw [(hasFDerivAt_tw θ v).fderiv] at e1
  simp only [add_apply, smul_apply, smul_eq_mul, e1,
    Graph.biasL_apply, bias_gradient_pa hσ, ite_eq_left hv]
  ring

/-- **Equation `na-eq:trivial`, with biases, second identity**: `F^x b = 1`. -/
theorem exactAt_const_of_biased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v : LayeredVertex d}
    (hv : (layered d wb).biased v) : ExactAt wb σ v (fun _ => 1) (fun _ => 0) :=
  exactAt_of_forall (Graph.contDiff_bias v) fun θ x => by
    rw [fderiv_bias_gradient hσ θ x hv]; ring

/-- **Equation `na-eq:trivial`, without biases, first identity**: `F^x t = u(x)`. -/
theorem exactAt_id_of_not_biased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) : ExactAt wb σ v (fun z => z) (fun _ => 0) :=
  exactAt_of_forall (contDiff_tw v) fun θ x => by
    rw [fderiv_tw_gradient hσ θ x v, Graph.bias_of_not_biased θ hv]; ring

/-- **Equation `na-eq:trivial`, without biases, second identity**: `F^x (½ t²) = t u(x)`. -/
theorem exactAt_t_of_not_biased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) : ExactAt wb σ v (fun _ => 0) (fun z => z) := by
  refine exactAt_of_forall (φ := fun θ => (1 / 2) * tw θ v ^ 2)
    (contDiff_const.mul ((contDiff_tw v).pow 2)) fun θ x => ?_
  have h1 : HasFDerivAt (fun θ : (layered d wb).Param => (1 / 2) * tw θ v ^ 2)
      ((1 / 2 : ℝ) • ((2 * tw θ v) • (∑ a, Graph.weight θ a v • (Graph.weightL a v :
        (layered d wb).Param →L[ℝ] ℝ)))) θ := by
    have := ((hasFDerivAt_tw θ v).pow 2).const_mul (1 / 2 : ℝ)
    simpa [pow_one] using this
  rw [h1.fderiv]
  have e1 := fderiv_tw_gradient hσ θ x v
  rw [(hasFDerivAt_tw θ v).fderiv, Graph.bias_of_not_biased θ hv, sub_zero] at e1
  simp only [smul_apply, smul_eq_mul, e1]
  ring

/-- Two global identities combine linearly. -/
theorem exact_comb {σ : ℝ → ℝ} {v : LayeredVertex d} {φ ψ : (layered d wb).Param → ℝ}
    {A B A' B' : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h1 : ∀ θ x, fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)
      = A (pa σ θ x v) + tw θ v * B (pa σ θ x v))
    (h2 : ∀ θ x, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ)
      = A' (pa σ θ x v) + tw θ v * B' (pa σ θ x v)) (α β : ℝ) :
    ∀ θ x, fderiv ℝ (fun θ => α * φ θ + β * ψ θ) θ (∇ (fun θ' => pa σ θ' x v) θ)
      = (α * A (pa σ θ x v) + β * A' (pa σ θ x v))
        + tw θ v * (α * B (pa σ θ x v) + β * B' (pa σ θ x v)) := by
  intro θ x
  have hd : HasFDerivAt (fun θ => α * φ θ + β * ψ θ)
      (α • fderiv ℝ φ θ + β • fderiv ℝ ψ θ) θ :=
    (((hφ.differentiable (by simp)) θ).hasFDerivAt.const_mul α).add
      (((hψ.differentiable (by simp)) θ).hasFDerivAt.const_mul β)
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, h1, h2]
  ring

/-- **The functions of `𝒯 = span{1, z}` are exact, with biases.** -/
theorem exactAt_trivial_biased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v : LayeredVertex d}
    (hv : (layered d wb).biased v) (α γ : ℝ) :
    ∃ φ : (layered d wb).Param → ℝ, ContDiff ℝ ∞ φ ∧ ∀ θ x,
      fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)
        = (α + γ * pa σ θ x v) + tw θ v * 0 := by
  have hφ : ContDiff ℝ ∞ (fun θ : (layered d wb).Param => Graph.bias θ v) :=
    Graph.contDiff_bias v
  have hψ : ContDiff ℝ ∞ (fun θ : (layered d wb).Param => tw θ v + (1 / 2) * Graph.bias θ v ^ 2) :=
    (contDiff_tw v).add (contDiff_const.mul ((Graph.contDiff_bias v).pow 2))
  have h1 : ∀ θ x, fderiv ℝ (fun θ : (layered d wb).Param => Graph.bias θ v) θ
      (∇ (fun θ' => pa σ θ' x v) θ) = (fun _ => (1 : ℝ)) (pa σ θ x v)
        + tw θ v * (fun _ => (0 : ℝ)) (pa σ θ x v) := fun θ x => by
    rw [fderiv_bias_gradient hσ θ x hv]; ring
  obtain ⟨O, -, -, J, -, -, φ', -, -⟩ := exactAt_id_of_biased (σ := σ) hσ hv
  have h2 : ∀ θ x, fderiv ℝ (fun θ : (layered d wb).Param => tw θ v + (1 / 2) * Graph.bias θ v ^ 2)
      θ (∇ (fun θ' => pa σ θ' x v) θ) = (fun z => z) (pa σ θ x v)
        + tw θ v * (fun _ => (0 : ℝ)) (pa σ θ x v) := by
    intro θ x
    have hb := (Graph.hasFDerivAt_bias (G := layered d wb) v θ)
    have h1 : HasFDerivAt
        (fun θ : (layered d wb).Param => tw θ v + (1 / 2) * Graph.bias θ v ^ 2)
        ((∑ a, Graph.weight θ a v • (Graph.weightL a v : (layered d wb).Param →L[ℝ] ℝ))
          + (1 / 2 : ℝ) • ((2 * Graph.bias θ v) • (Graph.biasL v :
            (layered d wb).Param →L[ℝ] ℝ))) θ := by
      refine (hasFDerivAt_tw θ v).add ?_
      have := (hb.pow 2).const_mul (1 / 2 : ℝ)
      simpa [pow_one] using this
    rw [h1.fderiv]
    have e1 := fderiv_tw_gradient hσ θ x v
    rw [(hasFDerivAt_tw θ v).fderiv] at e1
    simp only [add_apply, smul_apply, smul_eq_mul, e1,
      Graph.biasL_apply, bias_gradient_pa hσ, ite_eq_left hv]
    ring
  refine ⟨fun θ => α * Graph.bias θ v + γ * (tw θ v + (1 / 2) * Graph.bias θ v ^ 2),
    (contDiff_const.mul hφ).add (contDiff_const.mul hψ), fun θ x => ?_⟩
  rw [exact_comb (A := fun _ => 1) (B := fun _ => 0) (A' := fun z => z) (B' := fun _ => 0)
    hφ hψ h1 h2 α γ θ x]
  ring

/-- **The trivial pairs `(α z, γ z)` are exact, without biases.** -/
theorem exactAt_trivial_unbiased {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {v : LayeredVertex d}
    (hv : ¬ (layered d wb).biased v) (α γ : ℝ) :
    ∃ φ : (layered d wb).Param → ℝ, ContDiff ℝ ∞ φ ∧ ∀ θ x,
      fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)
        = α * pa σ θ x v + tw θ v * (γ * pa σ θ x v) := by
  have hφ : ContDiff ℝ ∞ (fun θ : (layered d wb).Param => tw θ v) := contDiff_tw v
  have hψ : ContDiff ℝ ∞ (fun θ : (layered d wb).Param => (1 / 2) * tw θ v ^ 2) :=
    contDiff_const.mul ((contDiff_tw v).pow 2)
  have h1 : ∀ θ x, fderiv ℝ (fun θ : (layered d wb).Param => tw θ v) θ
      (∇ (fun θ' => pa σ θ' x v) θ) = (fun z => z) (pa σ θ x v)
        + tw θ v * (fun _ => (0 : ℝ)) (pa σ θ x v) := fun θ x => by
    rw [fderiv_tw_gradient hσ θ x v, Graph.bias_of_not_biased θ hv]; ring
  have h2 : ∀ θ x, fderiv ℝ (fun θ : (layered d wb).Param => (1 / 2) * tw θ v ^ 2) θ
      (∇ (fun θ' => pa σ θ' x v) θ) = (fun _ => (0 : ℝ)) (pa σ θ x v)
        + tw θ v * (fun z => z) (pa σ θ x v) := by
    intro θ x
    have h1 : HasFDerivAt (fun θ : (layered d wb).Param => (1 / 2) * tw θ v ^ 2)
        ((1 / 2 : ℝ) • ((2 * tw θ v) • (∑ a, Graph.weight θ a v • (Graph.weightL a v :
          (layered d wb).Param →L[ℝ] ℝ)))) θ := by
      have := ((hasFDerivAt_tw θ v).pow 2).const_mul (1 / 2 : ℝ)
      simpa [pow_one] using this
    rw [h1.fderiv]
    have e1 := fderiv_tw_gradient hσ θ x v
    rw [(hasFDerivAt_tw θ v).fderiv, Graph.bias_of_not_biased θ hv, sub_zero] at e1
    simp only [smul_apply, smul_eq_mul, e1]
    ring
  refine ⟨fun θ => α * tw θ v + γ * ((1 / 2) * tw θ v ^ 2),
    (contDiff_const.mul hφ).add (contDiff_const.mul hψ), fun θ x => ?_⟩
  rw [exact_comb (A := fun z => z) (B := fun _ => 0) (A' := fun _ => 0) (B' := fun z => z)
    hφ hψ h1 h2 α γ θ x]
  ring

/-- **Subtracting a globally exact pair** from an exact pair gives an exact pair. -/
theorem ExactAt.sub_global {σ : ℝ → ℝ} {v : LayeredVertex d} {A B A' B' : ℝ → ℝ}
    (hAB : ExactAt wb σ v A B) {ψ : (layered d wb).Param → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hid : ∀ θ x, fderiv ℝ ψ θ (∇ (fun θ' => pa σ θ' x v) θ)
      = A' (pa σ θ x v) + tw θ v * B' (pa σ θ x v)) :
    ExactAt wb σ v (fun z => A z - A' z) (fun z => B z - B' z) := by
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hφid⟩ := hAB
  refine ⟨O, hO, hOne, J, hJ, hJne, fun θ => φ θ - ψ θ, hφ.sub hψ.contDiffOn,
    fun θ hθ x hx => ?_⟩
  have hd1 : DifferentiableAt ℝ φ θ :=
    (hφ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hθ)
  have hd2 : DifferentiableAt ℝ ψ θ := (hψ.differentiable (by simp)) θ
  rw [fderiv_fun_sub hd1 hd2]
  show fderiv ℝ φ θ _ - fderiv ℝ ψ θ _ = _
  rw [hφid θ hθ x hx, hid θ x]
  ring

/-! ### The variation space -/

/-- The variations of `u_v` at `θ` as functions of `x`. -/
noncomputable def varMap (σ : ℝ → ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) :
    (layered d wb).Param →ₗ[ℝ] (ℝ → ℝ) where
  toFun g x := fderiv ℝ (fun θ' => pa σ θ' x v) θ g
  map_add' g g' := by funext x; simp
  map_smul' c g := by funext x; simp

/-- **The space of the variations of `u_v` at `θ`**, a finite-dimensional space of functions of
`x`. It contains `F^x φ` for every `φ`. -/
noncomputable def varSp (σ : ℝ → ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) :
    Submodule ℝ (ℝ → ℝ) :=
  LinearMap.range (varMap σ θ v)

instance (σ : ℝ → ℝ) (θ : (layered d wb).Param) (v : LayeredVertex d) :
    Module.Finite ℝ (varSp σ θ v) := by
  unfold varSp
  infer_instance

/-- `x ↦ F^x φ(θ)` lies in the variation space. -/
theorem fderiv_gradient_mem_varSp (σ : ℝ → ℝ) (φ : (layered d wb).Param → ℝ)
    (θ : (layered d wb).Param) (v : LayeredVertex d) :
    (fun x => fderiv ℝ φ θ (∇ (fun θ' => pa σ θ' x v) θ)) ∈ varSp σ θ v := by
  refine ⟨∇ φ θ, ?_⟩
  funext x
  exact (fderiv_gradient_comm φ (fun θ' => pa σ θ' x v) θ).symm

/-- **`A(u) + t B(u) ∈ V_k` on an open set of parameters** (paragraph "Exact functions"). -/
theorem ExactAt.mem_varSp {σ : ℝ → ℝ} {v : LayeredVertex d} {A B : ℝ → ℝ}
    (hAB : ExactAt wb σ v A B) :
    ∃ O : Set (layered d wb).Param, IsOpen O ∧ O.Nonempty ∧ ∃ J : Set ℝ, IsOpen J ∧
      J.Nonempty ∧ ∀ θ ∈ O, ∃ w ∈ varSp σ θ v, ∀ x ∈ J,
        w x = A (pa σ θ x v) + tw θ v * B (pa σ θ x v) := by
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, -, hφid⟩ := hAB
  exact ⟨O, hO, hOne, J, hJ, hJne, fun θ hθ => ⟨_, fderiv_gradient_mem_varSp σ φ θ v,
    fun x hx => hφid θ hθ x hx⟩⟩

end NonPoly

end ConservationLaws
