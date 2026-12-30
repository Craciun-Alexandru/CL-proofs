/-
Two general facts on networks on a graph, used for the limit system of the monomial count.
Paper: proof of Lemma `app-lem:balances` (the rescaling `θ_λ`), Section `app-m-sec:limit` and
Lemma `app-m-lem:glue` (sections/appendix/d-monomial.tex, e-monomial-proof.tex).

* `Graph.rescale c θ`: for `σ(z) = z^r`, multiply the weight of every edge `a → v` by
  `c_v / c_a^r` and the bias of `v` by `c_v` (the rescaling symmetry of all hidden neurons at
  once, with factors `c_v ≠ 0`, `c_v = 1` at the inputs). Then every pre-activation `u_v` is
  multiplied by `c_v` (`pre_rescale`).
* `Graph.pre_embed`: a network which contains a smaller network as an induced subgraph, such
  that the vertices outside of the subgraph send nothing into it (their weights into the
  subgraph vanish), computes the smaller network on the subgraph.
-/
import ConservationLaws.Backprop

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### Parameters with prescribed weights and biases -/

/-- The parameter with the weights `w a v` and the biases `b v`. -/
noncomputable def paramOf (w : V → V → ℝ) (b : V → ℝ) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => w e.1.1 e.1.2
    | Sum.inr u => b u.1

theorem weight_paramOf (w : V → V → ℝ) (b : V → ℝ) (a v : V) :
    weight (paramOf (G := G) w b) a v = if G.adj a v then w a v else 0 := by
  unfold weight
  split_ifs <;> simp [paramOf]

theorem bias_paramOf (w : V → V → ℝ) (b : V → ℝ) (v : V) :
    bias (paramOf (G := G) w b) v = if G.biased v then b v else 0 := by
  unfold bias
  split_ifs <;> simp [paramOf]

/-- A map into the parameter space is smooth if all its weights and biases are. -/
theorem contDiff_paramOf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    {w : F → V → V → ℝ} {b : F → V → ℝ} (hw : ∀ a v, ContDiff ℝ n fun q => w q a v)
    (hb : ∀ v, ContDiff ℝ n fun q => b q v) :
    ContDiff ℝ n fun q => paramOf (G := G) (w q) (b q) := by
  refine contDiff_euclidean.mpr fun i => ?_
  rcases i with e | u
  · exact hw e.1.1 e.1.2
  · exact hb u.1

/-- The activation at the rescaled parameter. -/
theorem act_eq_pow (r : ℕ) (θ : G.Param) (x : G.Input → ℝ) {v : V} (hv : ¬ G.IsInput v) :
    G.act (fun z => z ^ r) θ x v = G.pre (fun z => z ^ r) θ x v ^ r :=
  act_of_not_isInput _ θ x hv

/-! ### Rescaling all neurons at once -/

/-- The parameter with the weight of every edge `a → v` multiplied by `c_v / c_a^r` and the
bias of `v` multiplied by `c_v`. -/
noncomputable def rescale (r : ℕ) (c : V → ℝ) (θ : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => c e.1.2 / c e.1.1 ^ r * θ (Sum.inl e)
    | Sum.inr u => c u.1 * θ (Sum.inr u)

theorem weight_rescale (r : ℕ) (c : V → ℝ) (θ : G.Param) (a v : V) :
    weight (rescale r c θ) a v = c v / c a ^ r * weight θ a v := by
  unfold weight
  split_ifs <;> simp_all [rescale]

theorem bias_rescale (r : ℕ) (c : V → ℝ) (θ : G.Param) (v : V) :
    bias (rescale r c θ) v = c v * bias θ v := by
  unfold bias
  split_ifs <;> simp_all [rescale]

/-- **The rescaling symmetry for all neurons at once** (proof of Lemma `app-lem:balances`,
Section `app-m-sec:limit`): for `σ(z) = z^r`, if `c_v ≠ 0` for all `v` and `c_v = 1` at the
inputs, the pre-activation of `v` at the rescaled parameter is `c_v u_v`. -/
theorem pre_rescale (r : ℕ) {c : V → ℝ} (hc : ∀ v, c v ≠ 0) (hin : ∀ v, G.IsInput v → c v = 1)
    (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    G.pre (fun z => z ^ r) (rescale r c θ) x v = c v * G.pre (fun z => z ^ r) θ x v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [pre_eq_sum_ite, pre_eq_sum_ite, mul_add, Finset.mul_sum, bias_rescale]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte, weight_rescale]
      by_cases ha : G.IsInput a
      · rw [act_of_isInput _ _ _ ha, act_of_isInput _ _ _ ha, hin a ha]
        ring
      · rw [act_of_not_isInput _ _ _ ha, act_of_not_isInput _ _ _ ha, ih a h]
        have := hc a
        field_simp
        ring
    · simp [h]

/-- The activations at the rescaled parameter are multiplied by `c_v^r`. -/
theorem act_rescale (r : ℕ) {c : V → ℝ} (hc : ∀ v, c v ≠ 0) (hin : ∀ v, G.IsInput v → c v = 1)
    (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    G.act (fun z => z ^ r) (rescale r c θ) x v = c v ^ r * G.act (fun z => z ^ r) θ x v := by
  by_cases hv : G.IsInput v
  · rw [act_of_isInput _ _ _ hv, act_of_isInput _ _ _ hv, hin v hv, one_pow, one_mul]
  · rw [act_of_not_isInput _ _ _ hv, act_of_not_isInput _ _ _ hv, pre_rescale r hc hin, mul_pow]

/-- The backward pass at the rescaled parameter: `g_v` is divided by `c_v` (if `c_o = 1`). -/
theorem back_rescale (r : ℕ) {c : V → ℝ} (hc : ∀ v, c v ≠ 0) (hin : ∀ v, G.IsInput v → c v = 1)
    (θ : G.Param) (x : G.Input → ℝ) {o : V} (ho : c o = 1) (v : V) :
    G.back (fun z => z ^ r) (rescale r c θ) x o v = G.back (fun z => z ^ r) θ x o v / c v := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o
    · subst hv; simp [ho]
    · rw [back_eq _ _ _ hv, back_eq _ _ _ hv, pre_rescale r hc hin]
      have hsum : ∑ t, weight (rescale r c θ) v t * G.back (fun z => z ^ r) (rescale r c θ) x o t
          = (1 / c v ^ r) * ∑ t, weight θ v t * G.back (fun z => z ^ r) θ x o t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : G.adj v t
        · rw [ih t h, weight_rescale]
          have := hc t
          have := hc v
          field_simp
        · rw [weight_of_not_adj _ h, weight_of_not_adj _ h]; simp
      rw [hsum]
      have hd : ∀ u : ℝ, deriv (fun z : ℝ => z ^ r) u = r * u ^ (r - 1) :=
        fun u => (hasDerivAt_pow r u).deriv
      rw [hd, hd]
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0; simp
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have := hc v
        simp only [Nat.add_sub_cancel, mul_pow]
        field_simp
        ring

/-! ### A network inside a larger one -/

section embed

variable {V' : Type*} [Fintype V'] {G' : Graph V'}

/-- **A subnetwork** (Section `app-m-sec:limit`; compare Lemma `app-m-lem:glue`). Let `ι` embed
the graph `G'` into `G` as an induced subgraph which contains exactly the inputs of `G'` among
the inputs of `G`. Let `θ` and `θ'` be parameters of `G` and `G'` which agree on `G'`, such that
the weight of every edge from a vertex outside of `G'` into `G'` vanishes. Then on `G'` the
forward pass of `G` is the forward pass of `G'`. -/
theorem pre_embed {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (σ : ℝ → ℝ) {θ : G.Param} {θ' : G'.Param}
    (hw : ∀ a v, weight θ' a v = weight θ (ι a) (ι v)) (hb : ∀ v, bias θ' v = bias θ (ι v))
    (hout : ∀ a, a ∉ Set.range ι → ∀ v, weight θ a (ι v) = 0) {x : G.Input → ℝ}
    {x' : G'.Input → ℝ} (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩)
    (v : V') : G.pre σ θ x (ι v) = G'.pre σ θ' x' v := by
  induction v using G'.acyclic.induction with
  | _ v ih =>
    rw [pre_eq, pre_eq, hb]
    congr 1
    symm
    refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun a => ?_)
    · rw [hout a ha, zero_mul]
    · rw [hw]
      by_cases h : G'.adj a v
      · congr 1
        by_cases ha : G'.IsInput a
        · rw [act_of_isInput _ _ _ ha, act_of_isInput _ _ _ ((hinp a).mp ha), hx]
        · rw [act_of_not_isInput _ _ _ ha, act_of_not_isInput _ _ _ (fun h' => ha ((hinp a).mpr h')),
            ih a h]
      · rw [weight_of_not_adj θ (fun h' => h ((hadj a v).mpr h')), zero_mul, zero_mul]

/-- The same for the activations. -/
theorem act_embed {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (σ : ℝ → ℝ) {θ : G.Param} {θ' : G'.Param}
    (hw : ∀ a v, weight θ' a v = weight θ (ι a) (ι v)) (hb : ∀ v, bias θ' v = bias θ (ι v))
    (hout : ∀ a, a ∉ Set.range ι → ∀ v, weight θ a (ι v) = 0) {x : G.Input → ℝ}
    {x' : G'.Input → ℝ} (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩)
    (v : V') : G.act σ θ x (ι v) = G'.act σ θ' x' v := by
  by_cases hv : G'.IsInput v
  · rw [act_of_isInput _ _ _ hv, act_of_isInput _ _ _ ((hinp v).mp hv), hx]
  · rw [act_of_not_isInput _ _ _ hv, act_of_not_isInput _ _ _ (fun h' => hv ((hinp v).mpr h')),
      pre_embed hι hadj hinp σ hw hb hout hx]

/-- **The backward pass of a subnetwork.** If moreover all weights of the edges which leave the
vertices outside of `G'` vanish, then the backward pass of `G` towards an output `ι o'` is the
backward pass of `G'` on `G'`, and it vanishes outside of `G'`. -/
theorem back_embed {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (σ : ℝ → ℝ) {θ : G.Param} {θ' : G'.Param}
    (hw : ∀ a v, weight θ' a v = weight θ (ι a) (ι v)) (hb : ∀ v, bias θ' v = bias θ (ι v))
    (hdead : ∀ a, a ∉ Set.range ι → ∀ v, weight θ a v = 0) {x : G.Input → ℝ}
    {x' : G'.Input → ℝ} (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩)
    (o' v : V') : G.back σ θ x (ι o') (ι v) = G'.back σ θ' x' o' v := by
  have hzero : ∀ a, a ∉ Set.range ι → G.back σ θ x (ι o') a = 0 := by
    intro a ha
    have hao : a ≠ ι o' := fun h => ha ⟨o', h.symm⟩
    rw [back_eq _ _ _ hao]
    simp [hdead a ha]
  induction v using G'.wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o'
    · subst hv; simp
    · have hv' : ι v ≠ ι o' := fun h => hv (hι h)
      rw [back_eq _ _ _ hv, back_eq _ _ _ hv',
        pre_embed hι hadj hinp σ hw hb (fun a ha v => hdead a ha (ι v)) hx]
      congr 1
      symm
      refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun t => ?_)
      · rw [hzero a ha, mul_zero]
      · rw [hw]
        by_cases h : G'.adj v t
        · rw [ih t h]
        · rw [weight_of_not_adj θ (fun h' => h ((hadj v t).mpr h')), zero_mul, zero_mul]

end embed

end Graph

end ConservationLaws
