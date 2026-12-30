/-
Without biases and with `σ(z) = z^r`, the network function is a homogeneous polynomial in the
input, and the evaluation gradients span a space whose dimension does not grow with the widths.
Paper: sections/appendix/d-monomial.tex, introduction ("The evaluation gradients of a network
without biases span a space of dimension at most `d_h binom(d_0 + r^{h-1}, d_0)`, which does not
grow with the widths"), and sections/appendix/proof-details.tex (the architecture
`(2, 6, 7, 1)`).

On a graph without biases, with `σ(z) = z^r`, every pre-activation `u_v` is the evaluation at
the input `x` of a polynomial `P_v(θ)` in the inputs (`CountPoly.prePoly`), whose coefficients
are differentiable functions of `θ`. If a function `δ` on the vertices is compatible with the
edges (`δ(v) = 1` for an edge from an input, `δ(v) = r δ(a)` for an edge from a hidden neuron
`a`), then `P_v(θ)` is homogeneous of degree `δ(v)`. Then
`∇_θ f^o_θ(x) = ∑_α x^α ∇_θ c_{α,o}(θ)` over the exponents `α` of degree `δ(o)`, so the span of
the vectors `∇_θ f^o_θ(x)` has dimension at most `∑_o binom(|I| + δ(o) - 1, δ(o))`.

* `CountPoly.finrank_span_fields_le`: this bound on any graph.
* `CountPoly.layered_homogeneous`: **for the layered network `(d_0, …, d_h)` without biases,
  `f^o_θ` is a homogeneous polynomial of degree `r^{h-1}` in `x`, and
  `dim span {∇_θ f^o_θ(x)} ≤ d_h binom(d_0 - 1 + r^{h-1}, d_0 - 1) ≤ d_h binom(d_0 + r^{h-1}, d_0)`
  at every `θ`**, independently of the widths `d_1, …, d_{h-1}`.
-/
import ConservationLaws.LayeredLaw
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace CountPoly

open scoped Classical Gradient RealInnerProductSpace
open Finset Module Graph _root_.MvPolynomial

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The polynomials of the pre-activations -/

variable (G) in
/-- The pre-activation `u_v` as a polynomial in the inputs, for `σ(z) = z^r` without biases:
`P_v = ∑_{a → v} w_{av} A_a`, with `A_a = x_a` for an input and `A_a = P_a^r` otherwise. -/
noncomputable def prePoly (r : ℕ) (θ : G.Param) : V → MvPolynomial G.Input ℝ :=
  G.acyclic.fix fun v rec => ∑ a, if h : G.adj a v then
    C (weight θ a v) * (if ha : G.IsInput a then X ⟨a, ha⟩ else rec a h ^ r) else 0

variable (G) in
/-- The activation `a_v` as a polynomial in the inputs. -/
noncomputable def actPoly (r : ℕ) (θ : G.Param) (a : V) : MvPolynomial G.Input ℝ :=
  if ha : G.IsInput a then X ⟨a, ha⟩ else prePoly G r θ a ^ r

theorem prePoly_eq (r : ℕ) (θ : G.Param) (v : V) :
    prePoly G r θ v = ∑ a, if G.adj a v then C (weight θ a v) * actPoly G r θ a else 0 := by
  rw [prePoly, WellFounded.fix_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.adj a v
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]

/-- Without biases, `u_v = P_v(θ)(x)`. -/
theorem eval_prePoly (hG : G.WithoutBiases) (r : ℕ) (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    eval x (prePoly G r θ v) = G.pre (fun z => z ^ r) θ x v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [prePoly_eq, pre_eq_sum_ite, bias_of_not_biased θ (hG v), add_zero, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte, map_mul, eval_C]
      congr 1
      unfold actPoly act
      by_cases ha : G.IsInput a
      · simp [ha]
      · simp only [ha, ↓reduceDIte, map_pow, ih a h]
    · simp [h]

/-- **Homogeneity**: if `δ(v) = 1` for every edge from an input to `v` and `δ(v) = r δ(a)` for
every edge from a non-input `a` to `v`, then `P_v(θ)` is homogeneous of degree `δ(v)`. -/
theorem isHomogeneous_prePoly (r : ℕ) (θ : G.Param) {δ : V → ℕ}
    (hδ : ∀ a v, G.adj a v → δ v = if G.IsInput a then 1 else r * δ a) (v : V) :
    (prePoly G r θ v).IsHomogeneous (δ v) := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [prePoly_eq]
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      have hA : (actPoly G r θ a).IsHomogeneous (δ v) := by
        unfold actPoly
        by_cases ha : G.IsInput a
        · simp only [ha, ↓reduceDIte]
          rw [hδ a v h]
          simp only [ha, ↓reduceIte]
          exact isHomogeneous_X _ _
        · simp only [ha, ↓reduceDIte]
          rw [hδ a v h]
          simp only [ha, ↓reduceIte]
          rw [mul_comm]
          exact (ih a h).pow r
      exact hA.C_mul _
    · simp only [h, ↓reduceIte]
      exact isHomogeneous_zero (σ := G.Input) ℝ _

/-! ### The coefficients are differentiable in the parameter -/

/-- All coefficients of the polynomials `P(θ)` are differentiable functions of `θ`. -/
def CoeffDiff (P : G.Param → MvPolynomial G.Input ℝ) : Prop :=
  ∀ m, Differentiable ℝ fun θ => (P θ).coeff m

theorem coeffDiff_mul {P Q : G.Param → MvPolynomial G.Input ℝ} (hP : CoeffDiff P)
    (hQ : CoeffDiff Q) : CoeffDiff fun θ => P θ * Q θ := by
  unfold CoeffDiff at *
  intro m
  simp only [coeff_mul]
  exact Differentiable.fun_sum fun x _ => (hP x.1).mul (hQ x.2)

theorem coeffDiff_pow {P : G.Param → MvPolynomial G.Input ℝ} (hP : CoeffDiff P) (n : ℕ) :
    CoeffDiff fun θ => P θ ^ n := by
  unfold CoeffDiff at *
  induction n with
  | zero =>
    intro m
    simp only [pow_zero]
    exact differentiable_const _
  | succ n ih =>
    simp only [pow_succ]
    exact coeffDiff_mul ih hP

theorem coeffDiff_prePoly (r : ℕ) (v : V) : CoeffDiff fun θ => prePoly G r θ v := by
  unfold CoeffDiff
  induction v using G.acyclic.induction with
  | _ v ih =>
    intro m
    simp only [prePoly_eq, coeff_sum]
    refine Differentiable.fun_sum fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte, coeff_C_mul]
      refine Differentiable.mul (fun θ => differentiableAt_weight a v θ) ?_
      unfold actPoly
      by_cases ha : G.IsInput a
      · simp only [ha, ↓reduceDIte]
        exact differentiable_const _
      · simp only [ha, ↓reduceDIte]
        exact coeffDiff_pow (ih a h) r m
    · simp [h]

/-! ### The span of the evaluation gradients -/

/-- A homogeneous polynomial of degree `N` is the sum over the exponents of degree `N`. -/
theorem eval_eq_sum_antidiag {ι : Type*} [Fintype ι] [DecidableEq ι] {P : MvPolynomial ι ℝ} {N : ℕ}
    (hP : P.IsHomogeneous N) (x : ι → ℝ) :
    eval x P = ∑ m ∈ (univ : Finset ι).finsuppAntidiag N, P.coeff m * ∏ i, x i ^ m i := by
  rw [eval_eq']
  refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · rw [mem_finsuppAntidiag]
    refine ⟨?_, by simp⟩
    by_contra hne
    have h0 := hP.coeff_eq_zero (d := m) (by rw [Finsupp.degree_eq_sum]; exact hne)
    exact (mem_support_iff.mp hm) h0
  · rw [notMem_support_iff.mp hm, zero_mul]

theorem gradient_sum_mul_const {ι : Type*} (s : Finset ι) (c : ι → G.Param → ℝ) (a : ι → ℝ)
    {θ : G.Param} (hc : ∀ i ∈ s, DifferentiableAt ℝ (c i) θ) :
    ∇ (fun θ' => ∑ i ∈ s, c i θ' * a i) θ = ∑ i ∈ s, a i • ∇ (c i) θ := by
  refine ext_inner_right ℝ fun ξ => ?_
  have h := HasFDerivAt.fun_sum (u := s) fun i hi => ((hc i hi).hasFDerivAt.mul_const (a i))
  rw [inner_gradient_left, h.fderiv, sum_inner]
  simp only [inner_smul_left, inner_gradient_left, conj_trivial]
  simp

/-- The index set `{(o, α) : α of degree δ(o)}` of the coefficients `c_{α,o}`. -/
abbrev CoeffIndex (G : Graph V) (δ : V → ℕ) : Type _ :=
  Σ o : G.Output, ((univ : Finset G.Input).finsuppAntidiag (δ o) : Finset (G.Input →₀ ℕ))

/-- **`∇_θ f^o_θ(x) = ∑_α x^α ∇_θ c_{α,o}(θ)`**: every evaluation gradient lies in the span of the
gradients of the coefficients. -/
theorem field_mem_span (hG : G.WithoutBiases) (r : ℕ) {δ : V → ℕ}
    (hδ : ∀ a v, G.adj a v → δ v = if G.IsInput a then 1 else r * δ a) (θ : G.Param)
    (x : G.Input → ℝ) (o : G.Output) :
    (G.family (fun z => z ^ r) ∅).field θ x o ∈ Submodule.span ℝ (Set.range
      fun p : CoeffIndex G δ => ∇ (fun θ' => (prePoly G r θ' p.1).coeff p.2.1) θ) := by
  have hfun : (fun θ' => G.pre (fun z => z ^ r) θ' x o)
      = fun θ' => ∑ m ∈ (univ : Finset G.Input).finsuppAntidiag (δ o),
          (prePoly G r θ' o).coeff m * ∏ i, x i ^ m i := by
    funext θ'
    rw [← eval_prePoly hG, eval_eq_sum_antidiag (isHomogeneous_prePoly r θ' hδ o)]
  have hf : (G.family (fun z => z ^ r) ∅).field θ x o
      = ∇ (fun θ' => G.pre (fun z => z ^ r) θ' x o) θ := rfl
  rw [hf, hfun, gradient_sum_mul_const _ _ _ fun m _ => coeffDiff_prePoly (G := G) r (o : V) m θ]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨o, ⟨m, hm⟩⟩, rfl⟩

/-- **The evaluation gradients span at most `∑_o binom(|I| + δ(o) - 1, δ(o))` dimensions**, on a
graph without biases with `σ(z) = z^r` and a compatible degree function `δ`, at every `θ`. -/
theorem finrank_span_fields_le (hG : G.WithoutBiases) (r : ℕ) {δ : V → ℕ}
    (hδ : ∀ a v, G.adj a v → δ v = if G.IsInput a then 1 else r * δ a) (θ : G.Param) :
    finrank ℝ (Submodule.span ℝ ((G.family (fun z => z ^ r) ∅).fields θ))
      ≤ ∑ o : G.Output, (Fintype.card G.Input + δ o - 1).choose (δ o) := by
  have hle : Submodule.span ℝ ((G.family (fun z => z ^ r) ∅).fields θ)
      ≤ Submodule.span ℝ (Set.range
        fun p : CoeffIndex G δ => ∇ (fun θ' => (prePoly G r θ' p.1).coeff p.2.1) θ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, -, o, rfl⟩
    exact field_mem_span hG r hδ θ x o
  refine (Submodule.finrank_mono hle).trans (finrank_range_le_card _ |>.trans ?_)
  rw [Fintype.card_sigma]
  refine le_of_eq (Finset.sum_congr rfl fun o _ => ?_)
  rw [Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]

/-! ### The layered network -/

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The degrees `δ⟨ℓ, k⟩ = r^{ℓ-1}` of the layered network. -/
theorem layered_hδ (hd : ∀ ℓ, 0 < d ℓ) (r : ℕ) :
    ∀ a v : LayeredVertex d, (layered d False).adj a v →
      r ^ (v.1.val - 1) = if (layered d False).IsInput a then 1 else r * r ^ (a.1.val - 1) := by
  intro a v hav
  have hav' : a.1.val + 1 = v.1.val := hav
  by_cases ha : (layered d False).IsInput a
  · have h0 := (layered.isInput_iff hd a).mp ha
    simp only [ha, ↓reduceIte]
    rw [show v.1.val - 1 = 0 by omega, pow_zero]
  · have h0 : a.1.val ≠ 0 := fun h0 => ha ((layered.isInput_iff hd a).mpr h0)
    simp only [ha, ↓reduceIte]
    rw [← pow_succ']
    congr 1
    omega

theorem card_input (hd : ∀ ℓ, 0 < d ℓ) :
    Fintype.card (layered d False).Input = d 0 := by
  have h1 : Fintype.card (layered d False).Input
      = (Finset.univ.filter fun v : LayeredVertex d => v.1.val = 0).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [layered.isInput_iff hd v]
  rw [h1, Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single (0 : Fin (h + 1))]
  · simp
  · intro ℓ _ hℓ
    have : ℓ.val ≠ 0 := fun e => hℓ (Fin.ext e)
    simp [this]
  · simp

theorem card_output (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) :
    Fintype.card (layered d False).Output = d (Fin.last h) := by
  have h1 : Fintype.card (layered d False).Output
      = (Finset.univ.filter fun v : LayeredVertex d => v.1.val = h).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp [layered.isOutput_iff hd hh v]
  rw [h1, Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single (Fin.last h)]
  · simp
  · intro ℓ _ hℓ
    have : ℓ.val ≠ h := fun e => hℓ (Fin.ext (by simp [e]))
    simp [this]
  · simp

/-- **The network function of the layered network `(d_0, …, d_h)` without biases with
`σ(z) = z^r` is a homogeneous polynomial of degree `r^{h-1}` in the input, and the evaluation
gradients span a space of dimension at most
`d_h binom(d_0 - 1 + r^{h-1}, d_0 - 1) ≤ d_h binom(d_0 + r^{h-1}, d_0)`** (introduction of
Appendix `sec:appendix-monomial`), at every parameter, whatever the widths `d_1, …, d_{h-1}`.
Positive widths and `h ≥ 1`. -/
theorem layered_homogeneous (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (r : ℕ)
    (θ : (layered d False).Param) :
    (∀ o : (layered d False).Output, ∃ P : MvPolynomial (layered d False).Input ℝ,
        P.IsHomogeneous (r ^ (h - 1)) ∧
        ∀ x, ((layered d False).family (fun z => z ^ r) ∅).f θ x o = eval x P) ∧
    finrank ℝ (Submodule.span ℝ (((layered d False).family (fun z => z ^ r) ∅).fields θ))
      ≤ d (Fin.last h) * (d 0 - 1 + r ^ (h - 1)).choose (d 0 - 1) ∧
    d (Fin.last h) * (d 0 - 1 + r ^ (h - 1)).choose (d 0 - 1)
      ≤ d (Fin.last h) * (d 0 + r ^ (h - 1)).choose (d 0) := by
  have hδ := layered_hδ hd r
  have hout : ∀ o : (layered d False).Output, (o : LayeredVertex d).1.val = h := fun o =>
    (layered.isOutput_iff hd hh _).mp o.2
  have hd0 := hd 0
  refine ⟨fun o => ⟨_, ?_, fun x => (eval_prePoly (layered.withoutBiases d) r θ x o).symm⟩,
    ?_, ?_⟩
  · have := isHomogeneous_prePoly (G := layered d False) r θ (δ := fun v => r ^ (v.1.val - 1))
      hδ o
    rwa [hout o] at this
  · have h1 := finrank_span_fields_le (layered.withoutBiases d) r hδ θ
    have h2 : ∀ o : (layered d False).Output,
        (Fintype.card (layered d False).Input + r ^ ((o : LayeredVertex d).1.val - 1) - 1).choose
          (r ^ ((o : LayeredVertex d).1.val - 1))
        = (d 0 - 1 + r ^ (h - 1)).choose (d 0 - 1) := fun o => by
      rw [hout o, card_input hd, show d 0 + r ^ (h - 1) - 1 = d 0 - 1 + r ^ (h - 1) by omega]
      exact (Nat.choose_symm_add).symm
    simp only [h2, Finset.sum_const, Finset.card_univ, card_output hd hh, smul_eq_mul] at h1
    exact h1
  · refine Nat.mul_le_mul_left _ ?_
    rw [Nat.choose_symm_add, Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (by omega)

end CountPoly

end Appendix

end ConservationLaws
