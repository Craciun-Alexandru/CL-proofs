/-
From the cleared form of exactness to exact pairs (sections/appendix/c-no-laws.tex, Subsection
`app-sec:laws`, paragraph "Exact functions", and Lemma `na-lem:lift`).

Lemma `na-lem:lift` provides exactness of `R = P₂ / P₁` in the cleared form `ExactCl`,
`P₁(u(x)) · F^x φ = P₂(u(x))` for all `x`. Where `P₁(u(x)) ≠ 0` this is `F^x φ = R(u(x))`, the
exactness of the paper. Near a parameter and an input with `u ≠ 0` and `P₁(u) ≠ 0` the function
`R` may be replaced by any function which agrees with `P₂ / P₁` away from `0` and the zeros of
`P₁`, for instance by a Laurent polynomial.

* `ExactCl.exactAt_of_generic`: `ExactCl` gives `ExactAt` with second component `0`, if every
  nonempty open set of parameters contains a parameter at which `u(x) P₁(u(x)) ≠ 0` for some
  input `x`.
* `ExactCl.exactAt`: for a neuron of a layer `ℓ ≥ 1` and an analytic nonconstant `σ`, and
  `P₁ ≠ 0`, this condition holds.
-/
import ConservationLaws.NonPoly.NegExp

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- **Exactness in cleared form gives an exact function.** Let `P₁(u(x)) F^x φ = P₂(u(x))` on a
nonempty open set of parameters and for all inputs, and let every nonempty open set of
parameters contain a parameter `θ` and an input `x` with `u(θ, x) ≠ 0` and `P₁(u(θ, x)) ≠ 0`.
If `P₁(z) A(z) = P₂(z)` for `z ≠ 0` with `P₁(z) ≠ 0`, then `A` is exact at `v`. -/
theorem ExactCl.exactAt_of_generic {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    {v : LayeredVertex d} {P₁ P₂ : ℝ[X]} (hex : ExactCl wb σ v P₁ P₂) {A : ℝ → ℝ}
    (hA : ∀ z, z ≠ 0 → P₁.eval z ≠ 0 → P₁.eval z * A z = P₂.eval z)
    (hgen : ∀ O : Set (layered d wb).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, ∃ x, pa σ θ x v ≠ 0 ∧ P₁.eval (pa σ θ x v) ≠ 0) :
    ExactAt wb σ v A (fun _ => 0) := by
  obtain ⟨O, hO, hOne, φ, hφ, hid⟩ := hex
  obtain ⟨θ₀, hθ₀, x₀, hu₀, hP₀⟩ := hgen O hO hOne
  have hc : Continuous (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) :=
    (contDiff_pa_prod (n := 0) hσ v).continuous
  set W := (O ×ˢ univ) ∩ ({q : (layered d wb).Param × ℝ | pa σ q.1 q.2 v ≠ 0}
    ∩ {q | P₁.eval (pa σ q.1 q.2 v) ≠ 0}) with hW
  have hWo : IsOpen W := (hO.prod isOpen_univ).inter
    ((isOpen_ne_fun hc continuous_const).inter
      (isOpen_ne_fun (P₁.continuous.comp hc) continuous_const))
  have hq₀ : (θ₀, x₀) ∈ W := ⟨⟨hθ₀, mem_univ _⟩, hu₀, hP₀⟩
  obtain ⟨U, J, hU, hJ, hθU, hxJ, hUJ⟩ := isOpen_prod_iff.mp hWo θ₀ x₀ hq₀
  have hUO : U ∩ O ⊆ O := inter_subset_right
  refine ⟨U ∩ O, hU.inter hO, ⟨θ₀, hθU, hθ₀⟩, J, hJ, ⟨x₀, hxJ⟩, φ, hφ.mono hUO,
    fun θ hθ x hx => ?_⟩
  have hq : (θ, x) ∈ W := hUJ ⟨hθ.1, hx⟩
  have h1 := hid θ hθ.2 x
  have h2 := hA _ hq.2.1 hq.2.2
  rw [mul_zero, add_zero]
  exact mul_left_cancel₀ hq.2.2 (h1.trans h2.symm)

/-- **Exactness in cleared form gives an exact function**, at a neuron of a layer `m + 1 ≥ 1` of
a network with scalar input, for `σ` analytic and not constant and `P₁ ≠ 0`. If `P₁(z) A(z) =
P₂(z)` for `z ≠ 0` with `P₁(z) ≠ 0`, then `A` is exact at the neuron. -/
theorem ExactCl.exactAt {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩))
    {P₁ P₂ : ℝ[X]} (hP₁ : P₁ ≠ 0) (hex : ExactCl wb σ ⟨⟨m + 1, hm⟩, j⟩ P₁ P₂) {A : ℝ → ℝ}
    (hA : ∀ z, z ≠ 0 → P₁.eval z ≠ 0 → P₁.eval z * A z = P₂.eval z) :
    ExactAt wb σ ⟨⟨m + 1, hm⟩, j⟩ A (fun _ => 0) := by
  refine hex.exactAt_of_generic hσ hA fun O hO hOne => ?_
  obtain ⟨θ, hθO, hθn⟩ := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm j
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  have hXP : X * P₁ ≠ 0 := mul_ne_zero X_ne_zero hP₁
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hXP
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ _ x).continuousAt) hθn
  rw [eval_mul, eval_X] at hx
  exact ⟨θ, hθO, x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

end NonPoly

end ConservationLaws
