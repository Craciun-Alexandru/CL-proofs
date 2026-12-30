/-
**Remark `app-rem:two-count` (1)** (sections/appendix/g-other.tex), first sentence: the
assumption that `σ` is not a polynomial cannot be dropped in Theorem `app-thm:two-count`. For
`σ = c (z - z₀)^n` the function `f_θ` is a polynomial of degree `n` in `x`, and for wide
networks `N(θ)` is larger than the span of the generators.

For a polynomial activation `σ = P` of degree `≤ n` and the two-layer network `(d_0, m, d_2)`
with or without biases, the derivative of `f^o_θ(x)` in a direction `ξ` is a polynomial of total
degree `≤ n` in `x`, which depends linearly on `ξ`. This gives a linear map from `ℝ^D` to
`d_2` copies of the polynomials of total degree `≤ n` in `d_0` variables, of dimension
`d_2 · binom(d_0 + n, n)`, whose kernel lies in `N(θ)`.

* `Kinks.finrank_param_le_poly`: `D ≤ dim N(θ) + d_2 · binom(d_0 + n, n)` at every `θ`.
* `Kinks.poly_kernel_ne_zetaSpan`: if `m (d_0 + d_2 - 1) > d_2 · binom(d_0 + n, n)`, then
  `dim N(θ) > m`, so `N(θ)` is not the span of the `m` generators, at every `θ`.
* `Kinks.monomial_kernel_ne_zetaSpan`: the same for `σ = c (z - z₀)^n`.

The second sentence of the remark (completeness of the laws for `n ≥ 2` near generic
parameters) is Theorem `app-m-thm:ext`: `layered.monomial_several_outputs_general` without
biases (with `d_0 ≥ 2`), `layered.monomial_bias` with biases. Without biases and with `d_0 = 1`
the balances are not complete for `m ≥ 2`: `layered.monomial_count` with `q = 0` gives
`K = D - S - d_2 (m - 1)` near a generic parameter, and `Kinks.oneInput_count` gives
`dim N(θ) ≥ m (d_2 + 1) - 2 d_2` at every parameter.
-/
import ConservationLaws.Kinks.OneInput
import ConservationLaws.NeuronLawDAG
import ConservationLaws.DagRank

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Kinks

open scoped Classical Gradient RealInnerProductSpace
open Finset Module TwoLayer Polynomial

variable {d : Fin 3 → ℕ} {wb : Prop}

/-- `ξ ↦ ⟨ẇ_k, x⟩ + ḃ_k` as a linear map to the polynomials in the inputs. -/
noncomputable def affL (k : Fin (d 1)) :
    (layered d wb).Param →ₗ[ℝ] MvPolynomial (layered d wb).Input ℝ :=
  ∑ i : (layered d wb).Input,
      (Graph.weightL (G := layered d wb) i.1 ⟨1, k⟩).toLinearMap.smulRight (MvPolynomial.X i)
    + (Graph.biasL (G := layered d wb) ⟨1, k⟩).toLinearMap.smulRight 1

theorem affL_apply (k : Fin (d 1)) (ξ : (layered d wb).Param) :
    affL k ξ = affPoly ξ k := by
  simp [affL, affPoly, MvPolynomial.smul_eq_C_mul]

/-- The derivative of `f^o_θ` in the direction `ξ`, as a polynomial in the inputs:
`∑_k (ȧ_{k,o} P(z_k) + a_{k,o} P'(z_k) (⟨ẇ_k, x⟩ + ḃ_k)) + ḃ_o`. -/
noncomputable def derivPoly (P : ℝ[X]) (θ : (layered d wb).Param) (o : Fin (d 2)) :
    (layered d wb).Param →ₗ[ℝ] MvPolynomial (layered d wb).Input ℝ :=
  ∑ k : Fin (d 1),
      ((Graph.weightL (G := layered d wb) ⟨1, k⟩ ⟨2, o⟩).toLinearMap.smulRight
          (Polynomial.aeval (affPoly θ k) P)
        + LinearMap.mulLeft ℝ (Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ •
            Polynomial.aeval (affPoly θ k) (derivative P)) ∘ₗ affL k)
    + (Graph.biasL (G := layered d wb) ⟨2, o⟩).toLinearMap.smulRight 1

theorem eval_derivPoly (P : ℝ[X]) (θ ξ : (layered d wb).Param)
    (o : Fin (d 2)) (x : (layered d wb).Input → ℝ) :
    MvPolynomial.eval x (derivPoly P θ o ξ) = (relOut θ ξ o).Phi (fun z => P.eval z) x := by
  simp only [derivPoly, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, affL_apply,
    ContinuousLinearMap.coe_coe, Graph.weightL_apply, Graph.biasL_apply, map_add, map_sum,
    MvPolynomial.smul_eval, map_mul, map_one, mul_one, Rel.Phi, Rel.term, relOut,
    eval_aeval_affPoly, eval_affPoly, Polynomial.deriv]

theorem totalDegree_derivPoly_le (P : ℝ[X]) {n : ℕ} (hP : P.natDegree ≤ n)
    (θ ξ : (layered d wb).Param) (o : Fin (d 2)) :
    (derivPoly P θ o ξ).totalDegree ≤ n := by
  have haff : ∀ k, (affPoly ξ k).totalDegree ≤ 1 := totalDegree_affPoly_le ξ
  have hQ : ∀ k, (Polynomial.aeval (affPoly θ k) P).totalDegree ≤ n := fun k =>
    (MvPolynomial.totalDegree_aeval_le (totalDegree_affPoly_le θ k) P).trans hP
  have hQ' : ∀ k, ((Polynomial.aeval (affPoly θ k) (derivative P)) * affPoly ξ k).totalDegree
      ≤ n := by
    intro k
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : derivative P = 0 := derivative_of_natDegree_zero (by omega)
      simp [this]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := MvPolynomial.totalDegree_aeval_le (totalDegree_affPoly_le θ k) (derivative P)
      have h2 := natDegree_derivative_le P
      have h3 := haff k
      omega
  simp only [derivPoly, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, affL_apply,
    ContinuousLinearMap.coe_coe, Graph.weightL_apply, Graph.biasL_apply]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_smul_le _ _).trans (hQ k)
    · rw [smul_mul_assoc]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans (hQ' k)
  · refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    simp

/-- The linear map `ξ ↦ (∂_ξ f^o_θ)_o` into `d_2` copies of the polynomials of total degree
`≤ n`. -/
noncomputable def derivMap (P : ℝ[X]) {n : ℕ} (hP : P.natDegree ≤ n)
    (θ : (layered d wb).Param) :
    (layered d wb).Param →ₗ[ℝ]
      (Fin (d 2) → MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ n) :=
  LinearMap.pi fun o => (derivPoly P θ o).codRestrict _ fun ξ =>
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (totalDegree_derivPoly_le P hP θ ξ o)

/-- **Remark `app-rem:two-count` (1), dimension bound.** For a polynomial activation `σ = P`
of degree `≤ n` and the two-layer network `(d_0, m, d_2)` with or without biases (any kink set
`K`), `D ≤ dim N(θ) + d_2 · binom(d_0 + n, n)` at every parameter `θ`. -/
theorem finrank_param_le_poly (hd : ∀ ℓ, 0 < d ℓ) {P : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (K : Set ℝ) (θ : (layered d wb).Param) :
    finrank ℝ (layered d wb).Param
      ≤ finrank ℝ (((layered d wb).family (fun z => P.eval z) K).kernel θ)
        + d 2 * (d 0 + n).choose n := by
  set Φ := derivMap P hP θ with hΦ
  have hker : LinearMap.ker Φ ≤ ((layered d wb).family (fun z => P.eval z) K).kernel θ := by
    intro ξ hξ
    refine mem_kernel_of_Phi hd (fun z _ => P.differentiableAt) fun x _ o => ?_
    have h1 := congrFun (LinearMap.mem_ker.mp hξ) o
    have h2 := congrArg (fun F : MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ n =>
      MvPolynomial.eval x (F : MvPolynomial (layered d wb).Input ℝ)) h1
    simp only [hΦ, derivMap, LinearMap.pi_apply, LinearMap.codRestrict_apply, Pi.zero_apply,
      Submodule.coe_zero, map_zero] at h2
    rw [← eval_derivPoly P θ ξ o x, h2]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := Submodule.finrank_mono hker
  have h3 : finrank ℝ (LinearMap.range Φ)
      ≤ finrank ℝ (Fin (d 2) → MvPolynomial.restrictTotalDegree (layered d wb).Input ℝ n) :=
    Submodule.finrank_le _
  rw [Module.finrank_pi_fintype, MvPolynomial.finrank_restrictTotalDegree, card_input hd] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  omega

/-- `D ≥ d_0 m + m d_2`, with or without biases (the edges). -/
theorem edges_le_finrank_param (d : Fin 3 → ℕ) (wb : Prop) :
    d 0 * d 1 + d 1 * d 2 ≤ finrank ℝ (layered d wb).Param := by
  have h := layered.finrank_param d
  rw [Fin.sum_univ_two] at h
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two] at h
  rw [Graph.finrank_param] at h ⊢
  have hb : Fintype.card (layered d False).Bias = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun v => v.2.1⟩
  have he : Fintype.card (layered d wb).Edge = Fintype.card (layered d False).Edge :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- **Remark `app-rem:two-count` (1).** For a polynomial activation `σ = P` of degree `≤ n`
and the two-layer network `(d_0, m, d_2)`, with or without biases, if
`m (d_0 + d_2 - 1) > d_2 · binom(d_0 + n, n)` (a wide network), then at every parameter `θ`
the kernel has dimension larger than `m`; in particular it is not the span of the `m`
generators `ζ_k(θ)` (for any `(p, q, r)`). -/
theorem poly_kernel_ne_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) {P : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n)
    (hm : d 2 * (d 0 + n).choose n < d 1 * (d 0 + d 2 - 1)) (K : Set ℝ)
    (θ : (layered d wb).Param) (p q r : ℝ) :
    d 1 < finrank ℝ (((layered d wb).family (fun z => P.eval z) K).kernel θ) ∧
      ((layered d wb).family (fun z => P.eval z) K).kernel θ ≠ layered.zetaSpan p q r θ := by
  have h1 := finrank_param_le_poly hd hP K θ
  have h2 := edges_le_finrank_param d wb
  have h0 := hd 0
  have h2' := hd 2
  have e : d 1 * (d 0 + d 2 - 1) + d 1 = d 0 * d 1 + d 1 * d 2 := by
    obtain ⟨a, ha⟩ : ∃ a, d 0 + d 2 = a + 2 := ⟨d 0 + d 2 - 2, by omega⟩
    rw [ha, show a + 2 - 1 = a + 1 by omega]
    nlinarith
  have hlt : d 1 < finrank ℝ (((layered d wb).family (fun z => P.eval z) K).kernel θ) := by
    omega
  refine ⟨hlt, fun h => ?_⟩
  rw [h] at hlt
  have := finrank_zetaSpan_le hd p q r θ
  omega

/-- **Remark `app-rem:two-count` (1) for `σ = c (z - z₀)^n`**: for a wide two-layer network
(`m (d_0 + d_2 - 1) > d_2 · binom(d_0 + n, n)`), with or without biases, `N(θ)` is larger than
the span of the generators `ζ_k(θ) = ζ(1, -z₀, n)` at every parameter. -/
theorem monomial_kernel_ne_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) (c z0 : ℝ) (n : ℕ)
    (hm : d 2 * (d 0 + n).choose n < d 1 * (d 0 + d 2 - 1)) (K : Set ℝ)
    (θ : (layered d wb).Param) :
    ((layered d wb).family (fun z => c * (z - z0) ^ n) K).kernel θ
      ≠ layered.zetaSpan 1 (-z0) n θ := by
  have hP : (C c * (X - C z0) ^ n).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_pow_le.trans ?_
    have := natDegree_X_sub_C_le (R := ℝ) z0
    nlinarith
  have e : (fun z : ℝ => c * (z - z0) ^ n) = fun z => (C c * (X - C z0) ^ n).eval z := by
    funext z; simp
  rw [e]
  exact (poly_kernel_ne_zetaSpan hd hP hm K θ 1 (-z0) n).2

end Kinks

end ConservationLaws
