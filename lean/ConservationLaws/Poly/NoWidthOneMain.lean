/-
Lemma `pt-insert` and the case "No inner layer of width one" of Theorem `app-thm:analytic` for
polynomial activations without biases, without the hypothesis `IsoMotion`.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, Lemma `pt-insert`
and the paragraph "No inner layer of width one".

The motion step `layered.IsoMotion` holds for `d_1, …, d_{h-2} ≥ 2` (`layered.isoMotion`), so
the statements of `ConservationLaws.Poly.InsertLemma` and `ConservationLaws.Poly.NoWidthOne`
hold without it:

* `layered.ptInsert_main`: **Lemma `pt-insert`**;
* `layered.gradient_eq_zero_noWidthOne_main`: a `C¹` law on an open set has `∇H = 0`;
* `layered.noLaw_noWidthOne_main`: every `C¹` law on a connected open set is constant.
-/
import ConservationLaws.Poly.IsoMotion
import ConservationLaws.Poly.NoWidthOne

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped Classical RealInnerProductSpace Gradient

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- **Lemma `pt-insert`**. Let `d_0 = d_h = 1` and `d_1, …, d_{h-2} ≥ 2`. On an open set `O` let
`t_v`, `v` in the layers `2, …, h - 1`, be continuous functions which depend only on the numbers
`Λ_{i,j}`, `2 ≤ i ≤ h - 1`, and on `‖W_h‖²`, and let `β` be a function with
`∑_v t_v S_v(x) Δ(u_v(x)) = β` for all `x`. If `β = 0` or `p ≥ 1`, then all `t_v` vanish on
`O`. -/
theorem ptInsert_main (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (o : LayeredVertex d) (ho : o.1 = Fin.last h)
    {O : Set (layered d False).Param} (hO : IsOpen O)
    (t : LayeredVertex d → (layered d False).Param → ℝ) (β : (layered d False).Param → ℝ)
    (hsupp : ∀ v θ, t v θ ≠ 0 → 2 ≤ v.1.val ∧ v.1.val < h)
    (hcont : ∀ v, ContinuousOn (t v) O)
    (hdep : ∀ v, ∀ θ ∈ O, ∀ θ' ∈ O,
      (∀ u : UpperHidden d, Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ
        = Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ') → outSq θ o = outSq θ' o →
      t v θ = t v θ')
    (hsum : ∀ θ ∈ O, ∀ x, ∑ v, t v θ * (backSum (fun z => s.eval z) θ x o v
        * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v)) = β θ)
    (hβ : (∀ θ ∈ O, β θ = 0) ∨ 1 ≤ p) :
    ∀ v, ∀ θ ∈ O, t v θ = 0 :=
  ptInsert hpos hlast hr hp hsp hgap o ho (isoMotion hpos hd hr p ho) hO t β hsupp hcont hdep hsum
    hβ

/-- **No inner layer of width one** (proof of Theorem `app-thm:analytic` for polynomials without
biases): a `C¹` law `H` on an open set `U` of the network `(1, d_1, …, d_{h-1}, 1)` without
biases, with `h ≥ 2` and `d_1, …, d_{h-2} ≥ 2`, has `∇H = 0` on `U`. -/
theorem gradient_eq_zero_noWidthOne_main (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    {U : Set (layered d False).Param} (hU : IsOpen U) {H : (layered d False).Param → ℝ}
    (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ₁ : (layered d False).Param} (hθ₁ : θ₁ ∈ U) : ∇ H θ₁ = 0 :=
  gradient_eq_zero_noWidthOne hh d hfirst hlast hpos hd hr hp hsp hgap
    (fun _ ho => isoMotion hpos hd hr p ho) hU hH horth hθ₁

/-- **No inner layer of width one**, in the form about `C¹` laws: for the network
`(1, d_1, …, d_{h-1}, 1)` without biases with `h ≥ 2`, `d_1, …, d_{h-2} ≥ 2` and a polynomial
activation of degree `r ≥ 2` which is not a monomial, every `C¹` law on a connected open set is
constant. -/
theorem noLaw_noWidthOne_main (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    {U : Set (layered d False).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_noWidthOne hh d hfirst hlast hpos hd hr hp hsp hgap
    (fun _ ho => isoMotion hpos hd hr p ho) hU hconn hH horth hθ hθ'

end layered

end ConservationLaws
