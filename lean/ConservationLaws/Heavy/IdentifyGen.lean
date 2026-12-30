/-
Generic tools for the identification of a network with a C-model (blueprint `polynomial-heavy` §5.1,
last line).

* `coordEquiv g hg`: the coordinates `θ ↦ (θ (g j))_j` of the parameter space of a graph given by
  a bijection `g : J → Index`.
* `field_coord`: if the output `pre σ θ x o` is a polynomial `Q` in these coordinates, then the
  gradient field is, in these coordinates, the polynomial gradient `∇Q` (`coordEquiv_field`).
* `lieDim_restrict_infinite`: for fields `∇P(t)` polynomial in `t`, the family indexed by the
  values `t = τ i` (an infinite set of values) has the same Lie algebra as the family of
  coefficient fields (Lagrange interpolation, `PolyThin.lieSpan_of_infinite`, and
  `lieDim_atField_eq`). This is how the input `x` enters as `t = a x^n`.
-/
import ConservationLaws.Heavy.TFields
import ConservationLaws.Poly.Thin

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Identify

open MvPolynomial Finset Graph
open scoped Classical

section coord

variable {V : Type*} [Fintype V] {G : Graph V} {J : Type*} [Fintype J] [DecidableEq J]

/-- The coordinates `θ ↦ (θ (g j))_j` given by a bijection `g : J → Index`. -/
noncomputable def coordEquiv (g : J → G.Index) (hg : Function.Bijective g) :
    G.Param ≃L[ℝ] (J → ℝ) :=
  (EuclideanSpace.equiv G.Index ℝ).trans
    (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.ofBijective g hg)).toContinuousLinearEquiv

variable (g : J → G.Index) (hg : Function.Bijective g)

theorem coordEquiv_apply (θ : G.Param) (j : J) : coordEquiv g hg θ j = θ (g j) := rfl

/-- **The gradient in coordinates**: if `pre σ θ x o = Q(coords θ)` for all `θ`, then the field at
the index `g j` is `∂_j Q` at the coordinates. -/
theorem field_coord (σ : ℝ → ℝ) (x : G.Input → ℝ) (o : G.Output) (Q : MvPolynomial J ℝ)
    (hQ : ∀ θ, G.pre σ θ x o = eval (coordEquiv g hg θ) Q) (θ : G.Param) (j : J) :
    (G.family σ ∅).field θ x o (g j) = eval (coordEquiv g hg θ) (pderiv j Q) := by
  rw [Graph.field_apply]
  have e : (fun θ' : G.Param => G.pre σ θ' x o) = (fun y => eval y Q) ∘ coordEquiv g hg :=
    funext hQ
  rw [e, ((hasFDerivAt_eval Q (coordEquiv g hg θ)).comp θ
    (coordEquiv g hg).hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, evalFDeriv_apply, Finset.sum_eq_single j]
  · simp [coordEquiv_apply]
  · intro j' _ hj'
    have : g j' ≠ g j := fun h => hj' (hg.1 h)
    simp [coordEquiv_apply, this]
  · simp

/-- The field in coordinates is the polynomial gradient field. -/
theorem coordEquiv_field (σ : ℝ → ℝ) (x : G.Input → ℝ) (o : G.Output) (Q : MvPolynomial J ℝ)
    (hQ : ∀ θ, G.pre σ θ x o = eval (coordEquiv g hg θ) Q) (θ : G.Param) :
    coordEquiv g hg ((G.family σ ∅).field θ x o) =
      polyEval (fun j => pderiv j Q) (coordEquiv g hg θ) := by
  funext j
  rw [coordEquiv_apply, field_coord g hg σ x o Q hQ]
  rfl

end coord

section restrict

variable {σ : Type*} [Fintype σ]

/-- **Fields at infinitely many values of `t` versus coefficient fields.** -/
theorem lieDim_restrict_infinite (P : Polynomial (MvPolynomial σ ℝ)) {I : Type*} (τ : I → ℝ)
    (hS : (Set.range τ).Infinite) (x : σ → ℝ) :
    lieDim (fun i => polyEval (atField P (τ i))) x =
      lieDim (fun j : ℕ => polyEval (coefField P j)) x := by
  rw [← lieDim_atField_eq]
  have hP : ∀ t : ℝ, polyEval (atField P t) =
      ∑ k : Fin (P.natDegree + 1), t ^ (k : ℕ) • polyEval (coefField P k) := by
    intro t
    rw [Fin.sum_univ_eq_sum_range (fun k => t ^ k • polyEval (coefField P k)),
      ← polyEval_sum_C_mul]
    exact congrArg polyEval (funext (atField_eq_sum P t))
  have h1 : ∀ t : ℝ, LieSpan (fun i => polyEval (atField P (τ i))) (polyEval (atField P t)) :=
    PolyThin.lieSpan_of_infinite hP hS (by rintro _ ⟨i, rfl⟩; exact LieSpan.gen i)
  have h2 : ∀ i, LieSpan (fun t : ℝ => polyEval (atField P t)) (polyEval (atField P (τ i))) :=
    fun i => LieSpan.gen (τ i)
  exact le_antisymm (Submodule.finrank_mono (lieEval_mono h2 x))
    (Submodule.finrank_mono (lieEval_mono h1 x))

end restrict

end Identify

end Heavy

end ConservationLaws
