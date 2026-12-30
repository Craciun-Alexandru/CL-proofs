/-
Moving a closed rational form to a smaller set of variables over a bigger constant field.

For an equivalence `π : σ ≃ τ ⊕ ρ` of the variables, the substitution
`towerEquivPoly π : k[σ] → k(ρ)[τ]` (`X l ↦ X t` if `π l = inl t`, `X l ↦ C (Z_r)` if
`π l = inr r`) and its extension `towerEquivHom π : k(σ) → k(ρ)(τ)` to the fraction fields.
If `ω` is a closed form over `k(σ)` and `ω(X) = R` for a polynomial field `X` whose components
in the directions `π.symm (inr r)` vanish, then the `τ`-part of the transported form is closed
over `k(ρ)` and satisfies the transported identity (`IsClosedForm.towerEquiv`).

This composes the relabelling `DiagSub.lean` (with all scalars `1`) with the tower
`FracTower.lean`. Blueprint `polynomial-heavy` §4.5 (L(G), the constant field `k = ℝ(W_o)`).
-/
import ConservationLaws.ForMathlib.FracTower
import ConservationLaws.ForMathlib.DiagSub

set_option linter.unusedSectionVars false

namespace MvPolynomial

open Finset

noncomputable section

variable {σ τ ρ k : Type*} [Field k] [Fintype σ] [Fintype τ] [Fintype ρ] [DecidableEq σ]
  [DecidableEq τ] [DecidableEq ρ] (π : σ ≃ τ ⊕ ρ)

local notation "k'" => FractionRing (MvPolynomial ρ k)

/-- The substitution `X l ↦ X t` (`π l = inl t`), `X l ↦ C (Z_r)` (`π l = inr r`). -/
def towerEquivPoly : MvPolynomial σ k →ₐ[k] MvPolynomial τ k' :=
  (towerPoly τ ρ k).comp (diagSub π fun _ => (1 : k))

theorem towerEquivPoly_X (l : σ) :
    towerEquivPoly π (X l : MvPolynomial σ k) = towerPoly τ ρ k (X (π l)) := by
  simp [towerEquivPoly]

theorem towerEquivPoly_X_symm_inl (t : τ) :
    towerEquivPoly π (X (π.symm (Sum.inl t)) : MvPolynomial σ k) = X t := by
  rw [towerEquivPoly_X, Equiv.apply_symm_apply, towerPoly_X_inl]

theorem towerEquivPoly_X_symm_inr (r : ρ) :
    towerEquivPoly π (X (π.symm (Sum.inr r)) : MvPolynomial σ k) =
      C (algebraMap (MvPolynomial ρ k) k' (X r)) := by
  rw [towerEquivPoly_X, Equiv.apply_symm_apply, towerPoly_X_inr]

/-- The scalars of the relabelling (all `1`). -/
theorem towerEquiv_one_ne_zero : ∀ _ : σ, (fun _ => (1 : k)) ‹σ› ≠ 0 := fun _ => one_ne_zero

/-- The extension of `towerEquivPoly π` to the fraction fields. -/
def towerEquivHom : FractionRing (MvPolynomial σ k) →+* FractionRing (MvPolynomial τ k') :=
  (towerHom τ ρ k).comp (diagFrac π (γ := fun _ => (1 : k)) towerEquiv_one_ne_zero)

theorem towerEquivHom_algebraMap (p : MvPolynomial σ k) :
    towerEquivHom π (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) p) =
      algebraMap _ _ (towerEquivPoly π p) := by
  simp [towerEquivHom, towerEquivPoly]

/-- **Transport of a closed form along `π` and the tower** (blueprint `polynomial-heavy` §4.5). -/
theorem IsClosedForm.towerEquiv {ω : σ → FractionRing (MvPolynomial σ k)} (hω : IsClosedForm ω)
    {Xf : σ → MvPolynomial σ k} {R : MvPolynomial σ k}
    (h0 : ∀ r, Xf (π.symm (Sum.inr r)) = 0)
    (hid : ω ⬝ᵥ polyField Xf = algebraMap _ _ R) :
    IsClosedForm (fun t => towerEquivHom π (ω (π.symm (Sum.inl t)))) ∧
      (fun t => towerEquivHom π (ω (π.symm (Sum.inl t)))) ⬝ᵥ
          polyField (fun t => towerEquivPoly π (Xf (π.symm (Sum.inl t)))) =
        algebraMap _ _ (towerEquivPoly π R) := by
  constructor
  · have h1 := IsClosedForm.diagTransport (π := π) (γ := fun _ => (1 : k)) towerEquiv_one_ne_zero hω
    have h2 := IsClosedForm.tower h1
    simpa only [one_smul, towerEquivHom, RingHom.comp_apply] using h2
  · have e := congrArg (towerEquivHom π) hid
    rw [towerEquivHom_algebraMap] at e
    rw [← e, dotProduct, dotProduct, map_sum, ← π.symm.sum_comp, Fintype.sum_sum_type]
    simp only [polyField_apply, map_mul, towerEquivHom_algebraMap, h0, map_zero, mul_zero,
      sum_const_zero, add_zero]

end

end MvPolynomial
