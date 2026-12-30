/-
The tower `k(X_s, Z_a : s ∈ σ, a ∈ ρ) → k(Z)(X)`, compatible with the derivations `∂/∂X_s`
and with closed forms in the `X` directions.

Blueprint `polynomial-heavy`, §6.6 ("The old fields act on `K` with constant
field `k' := k(Z')`, and `FR` of the old model holds over `k'`").

* `towerPoly : k[σ ⊕ ρ] → k'[σ]` (`k' = k(ρ)`), `X (inl s) ↦ X s`, `X (inr a) ↦ C (Z_a)`,
  injective (`towerPoly_injective`);
* `towerHom : k(σ ⊕ ρ) →+* k'(σ)` its extension to the fraction fields;
* `towerHom_fracPderiv`: `towerHom (∂_{inl s} f) = ∂_s (towerHom f)`;
* `IsClosedForm.tower`: the `σ`-part of a closed form, pushed by `towerHom`, is closed over `k'`.
-/
import ConservationLaws.ForMathlib.ClosedForm
import ConservationLaws.ForMathlib.LaurentOption

set_option linter.unusedSectionVars false

namespace MvPolynomial

variable {σ ρ k : Type*} [Field k] [DecidableEq σ] [DecidableEq ρ]

local notation "k'" => FractionRing (MvPolynomial ρ k)

variable (σ ρ k) in
/-- `X (inl s) ↦ X s`, `X (inr a) ↦ C (Z_a)`. -/
noncomputable def towerPoly : MvPolynomial (σ ⊕ ρ) k →ₐ[k] MvPolynomial σ k' :=
  aeval (Sum.elim X fun a => C (algebraMap (MvPolynomial ρ k) k' (X a)))

@[simp] theorem towerPoly_X_inl (s : σ) : towerPoly σ ρ k (X (Sum.inl s)) = X s := by
  simp [towerPoly]

@[simp] theorem towerPoly_X_inr (a : ρ) :
    towerPoly σ ρ k (X (Sum.inr a)) = C (algebraMap (MvPolynomial ρ k) k' (X a)) := by
  simp [towerPoly]

theorem towerPoly_injective : Function.Injective (towerPoly σ ρ k) := by
  have e : (towerPoly σ ρ k : MvPolynomial (σ ⊕ ρ) k →+* MvPolynomial σ k') =
      (map (algebraMap (MvPolynomial ρ k) k')).comp
        (sumRingEquiv k σ ρ : MvPolynomial (σ ⊕ ρ) k →+* MvPolynomial σ (MvPolynomial ρ k)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.coe_coe, RingHom.comp_apply]
      simp [towerPoly, algebraMap_eq,
        IsScalarTower.algebraMap_apply k (MvPolynomial ρ k) k']
    · cases i with
      | inl s => simp [sumRingEquiv_X_inl]
      | inr a => simp [sumRingEquiv_X_inr]
  have hinj : Function.Injective ((map (algebraMap (MvPolynomial ρ k) k')).comp
      (sumRingEquiv k σ ρ : MvPolynomial (σ ⊕ ρ) k →+* MvPolynomial σ (MvPolynomial ρ k))) :=
    (map_injective _ (IsFractionRing.injective _ _)).comp (sumRingEquiv k σ ρ).injective
  rw [← e] at hinj
  exact hinj

variable (σ ρ k) in
/-- The tower map `k(σ ⊕ ρ) → k(ρ)(σ)`. -/
noncomputable def towerHom :
    FractionRing (MvPolynomial (σ ⊕ ρ) k) →+* FractionRing (MvPolynomial σ k') :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial σ k') (FractionRing (MvPolynomial σ k'))).comp
    (towerPoly σ ρ k : MvPolynomial (σ ⊕ ρ) k →+* MvPolynomial σ k'))
    ((IsFractionRing.injective _ _).comp towerPoly_injective)

@[simp] theorem towerHom_algebraMap (p : MvPolynomial (σ ⊕ ρ) k) :
    towerHom σ ρ k (algebraMap _ _ p) = algebraMap _ _ (towerPoly σ ρ k p) :=
  IsFractionRing.lift_algebraMap _ p

theorem towerPoly_pderiv (s : σ) (p : MvPolynomial (σ ⊕ ρ) k) :
    towerPoly σ ρ k (pderiv (Sum.inl s) p) = pderiv s (towerPoly σ ρ k p) := by
  have := MvPolynomial.eq_of_leibniz_along
    (towerPoly σ ρ k : MvPolynomial (σ ⊕ ρ) k →+* MvPolynomial σ k')
    (D₁ := fun p => towerPoly σ ρ k (pderiv (Sum.inl s) p))
    (D₂ := fun p => pderiv s (towerPoly σ ρ k p))
    (fun p q => by simp) (fun p q => by simp) (fun c => by simp) (fun c => by simp [towerPoly])
    (fun p q => by simp [Derivation.leibniz])
    (fun p q => by simp [Derivation.leibniz])
    (fun i => by
      cases i with
      | inl t => by_cases h : s = t <;> simp [pderiv_X, h]
      | inr a => simp [pderiv_X])
  exact congrFun this p

/-- **`∂/∂X_s` commutes with the tower map.** -/
theorem towerHom_fracPderiv (s : σ) (f : FractionRing (MvPolynomial (σ ⊕ ρ) k)) :
    towerHom σ ρ k (fracPderiv k (Sum.inl s) f) = fracPderiv k' s (towerHom σ ρ k f) := by
  have key := IsFractionRing.eq_of_leibniz_along (A := MvPolynomial (σ ⊕ ρ) k)
    (towerHom σ ρ k)
    (D₁ := fun f => towerHom σ ρ k (fracPderiv k (Sum.inl s) f))
    (D₂ := fun f => fracPderiv k' s (towerHom σ ρ k f))
    (fun x y => by simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul])
    (fun x y => by simp only [map_mul, Derivation.leibniz, smul_eq_mul])
    (fun a => by simp [towerPoly_pderiv])
  exact congrFun key f

/-- **The `σ`-part of a closed form is closed over `k(ρ)`.** -/
theorem IsClosedForm.tower [Fintype σ] [Fintype ρ]
    {ω : σ ⊕ ρ → FractionRing (MvPolynomial (σ ⊕ ρ) k)} (hω : IsClosedForm ω) :
    IsClosedForm fun s => towerHom σ ρ k (ω (Sum.inl s)) := by
  intro s t
  rw [← towerHom_fracPderiv, ← towerHom_fracPderiv, hω]

end MvPolynomial
