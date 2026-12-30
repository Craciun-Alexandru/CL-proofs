/-
Diagonal linear substitutions of variables and their action on partial derivatives
(blueprint `polynomial-heavy` §6.2: the change `U ↦ D = dU` and the relabelling of the parameters).

For an equivalence `π : σ ≃ τ` and nonzero scalars `γ : σ → k`, `diagSub π γ` is the
substitution `X i ↦ γ i • X (π i)`. It is injective, extends to the fraction fields
(`diagFrac`), and transports `∂_i` to `(γ i)⁻¹ ∂_{π i}` (`diagFrac_fracPderiv`).
-/
import ConservationLaws.ForMathlib.LaurentOption

set_option linter.unusedSectionVars false

namespace MvPolynomial

noncomputable section

variable {σ τ k : Type*} [Field k] (π : σ ≃ τ) (γ : σ → k)

/-- The diagonal substitution `X i ↦ γ i • X (π i)`. -/
def diagSub : MvPolynomial σ k →ₐ[k] MvPolynomial τ k :=
  aeval fun i => C (γ i) * X (π i)

@[simp] theorem diagSub_X (i : σ) : diagSub π γ (X i) = C (γ i) * X (π i) := by
  simp [diagSub]

@[simp] theorem diagSub_C (a : k) : diagSub π γ (C a) = C a := by
  simp [diagSub, algebraMap_eq]

variable {π γ}

theorem diagSub_leftInverse (hγ : ∀ i, γ i ≠ 0) :
    Function.LeftInverse (diagSub π.symm fun j => (γ (π.symm j))⁻¹) (diagSub π γ) := by
  intro p
  have : (diagSub π.symm fun j => (γ (π.symm j))⁻¹).comp (diagSub π γ) = AlgHom.id k _ := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.coe_comp, Function.comp_apply, diagSub_X, map_mul, diagSub_C, diagSub_X,
      Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hγ i), map_one, one_mul,
      AlgHom.coe_id, id_eq]
  exact congrArg (fun f : MvPolynomial σ k →ₐ[k] MvPolynomial σ k => f p) this

theorem diagSub_injective (hγ : ∀ i, γ i ≠ 0) : Function.Injective (diagSub π γ) :=
  (diagSub_leftInverse hγ).injective

theorem algebraMap_comp_diagSub_injective (hγ : ∀ i, γ i ≠ 0) :
    Function.Injective ((algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))).comp
      (diagSub π γ).toRingHom) :=
  (IsFractionRing.injective (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))).comp
    (diagSub_injective hγ)

/-- The extension of `diagSub` to the fraction fields. -/
def diagFrac (π : σ ≃ τ) (hγ : ∀ i, γ i ≠ 0) :
    FractionRing (MvPolynomial σ k) →+* FractionRing (MvPolynomial τ k) :=
  IsFractionRing.lift (algebraMap_comp_diagSub_injective (π := π) hγ)

@[simp] theorem diagFrac_algebraMap (hγ : ∀ i, γ i ≠ 0) (p : MvPolynomial σ k) :
    diagFrac π hγ (algebraMap _ (FractionRing (MvPolynomial σ k)) p) =
      algebraMap _ (FractionRing (MvPolynomial τ k)) (diagSub π γ p) :=
  IsFractionRing.lift_algebraMap _ p

theorem pderiv_diagSub (hγ : ∀ i, γ i ≠ 0) (i : σ) (p : MvPolynomial σ k) :
    diagSub π γ (pderiv i p) = C (γ i)⁻¹ * pderiv (π i) (diagSub π γ p) := by
  classical
  refine congrFun (eq_of_leibniz_along (diagSub π γ).toRingHom
    (D₁ := fun p => diagSub π γ (pderiv i p))
    (D₂ := fun p => C (γ i)⁻¹ * pderiv (π i) (diagSub π γ p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) p
  · intro p q; simp only [map_add]
  · intro p q; simp only [map_add, mul_add]
  · intro c; simp
  · intro c; simp
  · intro p q
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  · intro p q
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    ring
  · intro j
    by_cases h : j = i
    · subst h
      simp [← map_mul, inv_mul_cancel₀ (hγ j)]
    · have h' : π j ≠ π i := fun e => h (π.injective e)
      simp [h, h']

theorem diagFrac_fracPderiv (hγ : ∀ i, γ i ≠ 0) (i : σ) (R : FractionRing (MvPolynomial σ k)) :
    diagFrac π hγ (fracPderiv k i R) =
      algebraMap k _ (γ i)⁻¹ * fracPderiv k (π i) (diagFrac π hγ R) := by
  refine congrFun (IsFractionRing.eq_of_leibniz_along (A := MvPolynomial σ k) (diagFrac π hγ)
    (D₁ := fun R => diagFrac π hγ (fracPderiv k i R))
    (D₂ := fun R => algebraMap k _ (γ i)⁻¹ * fracPderiv k (π i) (diagFrac π hγ R)) ?_ ?_ ?_) R
  · intro x y
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  · intro x y
    simp only [map_mul, Derivation.leibniz, smul_eq_mul]
    ring
  · intro p
    simp only [fracPderiv_algebraMap, diagFrac_algebraMap, pderiv_diagSub hγ, map_mul]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)),
      algebraMap_eq]

theorem fracPderiv_diagFrac (hγ : ∀ i, γ i ≠ 0) (i : σ) (R : FractionRing (MvPolynomial σ k)) :
    fracPderiv k (π i) (diagFrac π hγ R) = γ i • diagFrac π hγ (fracPderiv k i R) := by
  rw [diagFrac_fracPderiv, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hγ i),
    map_one, one_mul]

/-- The transport `ω̃_{π i} = γ i • ω_i` of a closed form is closed. -/
theorem IsClosedForm.diagTransport [Fintype σ] [Fintype τ] (hγ : ∀ i, γ i ≠ 0)
    {ω : σ → FractionRing (MvPolynomial σ k)} (hω : IsClosedForm ω) :
    IsClosedForm (fun o : τ => γ (π.symm o) • diagFrac π hγ (ω (π.symm o))) := by
  intro o o'
  change fracPderiv k o (γ _ • _) = fracPderiv k o' (γ _ • _)
  rw [(fracPderiv k o).map_smul, (fracPderiv k o').map_smul]
  conv_lhs => rw [← π.apply_symm_apply o, fracPderiv_diagFrac]
  conv_rhs => rw [← π.apply_symm_apply o', fracPderiv_diagFrac]
  simp only [hω (π.symm o) (π.symm o')]
  rw [smul_comm]

end

end MvPolynomial
