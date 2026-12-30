/-
Orthogonal linear changes of variables on `k(X_s : s ∈ σ)`: chain rule, transport of closed
forms, of gradient fields and of their derivations.

Blueprint `polynomial-heavy`, §6.6 (setting: "Write `θ_new = (θ_old, v, Z')`"),
the algebraic counterpart of the rotation `rho` of §6.5 (`lieDim_eq_of_equiv` there).

For a matrix `R : Matrix τ σ k` with `Rᵀ R = 1` and `R Rᵀ = 1`:
* `linSub R : k[τ] →ₐ k[σ]`, `Y_t ↦ Σ_s R_{ts} X_s` (the substitution `y = R x`), an algebra
  equivalence `linEquiv` with inverse `linSub Rᵀ`, and `fracLin` on the fraction fields;
* chain rule `fracPderiv_fracLin`: `∂_s (Φ f) = Σ_t R_{ts} Φ(∂_t f)`;
* `pushForm`: a closed form `ω` on `k(σ)` gives the closed form `Φ⁻¹(R ω)` on `k(τ)`
  (`isClosedForm_pushForm`), with `pushForm ω ⬝ᵥ pushForm X = Φ⁻¹(ω ⬝ᵥ X)`;
* the push of a gradient is the gradient of the pulled-back function (`pushForm_fracGrad`), and
  `fieldDeriv` commutes with the push (`fieldDeriv_pushForm`).
-/
import ConservationLaws.ForMathlib.ClosedForm
import ConservationLaws.ForMathlib.LaurentOption
import ConservationLaws.ForMathlib.MvChain

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset Matrix

variable {σ τ k : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] [Field k]

/-- The linear substitution `Y_t ↦ Σ_s R_{ts} X_s`. -/
noncomputable def linSub (R : Matrix τ σ k) : MvPolynomial τ k →ₐ[k] MvPolynomial σ k :=
  aeval fun t => ∑ s, C (R t s) * X s

@[simp] theorem linSub_X (R : Matrix τ σ k) (t : τ) :
    linSub R (X t) = ∑ s, C (R t s) * X s := by
  simp [linSub]

theorem linSub_linSub (R : Matrix τ σ k) (S : Matrix σ τ k) (h : S * R = 1) :
    (linSub R).comp (linSub S) = AlgHom.id k (MvPolynomial σ k) := by
  ext s
  simp only [AlgHom.comp_apply, linSub_X, map_sum, map_mul, algHom_C, AlgHom.id_apply]
  simp only [algebraMap_eq, Finset.mul_sum, ← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  have : ∀ s', ∑ t, S s t * R t s' = if s = s' then 1 else 0 := by
    intro s'
    have := congrFun (congrFun h s) s'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  simp [this]

/-- `linSub R` as an algebra equivalence (`Rᵀ R = 1`, `R Rᵀ = 1`). -/
noncomputable def linEquiv (R : Matrix τ σ k) (h1 : Rᵀ * R = 1) (h2 : R * Rᵀ = 1) :
    MvPolynomial τ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (linSub R) (linSub Rᵀ) (linSub_linSub R Rᵀ h1)
    (by simpa using linSub_linSub Rᵀ R h2)

@[simp] theorem linEquiv_apply (R : Matrix τ σ k) (h1 : Rᵀ * R = 1) (h2 : R * Rᵀ = 1)
    (p : MvPolynomial τ k) : linEquiv R h1 h2 p = linSub R p := rfl

@[simp] theorem linEquiv_symm_apply (R : Matrix τ σ k) (h1 : Rᵀ * R = 1) (h2 : R * Rᵀ = 1)
    (p : MvPolynomial σ k) : (linEquiv R h1 h2).symm p = linSub Rᵀ p := rfl

/-- **Chain rule** for `linSub`. -/
theorem pderiv_linSub (R : Matrix τ σ k) (s : σ) (p : MvPolynomial τ k) :
    pderiv s (linSub R p) = ∑ t, C (R t s) * linSub R (pderiv t p) := by
  rw [linSub, pderiv_aeval]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [Pi.single_apply, mul_comm]

local notation "𝔽" σ => FractionRing (MvPolynomial σ k)

/-- The extension of an algebra equivalence of polynomial rings to the fraction fields. -/
noncomputable def fracLin (e : MvPolynomial τ k ≃ₐ[k] MvPolynomial σ k) : (𝔽 τ) ≃ₐ[k] (𝔽 σ) :=
  IsFractionRing.algEquivOfAlgEquiv e

@[simp] theorem fracLin_algebraMap (e : MvPolynomial τ k ≃ₐ[k] MvPolynomial σ k)
    (p : MvPolynomial τ k) :
    fracLin e (algebraMap _ (𝔽 τ) p) = algebraMap _ (𝔽 σ) (e p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap e p

theorem fracLin_symm (e : MvPolynomial τ k ≃ₐ[k] MvPolynomial σ k) :
    (fracLin e).symm = fracLin e.symm := rfl

/-- **Chain rule on the fraction fields**: if `e = linSub R`, then
`∂_s (Φ f) = Σ_t R_{ts} Φ(∂_t f)`. -/
theorem fracPderiv_fracLin (R : Matrix τ σ k) (e : MvPolynomial τ k ≃ₐ[k] MvPolynomial σ k)
    (he : ∀ p, e p = linSub R p) (s : σ) (f : 𝔽 τ) :
    fracPderiv k s (fracLin e f) = ∑ t, algebraMap k (𝔽 σ) (R t s) *
      fracLin e (fracPderiv k t f) := by
  have key := IsFractionRing.eq_of_leibniz_along (A := MvPolynomial τ k)
    ((fracLin e : (𝔽 τ) ≃ₐ[k] (𝔽 σ)) : (𝔽 τ) →+* (𝔽 σ))
    (D₁ := fun f => fracPderiv k s (fracLin e f))
    (D₂ := fun f => ∑ t, algebraMap k (𝔽 σ) (R t s) * fracLin e (fracPderiv k t f))
    (fun x y => by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, RingHom.coe_coe])
    (fun x y => by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingHom.coe_coe,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring)
    (fun a => by
      simp only [fracLin_algebraMap, fracPderiv_algebraMap, he, pderiv_linSub, map_sum,
        map_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← he]
      simp [IsScalarTower.algebraMap_apply k (MvPolynomial σ k) (𝔽 σ)])
  exact congrFun key f

variable (R : Matrix τ σ k) (h1 : Rᵀ * R = 1) (h2 : R * Rᵀ = 1)

/-- The push of a covector or vector field: `t ↦ Φ⁻¹(Σ_s R_{ts} ω_s)`. -/
noncomputable def pushForm (ω : σ → 𝔽 σ) : τ → 𝔽 τ := fun t =>
  (fracLin (linEquiv R h1 h2)).symm (∑ s, algebraMap k (𝔽 σ) (R t s) * ω s)

/-- The chain rule for `Φ⁻¹`. -/
theorem fracPderiv_fracLin_symm (t : τ) (f : 𝔽 σ) :
    fracPderiv k t ((fracLin (linEquiv R h1 h2)).symm f) =
      (fracLin (linEquiv R h1 h2)).symm (∑ s, algebraMap k (𝔽 σ) (R t s) * fracPderiv k s f) := by
  rw [fracLin_symm, fracPderiv_fracLin Rᵀ (linEquiv R h1 h2).symm (fun p => rfl) t f]
  rw [← fracLin_symm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.transpose_apply]

theorem pushForm_dotProduct (ω X : σ → 𝔽 σ) :
    pushForm R h1 h2 ω ⬝ᵥ pushForm R h1 h2 X =
      (fracLin (linEquiv R h1 h2)).symm (ω ⬝ᵥ X) := by
  have hδ : ∀ s s', ∑ t, R t s * R t s' = if s = s' then 1 else 0 := by
    intro s s'
    have := congrFun (congrFun h1 s) s'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.transpose_apply] using this
  simp only [pushForm, dotProduct, ← map_mul, ← map_sum]
  congr 1
  have e : ∀ t, (∑ s, algebraMap k (𝔽 σ) (R t s) * ω s) *
      (∑ s', algebraMap k (𝔽 σ) (R t s') * X s') =
      ∑ s, ∑ s', algebraMap k (𝔽 σ) (R t s * R t s') * (ω s * X s') := by
    intro t
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul]; ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, hδ]
  simp

/-- **The push of a closed form is closed.** -/
theorem isClosedForm_pushForm {ω : σ → 𝔽 σ} (hω : IsClosedForm ω) :
    IsClosedForm (pushForm R h1 h2 ω) := by
  intro t t'
  simp only [pushForm, fracPderiv_fracLin_symm, Derivation.leibniz, map_sum, smul_eq_mul,
    Derivation.map_algebraMap, mul_zero, add_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [hω s s', mul_left_comm (algebraMap k (𝔽 σ) (R t' s))]

/-- The push of the gradient of `g` is the gradient of `Φ⁻¹ g`. -/
theorem pushForm_fracGrad (g : 𝔽 σ) :
    pushForm R h1 h2 (fracGrad g) = fracGrad ((fracLin (linEquiv R h1 h2)).symm g) := by
  funext t
  simp [pushForm, fracPderiv_fracLin_symm]

/-- `fieldDeriv` commutes with the push. -/
theorem fieldDeriv_pushForm (X : σ → 𝔽 σ) (φ : 𝔽 σ) :
    fieldDeriv (pushForm R h1 h2 X) ((fracLin (linEquiv R h1 h2)).symm φ) =
      (fracLin (linEquiv R h1 h2)).symm (fieldDeriv X φ) := by
  rw [← fracGrad_dotProduct, ← pushForm_fracGrad, dotProduct_comm, pushForm_dotProduct,
    dotProduct_comm, fracGrad_dotProduct]

end Heavy

end ConservationLaws
