/-
Feature systems: networks evaluated at truncated power series, built up one layer at a time.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, Proposition
`app-m-prop:main`.

Everything is polynomial. The parameter space is `ι → ℝ` for a finite index type `ι`. A function
of the parameter with values in `𝒜 = ℝ[δ]/(δ^N)` is represented by a polynomial in `δ` whose
coefficients are polynomials in the parameters, that is, by an element of
`(MvPolynomial ι ℝ)[X]`; only its coefficients with index `< N` are used.

A *feature system* `𝔞` of width `n` consists of the activations `a_{x,k}` (`k < n`) of the last
layer built so far, for every input `x`, together with the balances of the neurons below this
layer (`lower`) and, if the last layer is homogeneous, for each of its neurons the half
`ρ_k = ½ ‖W[k,:]‖²` of its balance which involves the incoming weights (`rho`).

* `𝔞.readout x = ∑_k w_k a_{x,k}` is the network with one linear output on top of `𝔞`, with the
  parameters `ι ⊕ Fin n`; its balances are `𝔞.readoutBal`.
* `𝔞.layer r m` is the feature system obtained by adding a homogeneous layer of width `m`:
  `a⁺_{x,i} = (∑_k v_{i,k} a_{x,k})^r`, with the parameters `ι ⊕ Fin m × Fin n`.
* `coeffFam N g` is the family of the coefficient fields `∇_θ (g_x)_j`, `j < N`.
* `𝔞.Complete r N` says that the rank of the coefficient fields of the readout is the number of
  parameters minus the number of balances at some parameter (hence at a generic one).
-/
import ConservationLaws.ForMathlib.PolyFieldEval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.MvPolynomial.Rename

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

/-- Functions of the parameter `θ ∈ ℝ^ι` with values in power series in `δ`: polynomials in `δ`
whose coefficients are polynomials in the parameters. -/
abbrev PS (ι : Type*) : Type _ := Polynomial (MvPolynomial ι ℝ)

/-- Change of the parameter index. -/
noncomputable def PS.lift {ι ι' : Type*} (e : ι → ι') (g : PS ι) : PS ι' :=
  Polynomial.map (rename e : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι' ℝ).toRingHom g

/-- The parameter with the index `i`, as a constant power series. -/
noncomputable def PS.var {ι : Type*} (i : ι) : PS ι := Polynomial.C (X i)

/-- **A feature system** of width `n` on the parameters `ι`, with inputs `𝒳`. -/
structure FeatSys (ι 𝒳 : Type*) (n : ℕ) where
  /-- the activations of the last layer -/
  a : 𝒳 → Fin n → PS ι
  /-- the index type of the neurons below the last layer which have a balance -/
  κ : Type
  [fintypeκ : Fintype κ]
  /-- the balances of the neurons below the last layer -/
  lower : κ → MvPolynomial ι ℝ
  /-- the index type of the neurons of the last layer which have a balance (all of them if the
  last layer is homogeneous, none otherwise) -/
  τ : Type
  [fintypeτ : Fintype τ]
  /-- the neuron of the last layer -/
  nb : τ → Fin n
  /-- the part `½ ‖W[k,:]‖²` of the balance which involves the incoming weights -/
  rho : τ → MvPolynomial ι ℝ

attribute [instance] FeatSys.fintypeκ FeatSys.fintypeτ

namespace FeatSys

variable {ι 𝒳 : Type*} {n : ℕ}

/-- **The network with one linear output** on top of a feature system:
`u_x = ∑_k w_k a_{x,k}`, with the parameters `ι ⊕ Fin n`. -/
noncomputable def readout (𝔞 : FeatSys ι 𝒳 n) (x : 𝒳) : PS (ι ⊕ Fin n) :=
  ∑ k, PS.var (Sum.inr k) * PS.lift Sum.inl (𝔞.a x k)

/-- The balances of the network `𝔞.readout`: those below the last layer, and
`ρ_k - (r/2) w_k²` for the neurons of the last layer. -/
noncomputable def readoutBal (𝔞 : FeatSys ι 𝒳 n) (r : ℕ) :
    𝔞.κ ⊕ 𝔞.τ → MvPolynomial (ι ⊕ Fin n) ℝ
  | Sum.inl ν => rename Sum.inl (𝔞.lower ν)
  | Sum.inr t => rename Sum.inl (𝔞.rho t) - C ((r : ℝ) / 2) * X (Sum.inr (𝔞.nb t)) ^ 2

/-- The pre-activations of a further layer of width `m`: `u_{x,i} = ∑_k v_{i,k} a_{x,k}`, with the
parameters `ι ⊕ Fin m × Fin n`. -/
noncomputable def pre (𝔞 : FeatSys ι 𝒳 n) (m : ℕ) (x : 𝒳) (i : Fin m) :
    PS (ι ⊕ Fin m × Fin n) :=
  ∑ k, PS.var (Sum.inr (i, k)) * PS.lift Sum.inl (𝔞.a x k)

/-- **Adding a homogeneous layer** of width `m` with the activation `z^r`. -/
noncomputable def layer (𝔞 : FeatSys ι 𝒳 n) (r m : ℕ) : FeatSys (ι ⊕ Fin m × Fin n) 𝒳 m where
  a x i := 𝔞.pre m x i ^ r
  κ := 𝔞.κ ⊕ 𝔞.τ
  lower
    | Sum.inl ν => rename Sum.inl (𝔞.lower ν)
    | Sum.inr t => rename Sum.inl (𝔞.rho t)
        - C ((r : ℝ) / 2) * ∑ i : Fin m, X (Sum.inr (i, 𝔞.nb t)) ^ 2
  τ := Fin m
  nb := id
  rho i := C (1 / 2 : ℝ) * ∑ k : Fin n, X (Sum.inr (i, k)) ^ 2

end FeatSys

/-! ### Coefficient fields -/

section coeff

variable {σ : Type*} [Fintype σ]

/-- The gradient of the coefficient of `δ^j`, as a polynomial vector field. -/
noncomputable def gradCoeff (g : PS σ) (j : ℕ) : σ → MvPolynomial σ ℝ :=
  fun i => pderiv i (g.coeff j)

/-- **The coefficient fields** `∇_θ (g_x)_j`, `j < N`, of a family of functions with values in
power series. -/
noncomputable def coeffFam {𝒳 : Type*} (N : ℕ) (g : 𝒳 → PS σ) :
    𝒳 × Fin N → (σ → ℝ) → (σ → ℝ) :=
  fun k => polyEval (gradCoeff (g k.1) k.2)

end coeff

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] {n : ℕ}

/-- **Completeness of the balances for the network with one linear output**
(Proposition `app-m-prop:main`, rank form): at some parameter the values of the Lie algebra of
the coefficient fields have dimension at least the number of parameters minus the number of
balances. -/
def Complete (𝔞 : FeatSys ι 𝒳 n) (N : ℕ) : Prop :=
  ∃ θ : ι ⊕ Fin n → ℝ,
    Fintype.card ι + n ≤ lieDim (coeffFam N 𝔞.readout) θ + Fintype.card 𝔞.κ + Fintype.card 𝔞.τ

end FeatSys

end Unified

end ConservationLaws
