/-
The C-models `M_h(m, d)` of the width induction and the statements (11), (12) in their three
forms.

Blueprint `polynomial-heavy`, §5.1 (the model) and §5.2 (statements);
paper `appendix/c2-analytic.tex`, Section `an-onepower`, (11) and (12).

**The model.** Depth `h ≥ 2`, `m` first neurons, second width `d₂`, input `t = a x^n`:

  `Z = off + Σᵢ Wᵢ (c + vᵢ^n t)`,  `f = F(Z; y)`,  `J := ∇_Z F(Z; y)`,  `T_t(L) := t J·L`.

The rest `F` is kept abstract (`Core.F : MvPolynomial (Fin d₂ ⊕ Q) ℝ`): for `h = 2` it is
`F = Z` (`d₂ = 1`), for `h ≥ 3` it is `H(σ(Z); y)` with `H` bias-free of depth `h − 2`; the
properties of `F` that the proofs need (FAST, NZ, `MIX`) enter as hypotheses of the later
theorems, not here. The parameters are indexed by `Idx m d₂ Q = Fin m ⊕ (Fin m × Fin d₂) ⊕ Q`:
the slopes `vᵢ`, the columns `Wᵢ`, and the "other" parameters `Q`, which contain `y` and, in the
column model, `U`. The offset `off : Fin d₂ → MvPolynomial Q ℝ` is `d U` in the column model
(`ColModel`, `Q = Fin d₂ ⊕ Y`) and `0` in the model without column (`noColCore`, `Q = Y`). This
shape is chosen so that WP-7 (`m = 1`) and WP-8 (`m → m + 1`, the new neuron and the rotated
column live in other index types) can both use it.

Everything is polynomial data over `ℝ`:
* `Core.subst G`: `G(Z(t); y)` as a polynomial in `t` over `ℝ[θ]`;
* `Core.field j`: the coefficient field of `t^j` of `X_t = ∇_θ f` (Euclidean metric);
* `Core.Tt k L`: `T_t(L) = t J(Z(t))·L` for `L ∈ k[θ]^{d₂}`, over any field `k ⊇ ℝ`;
  `Core.Tcoef k L j` its coefficient of `t^j`;
* the smooth fields are `polyEval (field j)`, and `mapField k (field j)` gives them over `k`.

**Statements** (§5.2, for the column model, `d > 0`): `Core.FR`, `ColModel.R11rat k`,
`R11loc`, `R11lift`, `R12rat k`, `R12loc`, `R12lift e` as `Prop`-valued definitions.
Changes of form with respect to the blueprint:
* the smooth closed 1-form `ψ` of `(11-loc)` is given by a local primitive `Φ` of class `C²`
  on a nonempty open set (TL produces exactly this, and RAT consumes it);
* the smooth function of `(12-loc)` is of class `C²` (as required by AFF-RAT); the conclusion
  is `l = 0` and `φ = 0` on the open set;
* the full-rank statements are `lieDim = card` at some real point (`(12-lift)`: at a point with
  `w ≠ 0`); `Core.FR.fieldFullRank` gives the algebraic full rank over every `k ⊇ ℝ`;
* the lift systems are written as translation lifts `LiftTL.transLift` on product spaces
  (`(11-lift)`: `ℝ^N × ℝ^{Option (Fin d₂)}`, `η_0 = none`; `(12-lift)`: base on
  `ℝ^{Option Idx}` with `w = none`, vertical `ℝ^{d₂}`), the form in which TL applies.

Not here: the identification of the class-C network `(1, d₁, d₂, …, 1)` with `M_h(d₁, 0)`
(it needs the tail `H ∘ σ` as a polynomial; left for WP-9).
-/
import ConservationLaws.ForMathlib.PolyFieldEval
import ConservationLaws.Lift.GaugeLift

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial

/-- The parameter index of `M_h(m, d)`: slopes `vᵢ`, columns `W_{i,a}`, other parameters `Q`. -/
abbrev Idx (m d₂ : ℕ) (Q : Type) : Type := Fin m ⊕ (Fin m × Fin d₂) ⊕ Q

variable {m d₂ : ℕ} {Q : Type}

/-- The index of the slope `vᵢ`. -/
def iv (i : Fin m) : Idx m d₂ Q := Sum.inl i

/-- The index of the column entry `W_{i,a}`. -/
def iW (i : Fin m) (a : Fin d₂) : Idx m d₂ Q := Sum.inr (Sum.inl (i, a))

/-- The index of another parameter `q`. -/
def iq (q : Q) : Idx m d₂ Q := Sum.inr (Sum.inr q)

/-- The polynomial data of `M_h(m, d)`: the exponent `n`, the constant `c` of `σ = a z^n + c`,
the offset `off` of the preactivation (`d U` or `0`) and the rest `F(Z; y)`. -/
structure Core (m d₂ : ℕ) (Q : Type) where
  n : ℕ
  c : ℝ
  off : Fin d₂ → MvPolynomial Q ℝ
  F : MvPolynomial (Fin d₂ ⊕ Q) ℝ

namespace Core

variable (M : Core m d₂ Q)

/-- The preactivation `Z_a(t) = off_a + Σᵢ W_{i,a} (c + vᵢ^n t)`, a polynomial in `t`. -/
noncomputable def Zt (a : Fin d₂) : Polynomial (MvPolynomial (Idx m d₂ Q) ℝ) :=
  Polynomial.C (rename iq (M.off a)) +
    ∑ i, Polynomial.C (X (iW i a)) *
      (Polynomial.C (C M.c) + Polynomial.C (X (iv i) ^ M.n) * Polynomial.X)

/-- `G(Z(t); y)` as a polynomial in `t` with coefficients in `ℝ[θ]`. -/
noncomputable def subst (G : MvPolynomial (Fin d₂ ⊕ Q) ℝ) :
    Polynomial (MvPolynomial (Idx m d₂ Q) ℝ) :=
  aeval (Sum.elim M.Zt fun q => Polynomial.C (X (iq q))) G

/-- The coefficient of `t^j` of the output `f = F(Z(t); y)`. -/
noncomputable def fCoef (j : ℕ) : MvPolynomial (Idx m d₂ Q) ℝ := (M.subst M.F).coeff j

/-- The coefficient field `X^{(j)}` of `X_t = ∇_θ f = Σ_j t^j X^{(j)}` (Euclidean metric). -/
noncomputable def field (j : ℕ) : Idx m d₂ Q → MvPolynomial (Idx m d₂ Q) ℝ :=
  fun i => pderiv i (M.fCoef j)

/-- `T_t(L) = t J(Z(t))·L` with `J = ∇_Z F`, for `L ∈ k[θ]^{d₂}`, over a field `k ⊇ ℝ`. -/
noncomputable def Tt (k : Type) [Field k] [Algebra ℝ k] (L : Fin d₂ → MvPolynomial (Idx m d₂ Q) k) :
    Polynomial (MvPolynomial (Idx m d₂ Q) k) :=
  Polynomial.X * ∑ a, Polynomial.map (MvPolynomial.map (algebraMap ℝ k))
    (M.subst (pderiv (Sum.inl a) M.F)) * Polynomial.C (L a)

/-- The coefficient of `t^j` of `T_t(L)`. -/
noncomputable def Tcoef (k : Type) [Field k] [Algebra ℝ k]
    (L : Fin d₂ → MvPolynomial (Idx m d₂ Q) k) (j : ℕ) : MvPolynomial (Idx m d₂ Q) k :=
  (M.Tt k L).coeff j

variable [Fintype Q]

/-- **`FR_h(m, d)`**: the fields `X_t` have full rank (at some real point). -/
def FR : Prop :=
  ∃ x : Idx m d₂ Q → ℝ, lieDim (fun j : ℕ => MvPolynomial.polyEval (M.field j)) x =
    Fintype.card (Idx m d₂ Q)

variable [DecidableEq Q]

/-- **FR→ALG** for the model: `FR` gives full rank over every field `k ⊇ ℝ`. -/
theorem FR.fieldFullRank {M : Core m d₂ Q} (h : M.FR) (k : Type) [Field k] [Algebra ℝ k] :
    FieldFullRank (fun j : ℕ => polyField (mapField k (M.field j))) := by
  obtain ⟨x, hx⟩ := h
  exact fieldFullRank_of_lieDim_eq hx k

end Core

/-- The model without column (`d = 0`): `Z = Σᵢ Wᵢ (c + vᵢ^n t)`; with `m = d₁` and the rest of
the network as `F`, this is the class-C network `(1, d₁, d₂, …, 1)`. -/
noncomputable def noColCore {Y : Type} (n : ℕ) (c : ℝ) (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ) : Core m d₂ Y where
  n := n
  c := c
  off := 0
  F := F

/-- The column model `M_h(m, d)`, `d > 0`: the other parameters are `U ∈ ℝ^{d₂}` and `y ∈ ℝ^Y`,
and `Z = d U + Σᵢ Wᵢ (c + vᵢ^n t)`. -/
structure ColModel (m d₂ : ℕ) (Y : Type) where
  n : ℕ
  c : ℝ
  d : ℝ
  F : MvPolynomial (Fin d₂ ⊕ Y) ℝ

namespace ColModel

variable {Y : Type} (M : ColModel m d₂ Y)

/-- The index of the column parameter `U_a`. -/
def iU (a : Fin d₂) : Idx m d₂ (Fin d₂ ⊕ Y) := iq (Sum.inl a)

/-- The index of the rest parameter `y`. -/
def iy (y : Y) : Idx m d₂ (Fin d₂ ⊕ Y) := iq (Sum.inr y)

/-- The polynomial data of the column model. -/
noncomputable def core : Core m d₂ (Fin d₂ ⊕ Y) where
  n := M.n
  c := M.c
  off := fun a => C M.d * X (Sum.inl a)
  F := rename (Sum.map id Sum.inr) M.F

/-- The vector `U` (as polynomials over `k`). -/
noncomputable def Uvec (k : Type) [CommSemiring k] : Fin d₂ → MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) k :=
  fun a => X (iU a)

/-- `l + α U`, the forcing vector of (11). -/
noncomputable def lin (k : Type) [CommSemiring k] (l : Fin d₂ → k) (α : k) :
    Fin d₂ → MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) k :=
  fun a => C (l a) + C α * X (iU a)

/-- `M = 4cU/d + e`, the multiplier vector of (12). -/
noncomputable def Mvec (k : Type) [Field k] [Algebra ℝ k] (e : Fin d₂ → k) :
    Fin d₂ → MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) k :=
  fun a => C (algebraMap ℝ k (4 * M.c / M.d)) * X (iU a) + C (e a)

local notation "𝔽" k => FractionRing (MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) k)

variable [Fintype Y]

/-- **`(11-rat)[k]`**: if `ω` is closed over `k(θ)` and `ω(X_t) = T_t(l + αU)` in `k(θ)[t]`,
then `l = 0` and `α = 0`. -/
def R11rat (k : Type) [Field k] [Algebra ℝ k] : Prop :=
  ∀ (ω : Idx m d₂ (Fin d₂ ⊕ Y) → 𝔽 k) (l : Fin d₂ → k) (α : k), IsClosedForm ω →
    (∀ j, ω ⬝ᵥ polyField (mapField k (M.core.field j)) =
      algebraMap _ (𝔽 k) (M.core.Tcoef k (lin k l α) j)) →
    l = 0 ∧ α = 0

/-- **`(11-loc)`**: the same for a local primitive `Φ` (class `C²`) on a nonempty open set,
over `ℝ`. -/
def R11loc : Prop :=
  ∀ (O : Set (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ)), IsOpen O → O.Nonempty →
    ∀ (Φ : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) → ℝ), ContDiffOn ℝ 2 Φ O →
    ∀ (l : Fin d₂ → ℝ) (α : ℝ),
      (∀ j, ∀ x ∈ O, fderiv ℝ Φ x (polyEval (M.core.field j) x) =
        eval x (M.core.Tcoef ℝ (lin ℝ l α) j)) →
      l = 0 ∧ α = 0

/-- The vertical part of the lift system of (11): `(T_t(e_a))_a` at `some a` (the
coordinates `η_a`) and `T_t(U)` at `none` (the coordinate `η_0`), coefficient of `t^j`. -/
noncomputable def lift11Vert (j : ℕ) (x : Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) : Option (Fin d₂) → ℝ :=
  fun o => match o with
    | some a => eval x (M.core.Tcoef ℝ (Pi.single a 1) j)
    | none => eval x (M.core.Tcoef ℝ (Uvec ℝ) j)

/-- **`(11-lift)`**: the lift system `X_t + Σ_j T_t(e_j) ∂_{η_j} + T_t(U) ∂_{η_0}` (a
translation lift on `ℝ^N × ℝ^{Option (Fin d₂)}`) has full rank `N + d₂ + 1`. -/
def R11lift : Prop :=
  ∃ p, lieDim (LiftTL.transLift (fun j : ℕ => polyEval (M.core.field j)) M.lift11Vert) p =
    Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + d₂ + 1

/-- **`(12-rat)[k]`** (`n = 2`): if `φ ∈ k(θ)` and `X_tφ + T_t(M)φ = T_t(l)`, `M = 4cU/d + e`,
then `l = 0` and `φ = 0`. -/
def R12rat (k : Type) [Field k] [Algebra ℝ k] : Prop :=
  ∀ (φ : 𝔽 k) (e l : Fin d₂ → k),
    (∀ j, fieldDeriv (polyField (mapField k (M.core.field j))) φ +
        algebraMap _ (𝔽 k) (M.core.Tcoef k (M.Mvec k e) j) * φ =
      algebraMap _ (𝔽 k) (M.core.Tcoef k (fun a => C (l a)) j)) →
    l = 0 ∧ φ = 0

/-- **`(12-loc)`** (`n = 2`): the same for a function `φ` of class `C²` on a nonempty open
set, over `ℝ`; the conclusion is `l = 0` and `φ = 0` on the set. -/
def R12loc : Prop :=
  ∀ (O : Set (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ)), IsOpen O → O.Nonempty →
    ∀ (φ : (Idx m d₂ (Fin d₂ ⊕ Y) → ℝ) → ℝ), ContDiffOn ℝ 2 φ O →
    ∀ (e l : Fin d₂ → ℝ),
      (∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (M.core.field j) x) +
          eval x (M.core.Tcoef ℝ (M.Mvec ℝ e) j) * φ x =
        eval x (M.core.Tcoef ℝ (fun a => C (l a)) j)) →
      l = 0 ∧ ∀ x ∈ O, φ x = 0

/-- The base of the lift system `Σ_e` of (12), on `ℝ^N × ℝ_w` (`w = none`):
`X_t + (w/2) T_t(M) ∂_w`, coefficient of `t^j`. -/
noncomputable def baseField (e : Fin d₂ → ℝ) (j : ℕ) :
    Option (Idx m d₂ (Fin d₂ ⊕ Y)) → MvPolynomial (Option (Idx m d₂ (Fin d₂ ⊕ Y))) ℝ :=
  fun o => match o with
    | none => C (1 / 2) * X none * rename some (M.core.Tcoef ℝ (M.Mvec ℝ e) j)
    | some i => rename some (M.core.field j i)

/-- The vertical part of `Σ_e`: `w² T_t(e_a)` at the coordinate `z_a`, coefficient of `t^j`. -/
noncomputable def sigmaVert (j : ℕ) (x : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) : Fin d₂ → ℝ :=
  fun a => eval x (X none ^ 2 * rename some (M.core.Tcoef ℝ (Pi.single a 1) j))

/-- **`(12-lift)[e]`** (`n = 2`): the system `Σ_e = X_t + (w/2) T_t(M) ∂_w + w² Σ_j T_t(e_j) ∂_{z_j}`
on `ℝ^N × ℝ_w × ℝ^{d₂}_z` (a translation lift in `z` over `baseField`) has full rank
`N + 1 + d₂` at a point with `w ≠ 0`. -/
def R12lift (e : Fin d₂ → ℝ) : Prop :=
  ∃ (x : Option (Idx m d₂ (Fin d₂ ⊕ Y)) → ℝ) (z : Fin d₂ → ℝ), x none ≠ 0 ∧
    lieDim (LiftTL.transLift (fun j : ℕ => polyEval (M.baseField e j)) M.sigmaVert) (x, z) =
      Fintype.card (Idx m d₂ (Fin d₂ ⊕ Y)) + 1 + d₂

end ColModel

end Model

end Heavy

end ConservationLaws
