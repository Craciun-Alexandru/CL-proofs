/-
The pairing `⟨∇B, ∇f⟩` of the gradients of two polynomials, and its coefficientwise extension to
power series in `δ`. Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`.

For a polynomial `B` in the parameters, `f ↦ ⟨∇B, ∇f⟩` is a derivation of the polynomial ring
(`dotDer`); applied to every coefficient of a power series in `δ` it is a derivation of the ring of
power series (`dotPS`). The balances are first integrals of the coefficient fields exactly when
these derivations annihilate the coefficients of the activations.

We also record the derivative `evalFDeriv` of polynomial functions along a direction: sums,
products, powers, and the change of parameters `ι → ι ⊕ β`.
-/
import ConservationLaws.Unified.FeatSys
import Mathlib.RingTheory.Derivation.MapCoeffs

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

section dot

variable {σ : Type*} [Fintype σ]

/-- The pairing `⟨∇B, ∇f⟩ = ∑_i ∂_i B ∂_i f` of the gradients of two polynomials. -/
noncomputable def dot (B f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i, pderiv i B * pderiv i f

/-- `f ↦ ⟨∇B, ∇f⟩` as a derivation. -/
noncomputable def dotDer (B : MvPolynomial σ ℝ) :
    Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ) :=
  ∑ i, pderiv i B • pderiv i

theorem dotDer_apply (B f : MvPolynomial σ ℝ) : dotDer B f = dot B f := by
  simp [dotDer, dot]

theorem dot_comm (B f : MvPolynomial σ ℝ) : dot B f = dot f B := by
  simp only [dot, mul_comm]

@[simp] theorem dot_zero (B : MvPolynomial σ ℝ) : dot B 0 = 0 := by simp [dot]

@[simp] theorem zero_dot (f : MvPolynomial σ ℝ) : dot 0 f = 0 := by simp [dot]

theorem dot_add (B f g : MvPolynomial σ ℝ) : dot B (f + g) = dot B f + dot B g := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem add_dot (B B' f : MvPolynomial σ ℝ) : dot (B + B') f = dot B f + dot B' f := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem sub_dot (B B' f : MvPolynomial σ ℝ) : dot (B - B') f = dot B f - dot B' f := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_mul (B f g : MvPolynomial σ ℝ) : dot B (f * g) = dot B f * g + f * dot B g := by
  simp only [dot, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mul_dot (B B' f : MvPolynomial σ ℝ) : dot (B * B') f = B * dot B' f + B' * dot B f := by
  rw [dot_comm, dot_mul, dot_comm f, dot_comm f]; ring

theorem C_mul_dot (c : ℝ) (B f : MvPolynomial σ ℝ) : dot (C c * B) f = C c * dot B f := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem sum_dot {β : Type*} (s : Finset β) (B : β → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    dot (∑ b ∈ s, B b) f = ∑ b ∈ s, dot (B b) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_dot, ih]

theorem dot_X [DecidableEq σ] (B : MvPolynomial σ ℝ) (i : σ) : dot B (X i) = pderiv i B := by
  simp [dot, pderiv_X, Pi.single_apply]

theorem X_dot [DecidableEq σ] (i : σ) (f : MvPolynomial σ ℝ) : dot (X i) f = pderiv i f := by
  rw [dot_comm, dot_X]

end dot

/-! ### Variables of a disjoint union -/

section rename

variable {ι β : Type*}

theorem pderiv_inr_rename_inl (b : β) (p : MvPolynomial ι ℝ) :
    pderiv (Sum.inr b) (rename (Sum.inl : ι → ι ⊕ β) p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, pderiv_X]

theorem pderiv_inl_rename_inl (a : ι) (p : MvPolynomial ι ℝ) :
    pderiv (Sum.inl a) (rename (Sum.inl : ι → ι ⊕ β) p) = rename Sum.inl (pderiv a p) :=
  pderiv_rename Sum.inl_injective a p

variable [Fintype ι] [Fintype β]

theorem dot_rename_inl_right (B : MvPolynomial (ι ⊕ β) ℝ) (q : MvPolynomial ι ℝ) :
    dot B (rename Sum.inl q) = ∑ a, pderiv (Sum.inl a) B * rename Sum.inl (pderiv a q) := by
  simp [dot, Fintype.sum_sum_type, pderiv_inr_rename_inl, pderiv_inl_rename_inl]

/-- The pairing commutes with the change of parameters `ι → ι ⊕ β`. -/
theorem dot_rename_inl (p q : MvPolynomial ι ℝ) :
    dot (rename (Sum.inl : ι → ι ⊕ β) p) (rename Sum.inl q) = rename Sum.inl (dot p q) := by
  rw [dot_rename_inl_right]; simp [pderiv_inl_rename_inl, dot, map_sum]

/-- A polynomial in the new variables only pairs to zero with the old ones. -/
theorem dot_rename_inl_eq_zero (B : MvPolynomial (ι ⊕ β) ℝ) (hB : ∀ a, pderiv (Sum.inl a) B = 0)
    (q : MvPolynomial ι ℝ) : dot B (rename Sum.inl q) = 0 := by
  simp [dot_rename_inl_right, hB]

end rename

/-! ### The coefficientwise pairing on power series -/

section PS

variable {σ : Type*} [Fintype σ]

/-- `g ↦ ⟨∇B, ∇g⟩` applied to every coefficient of a power series in `δ`; a derivation. -/
noncomputable def dotPS (B : MvPolynomial σ ℝ) : Derivation ℝ (PS σ) (PS σ) :=
  PolynomialModule.equivPolynomialSelf.toLinearMap.compDer (dotDer B).mapCoeffs

@[simp] theorem coeff_dotPS (B : MvPolynomial σ ℝ) (g : PS σ) (j : ℕ) :
    (dotPS B g).coeff j = dot B (g.coeff j) := by
  rw [← dotDer_apply]; rfl

theorem dotPS_eq_zero_iff (B : MvPolynomial σ ℝ) (g : PS σ) :
    dotPS B g = 0 ↔ ∀ j, dot B (g.coeff j) = 0 := by
  refine ⟨fun h j => by rw [← coeff_dotPS, h]; rfl, fun h => ?_⟩
  ext j : 2; simpa using h j

theorem dotPS_mul (B : MvPolynomial σ ℝ) (g h : PS σ) :
    dotPS B (g * h) = dotPS B g * h + g * dotPS B h := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem dotPS_pow (B : MvPolynomial σ ℝ) (g : PS σ) (r : ℕ) :
    dotPS B (g ^ r) = (r : PS σ) * g ^ (r - 1) * dotPS B g := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, mul_assoc]

theorem dotPS_C (B p : MvPolynomial σ ℝ) : dotPS B (Polynomial.C p) = Polynomial.C (dot B p) := by
  ext j : 2; simp [Polynomial.coeff_C]; split_ifs <;> simp

theorem dotPS_var [DecidableEq σ] (B : MvPolynomial σ ℝ) (i : σ) :
    dotPS B (PS.var i) = Polynomial.C (pderiv i B) := by
  rw [PS.var, dotPS_C, dot_X]

theorem coeff_lift {ι ι' : Type*} (e : ι → ι') (g : PS ι) (j : ℕ) :
    (PS.lift e g).coeff j = rename e (g.coeff j) := by
  simp [PS.lift, Polynomial.coeff_map]

theorem dotPS_lift_inl {ι β : Type*} [Fintype ι] [Fintype β] (B : MvPolynomial ι ℝ) (g : PS ι) :
    dotPS (rename (Sum.inl : ι → ι ⊕ β) B) (PS.lift Sum.inl g) = PS.lift Sum.inl (dotPS B g) := by
  ext j : 2; simp [coeff_lift, dot_rename_inl]

theorem dotPS_lift_inl_eq_zero {ι β : Type*} [Fintype ι] [Fintype β] (B : MvPolynomial (ι ⊕ β) ℝ)
    (hB : ∀ a, pderiv (Sum.inl a) B = 0) (g : PS ι) : dotPS B (PS.lift Sum.inl g) = 0 := by
  ext j : 2; simp [coeff_lift, dot_rename_inl_eq_zero B hB]

end PS

/-! ### Derivatives of polynomial functions along a direction -/

section evalFDeriv

variable {σ : Type*} [Fintype σ]

theorem evalFDeriv_add (p q : MvPolynomial σ ℝ) (θ v : σ → ℝ) :
    evalFDeriv (p + q) θ v = evalFDeriv p θ v + evalFDeriv q θ v := by
  simp [evalFDeriv_apply, mul_add, Finset.sum_add_distrib]

theorem evalFDeriv_sub (p q : MvPolynomial σ ℝ) (θ v : σ → ℝ) :
    evalFDeriv (p - q) θ v = evalFDeriv p θ v - evalFDeriv q θ v := by
  simp [evalFDeriv_apply, mul_sub, Finset.sum_sub_distrib]

theorem evalFDeriv_sum {β : Type*} (s : Finset β) (p : β → MvPolynomial σ ℝ) (θ v : σ → ℝ) :
    evalFDeriv (∑ b ∈ s, p b) θ v = ∑ b ∈ s, evalFDeriv (p b) θ v := by
  simp only [evalFDeriv_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem evalFDeriv_mul (p q : MvPolynomial σ ℝ) (θ v : σ → ℝ) :
    evalFDeriv (p * q) θ v = evalFDeriv p θ v * eval θ q + eval θ p * evalFDeriv q θ v := by
  simp only [evalFDeriv_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem evalFDeriv_pow (p : MvPolynomial σ ℝ) (r : ℕ) (θ v : σ → ℝ) :
    evalFDeriv (p ^ r) θ v = r * eval θ p ^ (r - 1) * evalFDeriv p θ v := by
  simp only [evalFDeriv_apply, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul,
    map_pow, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

@[simp] theorem evalFDeriv_C (c : ℝ) (θ v : σ → ℝ) : evalFDeriv (C c) θ v = 0 := by
  simp [evalFDeriv_apply]

theorem evalFDeriv_C_mul (c : ℝ) (p : MvPolynomial σ ℝ) (θ v : σ → ℝ) :
    evalFDeriv (C c * p) θ v = c * evalFDeriv p θ v := by
  simp [evalFDeriv_mul]

@[simp] theorem evalFDeriv_X [DecidableEq σ] (i : σ) (θ v : σ → ℝ) :
    evalFDeriv (X i) θ v = v i := by
  simp [evalFDeriv_apply, pderiv_X, Pi.single_apply]

/-- The derivative of a polynomial in the old parameters, after the change of parameters
`ι → ι ⊕ β`. -/
theorem evalFDeriv_rename_inl {ι β : Type*} [Fintype ι] [Fintype β] (p : MvPolynomial ι ℝ)
    (θ : ι → ℝ) (V : β → ℝ) (v : ι → ℝ) (T : β → ℝ) :
    evalFDeriv (rename (Sum.inl : ι → ι ⊕ β) p) (Sum.elim θ V) (Sum.elim v T) =
      evalFDeriv p θ v := by
  simp [evalFDeriv_apply, Fintype.sum_sum_type, pderiv_inr_rename_inl, pderiv_inl_rename_inl,
    eval_rename]

theorem eval_rename_inl {ι β : Type*} (p : MvPolynomial ι ℝ) (θ : ι → ℝ) (V : β → ℝ) :
    eval (Sum.elim θ V) (rename (Sum.inl : ι → ι ⊕ β) p) = eval θ p := by
  simp [eval_rename]

end evalFDeriv

end Unified

end ConservationLaws
