/-
The dimension of the space of polynomials of total degree at most `p` in finitely many variables,
and the total degree of `q(L)` for a polynomial `q` in one variable and `L` of total degree `≤ 1`.

* `MvPolynomial.card_degreeLE`: there are `(n + p).choose p` monomials of total degree `≤ p` in
  `n` variables (by the bijection with the exponent vectors of total degree exactly `p` in
  `n + 1` variables, `Finset.card_finsuppAntidiag_nat_eq_choose`).
* `MvPolynomial.finrank_restrictTotalDegree`: `dim restrictTotalDegree σ R p = (|σ| + p).choose p`.
* `MvPolynomial.totalDegree_aeval_le`: `totalDegree (q(L)) ≤ deg q` if `totalDegree L ≤ 1`.
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Option
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace MvPolynomial

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The exponent vectors of total degree `≤ p` in the variables `σ` are in bijection with the
exponent vectors of total degree `p` in the variables `Option σ` (homogenization). -/
noncomputable def degreeLEEquiv (p : ℕ) :
    {n : σ →₀ ℕ // (n.sum fun _ e => e) ≤ p} ≃
      ((Finset.univ : Finset (Option σ)).finsuppAntidiag p) where
  toFun n := ⟨n.1.optionElim (p - n.1.sum fun _ e => e), by
    classical
    rw [mem_finsuppAntidiag]
    refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
    rw [Fintype.sum_option]
    simp only [Finsupp.optionElim_apply_eq_elim, Option.elim_none, Option.elim_some]
    have := n.2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this ⊢
    omega⟩
  invFun m := ⟨m.1.some, by
    classical
    have h := (mem_finsuppAntidiag.mp m.2).1
    rw [Fintype.sum_option] at h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.some_apply]
    omega⟩
  left_inv n := by
    ext1
    simp
  right_inv m := by
    classical
    ext1
    have h := (mem_finsuppAntidiag.mp m.2).1
    rw [Fintype.sum_option] at h
    have hnone : m.1 none = p - m.1.some.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.some_apply]
      omega
    simp only
    rw [← hnone, Finsupp.optionElim_some]

/-- **The number of monomials of total degree `≤ p`** in `|σ|` variables is
`(|σ| + p).choose p`. -/
theorem card_degreeLE (p : ℕ) :
    Nat.card {n : σ →₀ ℕ // (n.sum fun _ e => e) ≤ p} = (Fintype.card σ + p).choose p := by
  classical
  rw [Nat.card_congr (degreeLEEquiv p), Nat.card_eq_fintype_card, Fintype.card_coe,
    card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option]
  congr 1
  omega

variable (σ) (R : Type*) [CommRing R] [Nontrivial R]

/-- **The dimension of the space of polynomials of total degree `≤ p`** in `|σ|` variables is
`(|σ| + p).choose p`. -/
theorem finrank_restrictTotalDegree (p : ℕ) :
    Module.finrank R (restrictTotalDegree σ R p) = (Fintype.card σ + p).choose p := by
  exact (Module.finrank_eq_nat_card_basis
    (basisRestrictSupport R {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ p})).trans (card_degreeLE p)

instance (p : ℕ) : Module.Finite R (restrictTotalDegree σ R p) := by
  classical
  have : Finite {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ p} :=
    Nat.finite_of_card_ne_zero (by
      rw [show Nat.card {n : σ →₀ ℕ | (n.sum fun _ e => e) ≤ p}
          = Nat.card {n : σ →₀ ℕ // (n.sum fun _ e => e) ≤ p} from rfl, card_degreeLE p]
      exact (Nat.choose_pos (by omega)).ne')
  exact Module.Finite.of_basis (basisRestrictSupport R _)

variable {σ R}

omit [Fintype σ] [DecidableEq σ] [Nontrivial R] in
/-- **The total degree of `q(L)`** is at most `deg q` if `L` has total degree at most `1`. -/
theorem totalDegree_aeval_le {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (q : Polynomial R) :
    (Polynomial.aeval L q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun j hj => ?_
  have hj' : j ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ _).trans ?_)
  calc j * L.totalDegree ≤ j * 1 := Nat.mul_le_mul_left _ hL
    _ ≤ q.natDegree := by omega

end MvPolynomial
