/-
Lemma `an-dil` (dilation test) of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex):
the algebraic part.

`coeff_core` is the substitution `X = z/s` of the paper's proof, on coefficients: a formal relation
`∑_i C_i(s, Y) f_i(sY) = 0` whose coefficients `C_i` are power series in `s` with polynomial
coefficients of bounded degree in `Y` forces `C_i = 0`, if the `f_i` are independent over the
polynomials.

`coeff_module` removes the bound on the degree: the coefficients are constants, multiplied by
functions `e_k` which may be dependent over the polynomials in `g`. The paper says "choose a basis
of the span of the `e_k` over `ℂ(g)`"; here the module of relations over `ℝ[Y]` is saturated, so
the quotient is free (finitely generated and torsion-free over a principal ideal domain).
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

set_option linter.unusedSimpArgs false

namespace ConservationLaws

namespace Dilation

open Finset Polynomial

set_option linter.deprecated false in
theorem fs_sum_apply {α κ M : Type*} [AddCommMonoid M] (s : Finset κ) (f : κ → α →₀ M) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (Finsupp.applyAddHom x) f s

theorem sum_range_ite_swap {M : Type*} [AddCommMonoid M] (n N : ℕ) (F : ℕ → M) :
    ∑ j ∈ range (n + 1), (if j ≤ N then F j else 0)
      = ∑ j ∈ range (N + 1), (if j ≤ n then F j else 0) := by
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

/-- The substitution `X = z/s`, on coefficients. `a i j` is the `j`-th Taylor coefficient of
`f_i`, and `c i m l` the coefficient of `s^m Y^l` in `C_i`. -/
theorem coeff_core {q d : ℕ} (a : Fin q → ℕ → ℝ)
    (hind : ∀ P : Fin q → ℝ[X],
      (∀ N, ∑ i, ∑ j ∈ range (N + 1), (P i).coeff (N - j) * a i j = 0) → P = 0)
    (c : Fin q → ℕ → ℕ → ℝ) (hc : ∀ i m l, d < l → c i m l = 0)
    (H : ∀ n N, ∑ i, ∑ j ∈ range (n + 1),
      (if j ≤ N then c i (n - j) (N - j) * a i j else 0) = 0) :
    ∀ i m l, c i m l = 0 := by
  intro i₀ m₀ l₀
  by_cases hl : d < l₀
  · exact hc _ _ _ hl
  set t := m₀ + d - l₀ with ht
  let P : Fin q → ℝ[X] := fun i =>
    ∑ l ∈ range (d + 1), if d ≤ t + l then monomial l (c i (t + l - d) l) else 0
  have hcoef : ∀ i l, (P i).coeff l = if d ≤ t + l then c i (t + l - d) l else 0 := by
    intro i l
    simp only [P, finsetSum_coeff]
    by_cases hld : l ≤ d
    · rw [Finset.sum_eq_single l]
      · split_ifs <;> simp
      · intro b _ hb
        split_ifs <;> simp [coeff_monomial, hb]
      · intro h
        exact absurd (mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · rw [hc i _ l (by omega)]
        simp
      · intro b hb
        have hb' := mem_range.mp hb
        have hne : b ≠ l := by omega
        split_ifs <;> simp [coeff_monomial, hne]
  have hP : P = 0 := by
    apply hind
    intro N
    by_cases hN : d ≤ t + N
    · have h := H (t + N - d) N
      rw [← h]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_range_ite_swap]
      refine sum_congr rfl fun j hj => ?_
      have hjN := mem_range.mp hj
      rw [hcoef]
      by_cases hjn : j ≤ t + N - d
      · rw [ite_eq_left hjn, ite_eq_left (by omega)]
        have e : t + (N - j) - d = t + N - d - j := by omega
        rw [e]
      · rw [ite_eq_right hjn, ite_eq_right (by omega), zero_mul]
    · refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
      have hjN := mem_range.mp hj
      rw [hcoef, ite_eq_right (by omega), zero_mul]
  have h := hcoef i₀ l₀
  rw [hP, ite_eq_left (by omega)] at h
  have e : t + l₀ - d = m₀ := by omega
  rw [e] at h
  simpa using h.symm

variable {ι : Type*} {N q : ℕ}

/-- The relations among the `e_k` with coefficients polynomials in `g`, on the set `S`. -/
def rel (S : Set ι) (g : ι → ℝ) (e : Fin N → ι → ℝ) : Submodule ℝ[X] (Fin N → ℝ[X]) where
  carrier := {P | ∀ x ∈ S, ∑ k, (P k).eval (g x) * e k x = 0}
  add_mem' := by
    intro P Q hP hQ x hx
    simp only [Pi.add_apply, eval_add, add_mul, sum_add_distrib, hP x hx, hQ x hx, add_zero]
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro Q P hP x hx
    simp only [Pi.smul_apply, smul_eq_mul, eval_mul, mul_assoc, ← mul_sum, hP x hx, mul_zero]

theorem mem_rel {S : Set ι} {g : ι → ℝ} {e : Fin N → ι → ℝ} {P : Fin N → ℝ[X]} :
    P ∈ rel S g e ↔ ∀ x ∈ S, ∑ k, (P k).eval (g x) * e k x = 0 := Iff.rfl

/-- **The formal dilation test.** Let the `f_i` (with Taylor coefficients `a i j`) be independent
over the polynomials, and let multiplication by a nonzero polynomial in `g` be injective on the
combinations of the `e_k` with coefficients polynomials in `g` (`HQ`). If the formal series
`∑_{i,k} γ_{ik}(s) e_k(x) f_i(s g(x))` vanishes for all `x ∈ S`, then each coefficient
`∑_k γ_{ik,m} e_k` vanishes on `S`. -/
theorem coeff_module {S : Set ι} {g : ι → ℝ} {e : Fin N → ι → ℝ}
    (HQ : ∀ Q : ℝ[X], Q ≠ 0 → ∀ P : Fin N → ℝ[X],
      (∀ x ∈ S, Q.eval (g x) * ∑ k, (P k).eval (g x) * e k x = 0) →
      ∀ x ∈ S, ∑ k, (P k).eval (g x) * e k x = 0)
    (a : Fin q → ℕ → ℝ)
    (hind : ∀ P : Fin q → ℝ[X],
      (∀ N, ∑ i, ∑ j ∈ range (N + 1), (P i).coeff (N - j) * a i j = 0) → P = 0)
    (γ : Fin q → Fin N → ℕ → ℝ)
    (G : ∀ n, ∀ x ∈ S,
      ∑ i, ∑ j ∈ range (n + 1), ∑ k, γ i k (n - j) * a i j * g x ^ j * e k x = 0) :
    ∀ i m, ∀ x ∈ S, ∑ k, γ i k m * e k x = 0 := by
  classical
  set R := rel S g e with hR
  have : Module.IsTorsionFree ℝ[X] ((Fin N → ℝ[X]) ⧸ R) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun Q m h => ?_
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    right
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective R m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    rw [Submodule.Quotient.mk_eq_zero]
    refine HQ Q hQ P (fun x hx => ?_)
    have h' := h x hx
    simpa only [Pi.smul_apply, smul_eq_mul, eval_mul, mul_assoc, ← mul_sum] using h'
  obtain ⟨ρ, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℝ[X]) (M := (Fin N → ℝ[X]) ⧸ R)
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → ℝ[X]) →ₗ[ℝ[X]] (Fin ρ →₀ ℝ[X]), ∀ P, φ P = 0 ↔ P ∈ R := by
    refine ⟨b.repr.toLinearMap ∘ₗ R.mkQ, fun P => ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      EmbeddingLike.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let Γ : Fin q → ℕ → (Fin N → ℝ[X]) := fun i m k => C (γ i k m)
  obtain ⟨B, hB⟩ : ∃ B : Fin N → Fin ρ → ℝ[X], ∀ k r, B k r = φ (Pi.single k 1) r :=
    ⟨_, fun _ _ => rfl⟩
  have hΓ : ∀ i m r, φ (Γ i m) r = ∑ k, C (γ i k m) * B k r := by
    intro i m r
    have e1 : Γ i m = ∑ k, C (γ i k m) • (Pi.single k (1 : ℝ[X]) : Fin N → ℝ[X]) := by
      ext1 k'
      simp [Γ, Finset.sum_apply, Pi.single_apply]
    rw [e1, map_sum, fs_sum_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, hB]
  obtain ⟨d, hd⟩ : ∃ d, ∀ k r, (B k r).natDegree ≤ d :=
    ⟨_, fun k r => Finset.le_sup (f := fun kr : Fin N × Fin ρ => (B kr.1 kr.2).natDegree)
      (mem_univ (k, r))⟩
  have hzero : ∀ i m, φ (Γ i m) = 0 := by
    intro i m
    ext r l
    rw [zero_apply, coeff_zero]
    refine coeff_core (d := d) a hind (fun i m l => (φ (Γ i m) r).coeff l) ?_ ?_ i m l
    · intro i m l hl
      rw [hΓ, finsetSum_coeff]
      refine sum_eq_zero fun k _ => ?_
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      exact lt_of_le_of_lt (hd k r) hl
    · intro n N'
      have hV : (∑ i, ∑ j ∈ range (n + 1), (C (a i j) * X ^ j) • Γ i (n - j)) ∈ R := by
        rw [hR, mem_rel]
        intro x hx
        simp only [Γ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eval_finsetSum, eval_mul,
          eval_C, eval_pow, eval_X, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans (G n x hx)
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        ring
      have h0 := (hφ _).mpr hV
      have h1 := congrArg (fun v : Fin ρ →₀ ℝ[X] => (v r).coeff N') h0
      simp only [map_sum, map_smul, fs_sum_apply, smul_apply, smul_eq_mul,
        finsetSum_coeff, zero_apply, coeff_zero, mul_assoc, coeff_C_mul,
        coeff_X_pow_mul'] at h1
      refine Eq.trans ?_ h1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  intro i m x hx
  have h := (hφ _).mp (hzero i m)
  rw [hR, mem_rel] at h
  simpa [Γ] using h x hx

end Dilation

end ConservationLaws
