/-
The functions of `t` in the proof of Lemma `na-lem:single` (Appendix `sec:appendix-nolaw`,
sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`).

The claim of the proof (`NonPoly.iteratedDeriv_sub_mem_span`) puts all derivatives of certain
functions of `t > 0` into one finite-dimensional space. The functions which occur are
`(A + B t) t^a`: in part (a), `α t^{1/2} + β t^{-1/2}` (`a = -1/2`); in part (b),
`(A_e + t B_e) t^{(e-1)/2}`. This file shows:

* `NonPoly.iteratedDeriv_mul_rpow`: `∂_t^i ((A + B t) t^a) = A a^{(i)} t^{a-i} + B (a+1)^{(i)} t^{a+1-i}`
  for `t > 0`, with the falling factorials `a^{(i)} = a (a - 1) ⋯ (a - i + 1)`;
* `NonPoly.of_iteratedDeriv_mem_span` (**the function is a polynomial**): if all derivatives of
  `(A + B t) t^a` on a nonempty open subset of `(0, ∞)` are linear combinations of finitely many
  fixed functions, then `A = 0` or `a ∈ ℕ`, and `B = 0` or `a + 1 ∈ ℕ`; that is,
  `(A + B t) t^a` is a polynomial in `t`.

For `a = -1/2` this gives `A = B = 0` ("its derivatives span an infinite-dimensional space" in
part (a)); for `a = (e - 1)/2` it gives `A_e = B_e = 0` for even `e` and for odd `e ≤ -3`, and
`A_{-1} = 0` (part (b), where `B_{-1} = 0` is assumed).
-/
import ConservationLaws.ForMathlib.RpowIndep
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace NonPoly

open Set Filter Finset
open scoped Topology

/-- The falling factorial `a (a - 1) ⋯ (a - i + 1)`. -/
noncomputable def ffac (a : ℝ) (i : ℕ) : ℝ := ∏ j ∈ range i, (a - j)

theorem ffac_eq_zero_iff {a : ℝ} {i : ℕ} : ffac a i = 0 ↔ ∃ j < i, a = j := by
  simp [ffac, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- **The derivatives of `(A + B t) t^a`** for `t > 0`. -/
theorem iteratedDeriv_mul_rpow (A B a : ℝ) (i : ℕ) : ∀ t > 0,
    iteratedDeriv i (fun t : ℝ => (A + B * t) * t ^ a) t
      = A * ffac a i * t ^ (a - i) + B * ffac (a + 1) i * t ^ (a + 1 - i) := by
  induction i with
  | zero =>
    intro t ht
    simp only [iteratedDeriv_zero, ffac, prod_range_zero, Nat.cast_zero, sub_zero, mul_one]
    rw [Real.rpow_add_one ht.ne']
    ring
  | succ i ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv i (fun t : ℝ => (A + B * t) * t ^ a) =ᶠ[𝓝 t]
        fun s => A * ffac a i * s ^ (a - i) + B * ffac (a + 1) i * s ^ (a + 1 - i) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ih s hs
    rw [hev.deriv_eq]
    have h1 := (Real.hasDerivAt_rpow_const (p := a - i) (Or.inl ht.ne')).const_mul (A * ffac a i)
    have h2 := (Real.hasDerivAt_rpow_const (p := a + 1 - i) (Or.inl ht.ne')).const_mul
      (B * ffac (a + 1) i)
    have h3 : HasDerivAt (fun s => A * ffac a i * s ^ (a - i) + B * ffac (a + 1) i
        * s ^ (a + 1 - i)) _ t := h1.add h2
    rw [h3.deriv]
    have e1 : a - ((i + 1 : ℕ) : ℝ) = a - i - 1 := by push_cast; ring
    have e2 : a + 1 - ((i + 1 : ℕ) : ℝ) = a + 1 - i - 1 := by push_cast; ring
    rw [e1, e2]
    simp only [ffac, prod_range_succ]
    ring

/-- **`(A + B t) t^a` is a polynomial if its derivatives lie in a finite-dimensional space**:
if for every `i` the derivative `∂_t^i ((A + B t) t^a)` agrees on a nonempty open set
`U ⊆ (0, ∞)` with a linear combination of fixed functions `w_1, …, w_N`, then `A = 0` or `a ∈ ℕ`,
and `B = 0` or `a + 1 ∈ ℕ`. -/
theorem of_iteratedDeriv_mem_span {A B a : ℝ} {U : Set ℝ} (hU : IsOpen U) (hU0 : U ⊆ Ioi 0)
    (hne : U.Nonempty) {N : ℕ} (w : Fin N → ℝ → ℝ)
    (hw : ∀ i : ℕ, ∃ c : Fin N → ℝ, ∀ t ∈ U,
      iteratedDeriv i (fun t : ℝ => (A + B * t) * t ^ a) t = ∑ k, c k * w k t) :
    (A = 0 ∨ ∃ n : ℕ, a = n) ∧ (B = 0 ∨ ∃ n : ℕ, a + 1 = n) := by
  classical
  choose c hc using hw
  -- `N + 1` vectors in `ℝ^N` are dependent
  have hdep : ¬ LinearIndependent ℝ fun i : Fin (N + 1) => c i := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.mp hdep
  set lam : ℕ → ℝ := fun i => if h : i < N + 1 then g ⟨i, h⟩ else 0 with hlam
  -- the relation `∑ λ_i f^{(i)} = 0` on `U`
  have hrel : ∀ t ∈ U, ∑ i ∈ range (N + 1),
      lam i * (A * ffac a i * t ^ (a - i) + B * ffac (a + 1) i * t ^ (a + 1 - i)) = 0 := by
    intro t ht
    have e1 : ∀ i ∈ range (N + 1), lam i * (A * ffac a i * t ^ (a - i)
        + B * ffac (a + 1) i * t ^ (a + 1 - i)) = lam i * ∑ k, c i k * w k t := by
      intro i hi
      rw [← iteratedDeriv_mul_rpow A B a i t (hU0 ht), hc i t ht]
    rw [Finset.sum_congr rfl e1]
    have e2 : ∑ i ∈ range (N + 1), lam i * ∑ k, c i k * w k t
        = ∑ i : Fin (N + 1), g i * ∑ k, c i k * w k t := by
      rw [Finset.sum_range (fun i => lam i * ∑ k, c i k * w k t)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hlam, i.2, ↓reduceDIte, Fin.eta]
    rw [e2]
    have e3 : ∑ i : Fin (N + 1), g i * ∑ k, c i k * w k t
        = ∑ k, (∑ i : Fin (N + 1), g i * c i k) * w k t := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [e3]
    have e4 : ∀ k, ∑ i : Fin (N + 1), g i * c i k = 0 := by
      intro k
      have := congrFun hg k
      simpa using this
    simp [e4]
  -- the coefficients of the distinct powers `t^{a + 1 - j}`
  set C : ℕ → ℝ := fun j => (if j = 0 then 0 else lam (j - 1) * A * ffac a (j - 1))
    + lam j * B * ffac (a + 1) j with hC
  have hsum : ∀ t ∈ U, ∑ j ∈ range (N + 2), C j * t ^ (a + 1 - j) = 0 := by
    intro t ht
    rw [← hrel t ht]
    simp only [hC, add_mul, Finset.sum_add_distrib]
    have hS1 : ∑ j ∈ range (N + 2), (if j = 0 then 0 else lam (j - 1) * A * ffac a (j - 1))
        * t ^ (a + 1 - j) = ∑ i ∈ range (N + 1), lam i * A * ffac a i * t ^ (a - i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : a + 1 - ((i + 1 : ℕ) : ℝ) = a - i := by push_cast; ring
      rw [e]
    have hS2 : ∑ j ∈ range (N + 2), lam j * B * ffac (a + 1) j * t ^ (a + 1 - j)
        = ∑ i ∈ range (N + 1), lam i * B * ffac (a + 1) i * t ^ (a + 1 - i) := by
      rw [Finset.sum_range_succ]
      have hlamN : lam (N + 1) = 0 := by simp [hlam]
      simp [hlamN]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hC0 : ∀ j ∈ range (N + 2), C j = 0 :=
    Real.eq_zero_of_sum_mul_rpow_eq_zero (range (N + 2)) (fun j : ℕ => a + 1 - j) C
      (fun j _ k _ h => by exact_mod_cast (by linarith : (j : ℝ) = k)) hU hU0 hne hsum
  -- the largest index with `λ_i ≠ 0`
  have hex : ∃ i, i < N + 1 ∧ lam i ≠ 0 :=
    ⟨i₁, i₁.2, by simp only [hlam, i₁.2, ↓reduceDIte, Fin.eta]; exact hi₁⟩
  set i₀ := Nat.findGreatest (fun i => lam i ≠ 0) N with hi₀
  have hi₀ne : lam i₀ ≠ 0 := by
    obtain ⟨i, hi, hli⟩ := hex
    exact Nat.findGreatest_spec (P := fun i => lam i ≠ 0) (by omega) hli
  have hi₀le : i₀ ≤ N := Nat.findGreatest_le N
  have hi₀max : lam (i₀ + 1) = 0 := by
    by_cases h : i₀ + 1 ≤ N
    · by_contra hne'
      have := Nat.le_findGreatest (P := fun i => lam i ≠ 0) h hne'
      omega
    · simp [hlam]; omega
  have hA : A * ffac a i₀ = 0 := by
    have := hC0 (i₀ + 1) (by simp; omega)
    simp only [hC, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hi₀max, zero_mul,
      add_zero] at this
    have h' : lam i₀ * (A * ffac a i₀) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hi₀ne
  have hB : A = 0 → B * ffac (a + 1) i₀ = 0 := by
    intro hA0
    have := hC0 i₀ (by simp; omega)
    simp only [hC, hA0, mul_zero, zero_mul, ite_self, zero_add] at this
    have h' : lam i₀ * (B * ffac (a + 1) i₀) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hi₀ne
  by_cases hA0 : A = 0
  · refine ⟨Or.inl hA0, ?_⟩
    rcases mul_eq_zero.mp (hB hA0) with h | h
    · exact Or.inl h
    · obtain ⟨j, -, hj⟩ := ffac_eq_zero_iff.mp h
      exact Or.inr ⟨j, hj⟩
  · obtain ⟨j, -, hj⟩ := ffac_eq_zero_iff.mp ((mul_eq_zero.mp hA).resolve_left hA0)
    exact ⟨Or.inr ⟨j, hj⟩, Or.inr ⟨j + 1, by rw [hj]; push_cast; ring⟩⟩

end NonPoly

end ConservationLaws
