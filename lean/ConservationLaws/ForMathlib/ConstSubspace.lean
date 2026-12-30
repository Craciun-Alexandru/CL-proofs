/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.ForMathlib.RatDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspaces closed under derivations are spanned by constant vectors (Lemma CONSTSUB)

blueprint `polynomial-b2` §3, Lemma CONSTSUB. Let `K` be a field and `D_j : K → K` maps
with `D_j 0 = 0` and `D_j 1 = 0` (for instance derivations). If a subspace `S ⊆ K^m` is closed
under all `D_j` applied componentwise, then `S` is spanned by its vectors all of whose entries are
`D`-constants (`Submodule.eq_span_const`).

The proof is the reduced-row-echelon argument in the form of an induction on the dimension: a
nonzero vector of `S` of minimal support, normalized to have an entry `1`, is constant (its
derivatives lie in `S` and have smaller support), and the vectors of `S` vanishing at that entry
form a smaller closed subspace.

Applied to `𝕃 = FractionRing (MvPolynomial (ιv ⊕ ιy) k)` and the partial derivatives
`MvPolynomial.fracPderiv k (Sum.inl j)` (`eq_span_vConst`): a subspace closed under the
`∂/∂v_j` is spanned by its vectors with entries constant in `v`; hence a covector with entries
constant in `v` which kills those vectors kills `S` (`dual_eq_zero_of_vConst`).
-/

open Module

namespace Submodule

variable {K : Type*} [Field K] {m : Type*} [Fintype m] {J : Type*}

/-- The vectors of `S` all of whose entries are `D`-constants. -/
def constVecs (D : J → K → K) (S : Submodule K (m → K)) : Set (m → K) :=
  {x | x ∈ S ∧ ∀ j c, D j (x c) = 0}

open Classical in
/-- The support of a vector, as a finset. -/
noncomputable def vsupp (x : m → K) : Finset m := Finset.univ.filter fun c => x c ≠ 0

theorem card_vsupp_derive_lt (D : J → K → K) (h0 : ∀ j, D j 0 = 0) (h1 : ∀ j, D j 1 = 0)
    (x : m → K) {c₀ : m} (hc₀ : x c₀ = 1) (j : J) :
    (vsupp fun c => D j (x c)).card < (vsupp x).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.mpr ⟨c₀, ?_, ?_⟩
  · simp only [vsupp, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact fun hx => hc (by rw [hx, h0])
  · simp [vsupp, hc₀]
  · simp [vsupp, hc₀, h1]

/-- **Lemma CONSTSUB**: a subspace of `K^m` closed under maps `D_j` with `D_j 0 = D_j 1 = 0`
(componentwise) is spanned by its `D`-constant vectors. -/
theorem eq_span_const (D : J → K → K) (h0 : ∀ j, D j 0 = 0) (h1 : ∀ j, D j 1 = 0) :
    ∀ (n : ℕ) (S : Submodule K (m → K)), finrank K S = n →
      (∀ j, ∀ x ∈ S, (fun c => D j (x c)) ∈ S) → S = span K (constVecs D S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hS
  classical
  refine le_antisymm ?_ (span_le.mpr fun x hx => hx.1)
  by_cases hbot : S = ⊥
  · rw [hbot]; exact bot_le
  -- a nonzero vector of minimal support
  have hex : ∃ k, ∃ x ∈ S, x ≠ 0 ∧ (vsupp x).card = k := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).mp hbot
    exact ⟨_, x, hx, hx0, rfl⟩
  obtain ⟨x, hxS, hx0, hxk⟩ := Nat.find_spec hex
  have hmin : ∀ y ∈ S, y ≠ 0 → Nat.find hex ≤ (vsupp y).card := fun y hy hy0 =>
    Nat.find_min' hex ⟨y, hy, hy0, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, x c ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  set x' := (x c₀)⁻¹ • x with hx'
  have hx'S : x' ∈ S := S.smul_mem _ hxS
  have hx'1 : x' c₀ = 1 := by simp [hx', hc₀]
  have hsupp : vsupp x' = vsupp x := by
    ext c; simp [vsupp, hx', hc₀]
  -- `x'` is constant
  have hconst : ∀ j c, D j (x' c) = 0 := by
    intro j c
    by_contra hne
    have hy0 : (fun c => D j (x' c)) ≠ 0 := fun h => hne (congrFun h c)
    have := hmin _ (hS j x' hx'S) hy0
    have hlt := card_vsupp_derive_lt D h0 h1 x' hx'1 j
    rw [hsupp, hxk] at hlt
    omega
  -- the vectors of `S` vanishing at `c₀`
  set S' := S ⊓ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : m => K) c₀) with hS'def
  have hS'le : S' ≤ S := inf_le_left
  have hx'S' : x' ∉ S' := fun h => by
    have := (LinearMap.mem_ker.mp (mem_inf.mp h).2)
    simp [hx'1] at this
  have hlt : finrank K S' < n := by
    rw [← hn]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hS'le fun e => hx'S' (e ▸ hx'S))
  have hS'cl : ∀ j, ∀ y ∈ S', (fun c => D j (y c)) ∈ S' := by
    intro j y hy
    obtain ⟨hyS, hyk⟩ := mem_inf.mp hy
    refine mem_inf.mpr ⟨hS j y hyS, ?_⟩
    have : y c₀ = 0 := LinearMap.mem_ker.mp hyk
    exact LinearMap.mem_ker.mpr (by simp [this, h0])
  have hIH := ih _ hlt S' rfl hS'cl
  have hspan' : span K (constVecs D S') ≤ span K (constVecs D S) :=
    span_mono fun y hy => ⟨hS'le hy.1, hy.2⟩
  intro y hy
  have hdec : y = y c₀ • x' + (y - y c₀ • x') := by abel
  rw [hdec]
  refine add_mem (smul_mem _ _ (subset_span ⟨hx'S, hconst⟩)) (hspan' ?_)
  rw [← hIH]
  refine mem_inf.mpr ⟨sub_mem hy (S.smul_mem _ hx'S), LinearMap.mem_ker.mpr ?_⟩
  simp [hx'1]

/-- **CONSTSUB, covector form**: a linear form killing the `D`-constant vectors of a closed
subspace kills the subspace. -/
theorem dual_eq_zero_of_const (D : J → K → K) (h0 : ∀ j, D j 0 = 0) (h1 : ∀ j, D j 1 = 0)
    (S : Submodule K (m → K)) (hS : ∀ j, ∀ x ∈ S, (fun c => D j (x c)) ∈ S)
    (l : (m → K) →ₗ[K] K) (hl : ∀ x ∈ constVecs D S, l x = 0) : ∀ x ∈ S, l x = 0 := by
  intro x hx
  rw [eq_span_const D h0 h1 _ S rfl hS] at hx
  have : span K (constVecs D S) ≤ LinearMap.ker l := span_le.mpr fun y hy => hl y hy
  exact this hx

end Submodule

namespace MvPolynomial

variable {k : Type*} [Field k] {ιv ιy : Type*} {m : Type*} [Fintype m]

local notation "𝕃" => FractionRing (MvPolynomial (ιv ⊕ ιy) k)

/-- **CONSTSUB for rational functions in `(v, y)`**: a subspace of `𝕃^m` closed under the partial
derivatives `∂/∂v_j` (componentwise) is spanned by its vectors whose entries are constant in
`v`. -/
theorem eq_span_vConst (S : Submodule 𝕃 (m → 𝕃))
    (hS : ∀ j : ιv, ∀ x ∈ S, (fun c => fracPderiv k (Sum.inl j) (x c)) ∈ S) :
    S = Submodule.span 𝕃 {x | x ∈ S ∧ ∀ (j : ιv) c, fracPderiv k (Sum.inl j) (x c) = 0} :=
  Submodule.eq_span_const (fun j a => fracPderiv k (Sum.inl j) a) (fun _ => map_zero _)
    (fun _ => Derivation.map_one_eq_zero _) _ S rfl hS

/-- **CONSTSUB, covector form**: a linear form on `𝕃^m` which kills every vector of `S` with
entries constant in `v` kills `S`. In the application (Lemma 3.2 of the blueprint) the form is
`η ↦ Σ λ_c η_c` with `λ_c` constant in `v`. -/
theorem dual_eq_zero_of_vConst (S : Submodule 𝕃 (m → 𝕃))
    (hS : ∀ j : ιv, ∀ x ∈ S, (fun c => fracPderiv k (Sum.inl j) (x c)) ∈ S)
    (l : (m → 𝕃) →ₗ[𝕃] 𝕃)
    (hl : ∀ x ∈ S, (∀ (j : ιv) c, fracPderiv k (Sum.inl j) (x c) = 0) → l x = 0) :
    ∀ x ∈ S, l x = 0 :=
  Submodule.dual_eq_zero_of_const (fun j a => fracPderiv k (Sum.inl j) a) (fun _ => map_zero _)
    (fun _ => Derivation.map_one_eq_zero _) S hS l fun x hx => hl x hx.1 hx.2


section VConst

/-- **CONST in some of the variables**: a rational function in `(v, y)` all of whose `v`-derivatives
vanish is a quotient of two polynomials free of `v`. -/
theorem exists_frac_of_fracPderiv_inl_eq_zero {φ : 𝕃}
    (h : ∀ j : ιv, fracPderiv k (Sum.inl j) φ = 0) :
    ∃ P Q : MvPolynomial (ιv ⊕ ιy) k, Q ≠ 0 ∧ (∀ j, pderiv (Sum.inl j) P = 0) ∧
      (∀ j, pderiv (Sum.inl j) Q = 0) ∧ φ * algebraMap _ 𝕃 Q = algebraMap _ 𝕃 P := by
  obtain ⟨P, Q, hPQ, rfl⟩ := IsFractionRing.exists_reduced_fraction (MvPolynomial (ιv ⊕ ιy) k) φ
  have hQ0 : (Q : MvPolynomial (ιv ⊕ ιy) k) ≠ 0 := nonZeroDivisors.coe_ne_zero Q
  have inj := IsFractionRing.injective (MvPolynomial (ιv ⊕ ιy) k) 𝕃
  have hspec : IsLocalization.mk' 𝕃 P Q * algebraMap _ 𝕃 (Q : MvPolynomial (ιv ⊕ ιy) k) =
      algebraMap _ 𝕃 P := IsLocalization.mk'_spec _ P Q
  have cross : ∀ j : ιv, P * pderiv (Sum.inl j) (Q : MvPolynomial (ιv ⊕ ιy) k) =
      pderiv (Sum.inl j) P * Q := by
    intro j
    have h1 := congrArg (fracPderiv k (Sum.inl j)) hspec
    rw [Derivation.leibniz, h j, smul_zero, add_zero, fracPderiv_algebraMap,
      fracPderiv_algebraMap, smul_eq_mul] at h1
    apply inj
    rw [map_mul, map_mul, ← h1, ← hspec]; ring
  have hQ : ∀ j : ιv, pderiv (Sum.inl j) (Q : MvPolynomial (ιv ⊕ ιy) k) = 0 := fun j =>
    pderiv_eq_zero_of_dvd (hPQ.symm.dvd_of_dvd_mul_left ⟨pderiv (Sum.inl j) P, by
      rw [cross j, mul_comm]⟩)
  have hP : ∀ j : ιv, pderiv (Sum.inl j) P = 0 := fun j => by
    have := cross j
    rw [hQ j, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hQ0
  exact ⟨P, Q, hQ0, hP, hQ, hspec⟩

end VConst

end MvPolynomial
