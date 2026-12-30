/-
**FAST and NZ in the algebraic form** for the tails `F(Z; y) = H(σ(Z); y)`
(blueprint `polynomial-heavy` §3.4), from the analytic statements `fast_chain`, `nz_chain` of
`Heavy/FastNZ.lean`, through the tail polynomial (`Heavy/TailPoly.lean`) and the bridge
`fast_of_lieDim` (`Heavy/FastBridge.lean`). Also the identity tail `F = Z` of depth two.

* `fast_tailPoly`: `Fast (map (algebraMap ℝ k) F)` for every field `k ⊇ ℝ`.
* `Jg_linearIndependent_real`, `Jg_linearIndependent`: `J_1, …, J_{d₂}` are linearly
  independent over `ℝ`, and over every `k ⊇ ℝ` (after `map`).
* `nz_tailPoly`: the NZ form `∃ n, shiftAt k 0 (Jg F n) ≠ 0` of `Heavy/PrimitiveCor.lean`.
* `idTail`, `fast_idTail`, `nz_idTail`: the same for `F(Z) = Z`, `d₂ = 1`, no `y`.
-/
import ConservationLaws.Heavy.TailPoly
import ConservationLaws.Heavy.FastBridge
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial PolySplit PolyNet PolyRead PolyChain Graph Finset AnVar Module
open scoped Classical

/-! ### Generic facts -/

section generic

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]

/-- At `s = 0` the shift is a renaming. -/
theorem shiftAt_zero_eq_rename (k : Type*) [Field k] :
    shiftAt k (0 : k) = rename (Sum.elim (D (ιY := ιY)) (y (ιZ := ιZ))) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with m | l <;> simp [shiftAt]

theorem shiftAt_zero_injective (k : Type*) [Field k] :
    Function.Injective (shiftAt k (0 : k) : MvPolynomial (ιZ ⊕ ιY) k → _) := by
  rw [shiftAt_zero_eq_rename]
  refine rename_injective _ ?_
  rintro (a | a) (b | b) h <;> simp_all [D, y]

/-- Linear independence over `ℝ` of real polynomials passes to every `k ⊇ ℝ`. -/
theorem linIndep_map {τ : Type*} (k : Type*) [Field k] [Algebra ℝ k] (J : ιZ → MvPolynomial τ ℝ)
    (hJ : ∀ l : ιZ → ℝ, ∑ m, l m • J m = 0 → l = 0) (l : ιZ → k)
    (hl : ∑ m, C (l m) * map (algebraMap ℝ k) (J m) = 0) : l = 0 := by
  by_contra hne
  obtain ⟨m0, hm0⟩ : ∃ m0, l m0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ k, φ (l m0) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm0 ((Module.forall_dual_apply_eq_zero_iff ℝ (l m0)).mp hc)
  have h0 : ∑ m, φ (l m) • J m = 0 := by
    ext s
    have := congrArg (fun p : MvPolynomial τ k => φ (p.coeff s)) hl
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_sum]
      at this
    simp only [MvPolynomial.coeff_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
    simp only [show (0 : MvPolynomial τ k).coeff s = 0 from rfl, map_zero] at this
    rw [show (0 : MvPolynomial τ ℝ).coeff s = 0 from rfl, ← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (l m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact hφ (congrFun (hJ _ h0) m0)

end generic

/-! ### The tails `H ∘ σ` -/

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}
variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

/-- The coordinates of a tail parameter. -/
def yc (ϑ : (layered (dt d) wb).Param) : TY d wb → ℝ := fun i => ϑ i

include hd0 hh in
/-- The frozen family of the tail polynomial is the fast family of `Jt`. -/
theorem frz_tailPoly_eq (D : Vt d) (ϑ : (layered (dt d) wb).Param) :
    (fun t : ℝ => polyEval (frz (tailPoly hd P) D (yc ϑ) t)) = fastField (Jt hd (σP P) ϑ) D := by
  funext t v
  rw [polyEval_frz]
  funext m
  simp only [fastField, Pi.smul_apply, smul_eq_mul]
  rw [Jt_eq_eval hd P hh hd0]
  rfl

include hd0 hh in
/-- **FAST(F)** in the algebraic form (blueprint `polynomial-heavy` §3.4) for the tail polynomial
`F = H ∘ σ` with the chain tail parameters as the real specialization: for every field
`k ⊇ ℝ`, `Fast (map (algebraMap ℝ k) F)`. -/
theorem fast_tailPoly (hn2 : 2 ≤ P.natDegree) (k : Type) [Field k] [Algebra ℝ k] :
    Fast (map (algebraMap ℝ k) (tailPoly (wb := wb) hd P)) := by
  obtain ⟨D, hD⟩ := fast_chain (wb := wb) hd hd0 hh P hn2
  refine fast_of_lieDim D (yc (ϑch (wb := wb) 1)) _ (x₀ := 0) ?_ k
  rw [frz_tailPoly_eq hd hd0 hh P, lieDim, hD, finrank_top, Module.finrank_fintype_fun_eq_card]

include hd0 hh in
/-- **NZ(F) over `ℝ`**: `J_1, …, J_{d₂}` are linearly independent. -/
theorem Jg_linearIndependent_real (hn2 : 2 ≤ P.natDegree) (l : Fin (dt d 0) → ℝ)
    (hl : ∑ m, l m • Jg (tailPoly (wb := wb) hd P) m = 0) : l = 0 := by
  by_contra hne
  obtain ⟨Z, hZ⟩ := nz_chain (wb := wb) hd hh P hn2 l hne
  apply hZ
  have := congrArg (eval (zy Z (ϑch (wb := wb) 1))) hl
  simp only [map_sum, smul_eval, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Jt_eq_eval hd P hh hd0, mul_comm]

include hd0 hh in
/-- **NZ(F) over `k ⊇ ℝ`**: the polynomials `J_m = ∂F/∂Z_m` of `map F` are linearly
independent over `k`. -/
theorem Jg_linearIndependent (hn2 : 2 ≤ P.natDegree) (k : Type) [Field k] [Algebra ℝ k]
    (l : Fin (dt d 0) → k)
    (hl : ∑ m, C (l m) * Jg (map (algebraMap ℝ k) (tailPoly (wb := wb) hd P)) m = 0) : l = 0 := by
  refine linIndep_map k (fun m => Jg (tailPoly (wb := wb) hd P) m)
    (Jg_linearIndependent_real hd hd0 hh P hn2) l ?_
  simpa [Jg, pderiv_map] using hl

include hd0 hh in
/-- **NZ(F)** in the form used by `Heavy/PrimitiveCor.lean`: `J_n(D; y) ≠ 0` for every `n`. -/
theorem nz_tailPoly (hn2 : 2 ≤ P.natDegree) (k : Type) [Field k] [Algebra ℝ k]
    (n : Fin (dt d 0)) :
    shiftAt k 0 (Jg (map (algebraMap ℝ k) (tailPoly (wb := wb) hd P)) n) ≠ 0 := by
  intro h0
  rw [← map_zero (shiftAt k (0 : k))] at h0
  have h1 := shiftAt_zero_injective k h0
  have := Jg_linearIndependent hd hd0 hh P hn2 k (Pi.single n 1) (by
    rw [Finset.sum_eq_single n (fun j _ hj => by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, map_one, one_mul]
    exact h1)
  simpa using congrFun this n

/-! ### The identity tail `F = Z` (`d₂ = 1`, no `y`) -/

/-- The identity tail `F(Z) = Z`. -/
noncomputable def idTail : MvPolynomial (Fin 1 ⊕ Empty) ℝ := X (Sum.inl 0)

theorem eval_idTail (x : Fin 1 ⊕ Empty → ℝ) : eval x idTail = x (Sum.inl 0) := by
  simp [idTail]

theorem Jg_idTail (k : Type) [Field k] [Algebra ℝ k] (m : Fin 1) :
    Jg (map (algebraMap ℝ k) idTail) m = 1 := by
  rw [Subsingleton.elim m 0]
  simp [Jg, idTail, pderiv_X]

/-- **FAST for the identity tail**: `P_t = t ∂_v`. -/
theorem fast_idTail (k : Type) [Field k] [Algebra ℝ k] :
    Fast (map (algebraMap ℝ k) idTail) := by
  refine ⟨fun _ => polyField (fastPolyField (map (algebraMap ℝ k) idTail) 1),
    fun _ => FieldLieSpan.gen _, ?_⟩
  rw [Matrix.det_unique]
  simp [fastPolyField, Jg_idTail, polyField]

/-- **NZ for the identity tail**: `J = 1`. -/
theorem nz_idTail (k : Type) [Field k] [Algebra ℝ k] (n : Fin 1) :
    shiftAt k 0 (Jg (map (algebraMap ℝ k) idTail) n) ≠ 0 := by
  rw [Jg_idTail, map_one]
  exact one_ne_zero

end Heavy

end ConservationLaws
