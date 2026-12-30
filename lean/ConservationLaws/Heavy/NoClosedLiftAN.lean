/-
Two facts on the data of Lemma AN used for `NoClosedLift` (blueprint `polynomial-heavy` §4.5):

* `anField_of_infinite`: the identity `ω(X_s) = J(D+sB)·(sU + V)` for infinitely many `s ∈ k`
  holds for all `s ∈ k` (both sides are polynomials in `s`);
* `pderiv_shiftAt`: the chain rule `∇ G(D + sB; y) = X_s` with multipliers `b_* = d_* = 1`,
  i.e. the gradient of the shifted polynomial is the AN-field `anField G 1 1 s`.
-/
import ConservationLaws.Heavy.Primitive

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset AnVar

noncomputable section

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]
  {k : Type*} [Field k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar ιZ ιY) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar ιZ ιY) k) (FractionRing (MvPolynomial (AnVar ιZ ιY) k))

variable {F : MvPolynomial (ιZ ⊕ ιY) k} {bs ds : k} {U V : ιZ → MvPolynomial (AnVar ιZ ιY) k}
  {ω : AnVar ιZ ιY → FractionRing (MvPolynomial (AnVar ιZ ιY) k)}

/-- The value of `anPoly` at `s`: the defect of the identity at `s`. -/
theorem anPoly_eval_eq (s : k) :
    (anPoly F bs ds U V ω).eval (ι₀ (C s)) =
      ω ⬝ᵥ polyField (anField F bs ds s) - ι₀ (anRhs F U V s) := by
  simp only [dotProduct, sum_anVar, polyField, anField, anRhs, Sum.elim_inl, Sum.elim_inr,
    map_mul, map_sum, map_add, anPoly, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    eval_mapS]

/-- **The AN identity for infinitely many `s` gives it for all `s`.** -/
theorem anField_of_infinite {S : Set k} (hS : S.Infinite)
    (hid : ∀ s ∈ S, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) (s : k) :
    ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s) := by
  have h0 : anPoly F bs ds U V ω = 0 := by
    have := hS.to_subtype
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun s : S => ι₀ (C s.1)) ?_ fun s => ?_
    · intro a b hab
      exact Subtype.ext ((C_injective _ _) (IsFractionRing.injective _ _ hab))
    · show Polynomial.IsRoot _ _
      rw [Polynomial.IsRoot.def, anPoly_eval_eq, hid s.1 s.2, sub_self]
  have := anPoly_eval_eq (F := F) (bs := bs) (ds := ds) (U := U) (V := V) (ω := ω) s
  rw [h0, Polynomial.eval_zero, eq_comm, sub_eq_zero] at this
  exact this

/-- **Chain rule for the shift**: `∂_a G(D + sB; y) = (X_s)_a` with `b_* = d_* = 1`. -/
theorem pderiv_shiftAt (s : k) (G : MvPolynomial (ιZ ⊕ ιY) k) (a : AnVar ιZ ιY) :
    pderiv a (shiftAt k s G) = anField G 1 1 s a := by
  rw [shiftAt, pderiv_aeval, Fintype.sum_sum_type]
  rcases a with m | m | l
  · simp only [Sum.elim_inl, Sum.elim_inr, map_add, pderiv_X, anField, one_mul, Jg]
    rw [sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
    simp [shiftAt, mul_comm]
  · simp only [Sum.elim_inl, Sum.elim_inr, anField, map_one, one_mul, Jg]
    rw [sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]
    simp [shiftAt]
  · simp only [Sum.elim_inl, Sum.elim_inr, anField, Fy]
    rw [sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp [shiftAt]

end

end Heavy

end ConservationLaws
