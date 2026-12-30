/-
The data of Lemma AN (blueprint `polynomial-heavy` §3.1, AN-data) over an arbitrary constant field.

* Variables `AnVar ιZ ιY = ιZ ⊕ (ιZ ⊕ ιY)` of `ℒ = k(B, D, y)`: the slopes `B m`, the first
  biases `D m` and the tail parameters `y l`.
* The tail `F ∈ k[Z, y]` with `J = ∇_Z F` (`Jg F m`) and `∇_y F` (`Fy F l`).
* `shiftAt s G = G(D + sB; y)` for `s ∈ k`, and `shiftPoly G ∈ k[B, D, y][s]`, the same as a
  polynomial in `s`.
* The fields `X_s = b_* s J(D+sB)·∂_B + d_* J(D+sB)·∂_D + ∇_yF(D+sB)·∂_y` (`anField`), the
  right-hand sides `J(D+sB)·(sU + V)` (`anRhs`), the frozen fast fields
  `P_t = t J(D + tv)·∂_v` (`fastPolyField`, with `v` in the slots of `B`), and hypothesis `FAST`.
* The expansion along `B = εv` (`anι`, the `slopeLaurent` of the slope block) of the
  coefficients of `X_s` after the substitution `s = t/ε` (`eval₂_shiftPoly`).
-/
import ConservationLaws.ForMathlib.MvChain
import ConservationLaws.ForMathlib.ClosedFormBlock

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset LaurentSeries
open HahnSeries (single single_mul_single)

noncomputable section

/-- The variables of `ℒ = k(B, D, y)`: `B m = inl m`, `D m = inr (inl m)`, `y l = inr (inr l)`. -/
abbrev AnVar (ιZ ιY : Type*) := ιZ ⊕ (ιZ ⊕ ιY)

namespace AnVar

variable {ιZ ιY : Type*}

/-- The slope `B m`. -/
abbrev B (m : ιZ) : AnVar ιZ ιY := Sum.inl m

/-- The first bias `D m`. -/
abbrev D (m : ιZ) : AnVar ιZ ιY := Sum.inr (Sum.inl m)

/-- The tail parameter `y l`. -/
abbrev y (l : ιY) : AnVar ιZ ιY := Sum.inr (Sum.inr l)

/-- The slope block (the variables scaled by `B = εv`). -/
abbrev IsB (v : AnVar ιZ ιY) : Prop := v.isLeft = true

theorem B_injective : Function.Injective (B : ιZ → AnVar ιZ ιY) := Sum.inl_injective

end AnVar

open AnVar

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]
  {k : Type*} [Field k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar ιZ ιY) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar ιZ ιY) k) (FractionRing (MvPolynomial (AnVar ιZ ιY) k))

theorem sum_anVar {M : Type*} [AddCommMonoid M] (f : AnVar ιZ ιY → M) :
    ∑ v, f v = ∑ m, f (B m) + ∑ m, f (D m) + ∑ l, f (y l) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

theorem sum_filter_isB {M : Type*} [AddCommMonoid M] (f : AnVar ιZ ιY → M) :
    ∑ v ∈ univ.filter IsB, f v = ∑ m, f (B m) := by
  rw [sum_filter, Fintype.sum_sum_type]
  simp [IsB]

/-! ### The shift `G ↦ G(D + sB; y)` -/

variable (k) in
/-- `G(D + sB; y)` for a scalar `s`. -/
def shiftAt (s : k) : MvPolynomial (ιZ ⊕ ιY) k →ₐ[k] MvPolynomial (AnVar ιZ ιY) k :=
  aeval (Sum.elim (fun m => X (D m) + C s * X (B m)) (fun l => X (y l)))

variable (ιZ ιY k) in
/-- `G(D + sB; y)` as a polynomial in `s`. -/
def shiftPoly : MvPolynomial (ιZ ⊕ ιY) k →ₐ[k] Polynomial (MvPolynomial (AnVar ιZ ιY) k) :=
  aeval (Sum.elim
    (fun m => Polynomial.C (X (D m)) + Polynomial.X * Polynomial.C (X (B m)))
    (fun l => Polynomial.C (X (y l))))

theorem shiftPoly_eval (s : k) (G : MvPolynomial (ιZ ⊕ ιY) k) :
    (shiftPoly ιZ ιY k G).eval (C s) = shiftAt k s G := by
  have : (Polynomial.evalRingHom (C s)).comp (shiftPoly ιZ ιY k).toRingHom =
      (shiftAt k s).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← algebraMap_eq (R := k), AlgHom.commutes, Polynomial.algebraMap_apply,
        Polynomial.coe_evalRingHom, Polynomial.eval_C]
    · rcases i with m | l
      · simp only [shiftPoly, shiftAt, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl,
          Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
      · simp only [shiftPoly, shiftAt, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr,
          Polynomial.coe_evalRingHom, Polynomial.eval_C]
  exact RingHom.congr_fun this G

/-- The shift at `s = 0` does not involve the slopes. -/
theorem pderiv_B_shiftAt_zero (n : ιZ) (G : MvPolynomial (ιZ ⊕ ιY) k) :
    pderiv (B n) (shiftAt k 0 G) = 0 := by
  rw [shiftAt, pderiv_aeval]
  refine sum_eq_zero fun j _ => ?_
  rcases j with m | l <;> simp

/-! ### The data -/

/-- `J_m = ∂F/∂Z_m`. -/
def Jg (F : MvPolynomial (ιZ ⊕ ιY) k) (m : ιZ) : MvPolynomial (ιZ ⊕ ιY) k := pderiv (Sum.inl m) F

/-- `∂F/∂y_l`. -/
def Fy (F : MvPolynomial (ιZ ⊕ ιY) k) (l : ιY) : MvPolynomial (ιZ ⊕ ιY) k := pderiv (Sum.inr l) F

/-- The field `X_s = b_* s J(D+sB)·∂_B + d_* J(D+sB)·∂_D + ∇_yF(D+sB)·∂_y` at a scalar `s`. -/
def anField (F : MvPolynomial (ιZ ⊕ ιY) k) (bs ds s : k) :
    AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) k :=
  Sum.elim (fun m => C (bs * s) * shiftAt k s (Jg F m))
    (Sum.elim (fun m => C ds * shiftAt k s (Jg F m)) (fun l => shiftAt k s (Fy F l)))

/-- The forcing `J(D + sB)·(s U + V)`. -/
def anRhs (F : MvPolynomial (ιZ ⊕ ιY) k) (U V : ιZ → MvPolynomial (AnVar ιZ ιY) k) (s : k) :
    MvPolynomial (AnVar ιZ ιY) k :=
  ∑ m, shiftAt k s (Jg F m) * (C s * U m + V m)

/-- The frozen fast fields `P_t = t J(D + tv)·∂_v`, with `v` in the slots of `B`. -/
def fastPolyField (F : MvPolynomial (ιZ ⊕ ιY) k) (t : k) :
    AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) k :=
  Sum.elim (fun m => C t * shiftAt k t (Jg F m)) 0

/-- **FAST(F)** (blueprint `polynomial-heavy` §3.1): the fast fields `P_t` (`t ∈ k`) have full rank in
`v` over `k(D, y)`. -/
def Fast (F : MvPolynomial (ιZ ⊕ ιY) k) : Prop :=
  FieldBlockFullRank (B (ιY := ιY)) fun t : k => polyField (fastPolyField F t)

theorem fastPolyField_supportedOn (F : MvPolynomial (ιZ ⊕ ιY) k) (t : k) :
    SupportedOn (B (ιY := ιY)) (polyField (fastPolyField F t)) := by
  rintro (m | v) h
  · exact absurd ⟨m, rfl⟩ h
  · simp [polyField, fastPolyField]

/-! ### The slope expansion -/

variable (ιZ ιY k) in
/-- The expansion `ι : k(B, D, y) → k(v, D, y)⸨ε⸩` along `B = εv`. -/
abbrev anι := slopeLaurent (σ := AnVar ιZ ιY) (k := k) IsB

theorem anι_X_B (m : ιZ) :
    anι ιZ ιY k (ι₀ (X (B m))) =
      single 1 (ι₀ (X (B m))) :=
  slopeLaurent_X_of_scaled (s := IsB) (show IsB (B m : AnVar ιZ ιY) from rfl)

theorem anι_X_D (m : ιZ) :
    anι ιZ ιY k (ι₀ (X (D m))) =
      HahnSeries.C (ι₀ (X (D m))) :=
  slopeLaurent_X_of_not_scaled (s := IsB) (show ¬ IsB (D m : AnVar ιZ ιY) by simp [IsB])

theorem anι_X_y (l : ιY) :
    anι ιZ ιY k (ι₀ (X (y l))) =
      HahnSeries.C (ι₀ (X (y l))) :=
  slopeLaurent_X_of_not_scaled (s := IsB) (show ¬ IsB (y l : AnVar ιZ ιY) by simp [IsB])

/-- The substitution `s = t/ε` in the coefficients: `J(D + sB) ↦ J(D + tv)`, no `ε`. -/
theorem eval₂_shiftPoly (t : k) (G : MvPolynomial (ιZ ⊕ ιY) k) :
    Polynomial.eval₂ (anι ιZ ιY k)
        (HahnSeries.C (algebraMap k (𝕃) t) *
          single (-1) 1)
        (Polynomial.map (ι₀)
          (shiftPoly ιZ ιY k G)) =
      HahnSeries.C (ι₀
        (shiftAt k t G)) := by
  rw [Polynomial.eval₂_map]
  set x := HahnSeries.C (algebraMap k (𝕃) t) *
    (single (-1) 1 : LaurentSeries (𝕃)) with hx
  have : (Polynomial.eval₂RingHom ((anι ιZ ιY k).comp
      (ι₀)) x).comp
        (shiftPoly ιZ ιY k).toRingHom =
      (HahnSeries.C.comp (ι₀)).comp (shiftAt k t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← algebraMap_eq (R := k), AlgHom.commutes, Polynomial.algebraMap_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rw [← IsScalarTower.algebraMap_apply, slopeLaurent_algebraMap_C]
    · rcases i with m | l
      · simp only [shiftPoly, shiftAt, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inl,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_C,
          Polynomial.eval₂_mul, Polynomial.eval₂_X, map_add, map_mul]
        rw [anι_X_D, anι_X_B,
          ← algebraMap_eq (R := k), ← IsScalarTower.algebraMap_apply, hx, mul_assoc,
          single_mul_single, neg_add_cancel, one_mul]
        rfl
      · simp only [shiftPoly, shiftAt, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Sum.elim_inr,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [anι_X_y]
  exact RingHom.congr_fun this G

/-- At `s = 0` the shift does not involve the slopes, so its expansion is constant in `ε`. -/
theorem anι_shiftAt_zero (G : MvPolynomial (ιZ ⊕ ιY) k) :
    anι ιZ ιY k (ι₀ (shiftAt k 0 G)) =
      HahnSeries.C (ι₀
        (shiftAt k 0 G)) := by
  have : ((anι ιZ ιY k).comp (algebraMap (MvPolynomial (AnVar ιZ ιY) k)
      (𝕃))).comp (shiftAt k (0 : k)).toRingHom =
      (HahnSeries.C.comp (ι₀)).comp (shiftAt k (0 : k)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ← algebraMap_eq (R := k), AlgHom.commutes]
      rw [← IsScalarTower.algebraMap_apply, slopeLaurent_algebraMap_C]
    · rcases i with m | l
      · simp only [shiftAt, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X, Sum.elim_inl, map_zero, zero_mul, add_zero]
        rw [anι_X_D]
      · simp only [shiftAt, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, aeval_X, Sum.elim_inr]
        rw [anι_X_y]
  exact RingHom.congr_fun this G

end

end Heavy

end ConservationLaws
