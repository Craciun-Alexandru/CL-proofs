/-
Closed forms and KILL on a block of variables (blueprint `polynomial-heavy` §1, Lemma KILL, in the
relative form used by Lemma AN §3.2: "a closed form in `v` over `k(D, y)` killing all `P_t`").

A *block* is an injective map `e : β → σ` (in the application, the slope variables `v`). A
1-form is *closed along `e`* if `∂_{e a} ω_{e b} = ∂_{e b} ω_{e a}`; a field is *supported on
`e`* if its components off the range of `e` vanish. The family has *full rank on the block* if
some Lie words have an invertible `β × β` block.

* `IsClosedAlong.dotProduct_fieldBracket`: CARTAN for fields supported on the block.
* `IsClosedAlong.eq_zero_of_blockFullRank` (KILL on a block): a form closed along `e` that
  vanishes on a family supported on `e` with full rank on the block vanishes on the block.
-/
import ConservationLaws.ForMathlib.ClosedForm

set_option linter.unusedSectionVars false

open Finset Matrix

namespace MvPolynomial

variable {σ k : Type*} [Fintype σ] [Field k] {β : Type*} [Fintype β] (e : β → σ)

/-- `ω` is closed in the directions of the block `e`. -/
def IsClosedAlong (ω : σ → FractionRing (MvPolynomial σ k)) : Prop :=
  ∀ a b, fracPderiv k (e a) (ω (e b)) = fracPderiv k (e b) (ω (e a))

/-- The field `X` has no components off the block `e`. -/
def SupportedOn (X : σ → FractionRing (MvPolynomial σ k)) : Prop :=
  ∀ i, i ∉ Set.range e → X i = 0

variable {e}

theorem IsClosedForm.isClosedAlong {ω : σ → FractionRing (MvPolynomial σ k)}
    (hω : IsClosedForm ω) : IsClosedAlong e ω := fun _ _ => hω _ _

theorem SupportedOn.add {X Y : σ → FractionRing (MvPolynomial σ k)} (hX : SupportedOn e X)
    (hY : SupportedOn e Y) : SupportedOn e (X + Y) := fun i hi => by
  simp [hX i hi, hY i hi]

theorem SupportedOn.smul {X : σ → FractionRing (MvPolynomial σ k)} (hX : SupportedOn e X)
    (c : k) : SupportedOn e (c • X) := fun i hi => by
  simp [hX i hi]

theorem SupportedOn.fieldBracket {X Y : σ → FractionRing (MvPolynomial σ k)}
    (hX : SupportedOn e X) (hY : SupportedOn e Y) : SupportedOn e (fieldBracket X Y) :=
  fun i hi => by simp [fieldBracket_apply, hX i hi, hY i hi]

theorem FieldLieSpan.supportedOn {J : Type*} {V : J → σ → FractionRing (MvPolynomial σ k)}
    (hV : ∀ a, SupportedOn e (V a)) {Z : σ → FractionRing (MvPolynomial σ k)}
    (hZ : FieldLieSpan V Z) : SupportedOn e Z := by
  induction hZ with
  | gen a => exact hV a
  | add _ _ ihY ihZ => exact ihY.add ihZ
  | smul c _ ih => exact ih.smul c
  | bracket _ _ ihY ihZ => exact ihY.fieldBracket ihZ

/-- The pairing with a field supported on an injective block is a sum over the block. -/
theorem SupportedOn.dotProduct_eq (he : Function.Injective e)
    {X : σ → FractionRing (MvPolynomial σ k)} (hX : SupportedOn e X)
    (ω : σ → FractionRing (MvPolynomial σ k)) :
    ω ⬝ᵥ X = ∑ b, ω (e b) * X (e b) := by
  classical
  rw [dotProduct]
  refine (Fintype.sum_of_injective e he _ _ (fun i hi => ?_) fun b => rfl).symm
  rw [hX i hi, mul_zero]

/-- CARTAN on a block: for `ω` closed along `e` and fields supported on `e`,
`ω([X, Y]) = X(ω(Y)) - Y(ω(X))`. -/
theorem IsClosedAlong.dotProduct_fieldBracket {ω : σ → FractionRing (MvPolynomial σ k)}
    (hω : IsClosedAlong e ω) {X Y : σ → FractionRing (MvPolynomial σ k)}
    (hX : SupportedOn e X) (hY : SupportedOn e Y) :
    ω ⬝ᵥ fieldBracket X Y = fieldDeriv X (ω ⬝ᵥ Y) - fieldDeriv Y (ω ⬝ᵥ X) := by
  rw [dotProduct_fieldBracket_eq, sub_eq_self]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi; obtain ⟨b, rfl⟩ := hj
      rw [hω a b, sub_self, mul_zero]
    · rw [hY j hj, mul_zero, zero_mul]
  · rw [hX i hi, zero_mul, zero_mul]

theorem IsClosedAlong.dotProduct_eq_zero_of_fieldLieSpan
    {ω : σ → FractionRing (MvPolynomial σ k)} (hω : IsClosedAlong e ω) {J : Type*}
    {V : J → σ → FractionRing (MvPolynomial σ k)} (hV : ∀ a, SupportedOn e (V a))
    (h : ∀ a, ω ⬝ᵥ V a = 0) {Z : σ → FractionRing (MvPolynomial σ k)}
    (hZ : FieldLieSpan V Z) : ω ⬝ᵥ Z = 0 := by
  induction hZ with
  | gen a => exact h a
  | add _ _ ihY ihZ => rw [dotProduct_add, ihY, ihZ, add_zero]
  | smul c _ ih => rw [dotProduct_smul, ih, smul_zero]
  | bracket hY hZ ihY ihZ =>
    rw [hω.dotProduct_fieldBracket (hY.supportedOn hV) (hZ.supportedOn hV), ihY, ihZ]; simp

variable (e) in
/-- The family `V` has full rank on the block `e`: some Lie words have an invertible block. -/
def FieldBlockFullRank [DecidableEq β] {J : Type*} (V : J → σ → FractionRing (MvPolynomial σ k)) :
    Prop :=
  ∃ Z : β → σ → FractionRing (MvPolynomial σ k), (∀ a, FieldLieSpan V (Z a)) ∧
    (Matrix.of fun a b => Z a (e b)).det ≠ 0

/-- **KILL on a block.** A form closed along `e` that vanishes on a family supported on `e`
with full rank on the block vanishes on the block. -/
theorem IsClosedAlong.eq_zero_of_blockFullRank [DecidableEq β] (he : Function.Injective e)
    {ω : σ → FractionRing (MvPolynomial σ k)} (hω : IsClosedAlong e ω) {J : Type*}
    {V : J → σ → FractionRing (MvPolynomial σ k)} (hV : ∀ a, SupportedOn e (V a))
    (hX : FieldBlockFullRank e V) (h : ∀ a, ω ⬝ᵥ V a = 0) (b : β) : ω (e b) = 0 := by
  obtain ⟨Z, hZ, hdet⟩ := hX
  have := eq_zero_of_mulVec_eq_zero hdet (v := fun b => ω (e b)) (funext fun a => ?_)
  · exact congrFun this b
  rw [Pi.zero_apply, mulVec, ← hω.dotProduct_eq_zero_of_fieldLieSpan hV h (hZ a),
    ((hZ a).supportedOn hV).dotProduct_eq he, dotProduct]
  exact sum_congr rfl fun b _ => mul_comm _ _

end MvPolynomial
