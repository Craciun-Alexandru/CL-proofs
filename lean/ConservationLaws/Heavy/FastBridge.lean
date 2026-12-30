/-
**FR→ALG on the fast block, with specialization** (blueprint `polynomial-heavy` §1, Lemma FR→ALG, and
§3.4): for a real tail polynomial `F(Z; y)`, full Lie rank of the frozen fast family
`P_t(v) = t J(D₀ + t v; y₀)` at one real point (`D₀`, `y₀` fixed reals) gives
`Fast (map (algebraMap ℝ k) F)` over every field `k ⊇ ℝ`, i.e. full rank of the generic fast
family over `k(v, D, y)` on the slope block.

* `specDY D₀ y₀`: the specialization `B ↦ v`, `D ↦ D₀`, `y ↦ y₀`; it commutes with `∂_{B_j}`
  (`specDY_pderiv_B`) and with brackets of fields supported on the slope block.
* `frz F D₀ y₀ t`: the frozen real fast field, `polyEval_frz`.
* `lift_lieSpan`: every element of the smooth Lie algebra of the frozen family lifts to a
  polynomial field supported on the slope block which lies in the algebraic Lie algebra of the
  generic family over every `k`.
* `fast_of_lieDim`: the bridge.
-/
import ConservationLaws.Heavy.PrimitiveData
import ConservationLaws.ForMathlib.PolyFieldEval
import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset AnVar

noncomputable section

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]

/-- The specialization `B ↦ v`, `D ↦ D₀`, `y ↦ y₀`. -/
def specDY (D0 : ιZ → ℝ) (y0 : ιY → ℝ) :
    MvPolynomial (AnVar ιZ ιY) ℝ →ₐ[ℝ] MvPolynomial ιZ ℝ :=
  aeval (Sum.elim X (Sum.elim (fun m => C (D0 m)) fun l => C (y0 l)))

/-- The frozen real fast field `v ↦ t J(D₀ + t v; y₀)`. -/
def frz (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (D0 : ιZ → ℝ) (y0 : ιY → ℝ) (t : ℝ) :
    ιZ → MvPolynomial ιZ ℝ :=
  fun m => specDY D0 y0 (fastPolyField F t (B m))

variable (D0 : ιZ → ℝ) (y0 : ιY → ℝ)

theorem specDY_pderiv_B (j : ιZ) (p : MvPolynomial (AnVar ιZ ιY) ℝ) :
    specDY D0 y0 (pderiv (B j) p) = pderiv j (specDY D0 y0 p) := by
  rw [specDY, pderiv_aeval, sum_anVar]
  simp [pderiv_X, Pi.single_apply]

theorem eval_specDY_shiftAt (t : ℝ) (G : MvPolynomial (ιZ ⊕ ιY) ℝ) (v : ιZ → ℝ) :
    eval v (specDY D0 y0 (shiftAt ℝ t G)) = eval (Sum.elim (D0 + t • v) y0) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shiftAt, specDY]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    rcases i with m | l
    · simp [shiftAt, specDY, mul_comm]
    · simp [shiftAt, specDY]

theorem polyEval_frz (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (t : ℝ) (v : ιZ → ℝ) :
    polyEval (frz F D0 y0 t) v = t • fun m => eval (Sum.elim (D0 + t • v) y0) (Jg F m) := by
  funext m
  simp only [polyEval_apply, frz, fastPolyField, Sum.elim_inl, map_mul, Pi.smul_apply,
    smul_eq_mul]
  rw [eval_specDY_shiftAt]
  simp [specDY]

theorem map_shiftAt (k : Type*) [Field k] [Algebra ℝ k] (t : ℝ) (G : MvPolynomial (ιZ ⊕ ιY) ℝ) :
    map (algebraMap ℝ k) (shiftAt ℝ t G) =
      shiftAt k (algebraMap ℝ k t) (map (algebraMap ℝ k) G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shiftAt]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    rcases i with m | l <;> simp [shiftAt]

theorem mapField_fastPolyField (k : Type*) [Field k] [Algebra ℝ k]
    (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (t : ℝ) :
    mapField k (fastPolyField F t) = fastPolyField (map (algebraMap ℝ k) F) (algebraMap ℝ k t) := by
  funext i
  rcases i with m | v
  · simp [mapField, fastPolyField, map_shiftAt, Jg, pderiv_map]
  · simp [mapField, fastPolyField]

/-- Fields supported on the slope block. -/
def OnB (Q : AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) ℝ) : Prop :=
  ∀ i, i ∉ Set.range (B (ιY := ιY)) → Q i = 0

/-- The specialized slope components. -/
def specB (Q : AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) ℝ) : ιZ → MvPolynomial ιZ ℝ :=
  fun m => specDY D0 y0 (Q (B m))

theorem specDY_polyDeriv {Q : AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) ℝ} (hQ : OnB Q)
    (p : MvPolynomial (AnVar ιZ ιY) ℝ) :
    specDY D0 y0 (polyDeriv Q p) = polyDeriv (specB D0 y0 Q) (specDY D0 y0 p) := by
  rw [polyDeriv_apply, polyDeriv_apply, map_sum, sum_anVar]
  have hD : ∀ m, Q (D m) = 0 := fun m => hQ _ (by rintro ⟨j, hj⟩; cases hj)
  have hy : ∀ l, Q (y l) = 0 := fun l => hQ _ (by rintro ⟨j, hj⟩; cases hj)
  simp only [hD, hy, zero_mul, map_zero, sum_const_zero, add_zero, map_mul, specDY_pderiv_B]
  rfl

theorem specB_polyBracket {Q Q' : AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) ℝ} (hQ : OnB Q)
    (hQ' : OnB Q') :
    specB D0 y0 (polyBracket Q Q') = polyBracket (specB D0 y0 Q) (specB D0 y0 Q') := by
  funext m
  simp only [specB, polyBracket, map_sub, specDY_polyDeriv D0 y0 hQ, specDY_polyDeriv D0 y0 hQ']

/-- **Lifting the smooth Lie algebra of the frozen family** to the generic family. -/
theorem lift_lieSpan (F : MvPolynomial (ιZ ⊕ ιY) ℝ) {Y : (ιZ → ℝ) → ιZ → ℝ}
    (hY : LieSpan (fun t : ℝ => polyEval (frz F D0 y0 t)) Y) :
    ∃ Q : AnVar ιZ ιY → MvPolynomial (AnVar ιZ ιY) ℝ, OnB Q ∧
      (∀ (k : Type) [Field k] [Algebra ℝ k],
        FieldLieSpan (fun t : k => polyField (fastPolyField (map (algebraMap ℝ k) F) t))
          (polyField (mapField k Q))) ∧
      Y = polyEval (specB D0 y0 Q) := by
  induction hY with
  | gen t =>
    refine ⟨fastPolyField F t, fun i hi => ?_, fun k _ _ => ?_, rfl⟩
    · rcases i with m | v
      · exact absurd ⟨m, rfl⟩ hi
      · rfl
    · rw [mapField_fastPolyField]
      exact FieldLieSpan.gen _
  | add _ _ ihY ihZ =>
    obtain ⟨Q, hQ, hQk, rfl⟩ := ihY
    obtain ⟨Q', hQ', hQk', rfl⟩ := ihZ
    refine ⟨Q + Q', fun i hi => by simp [hQ i hi, hQ' i hi], fun k _ _ => ?_, ?_⟩
    · rw [mapField_add, polyField_add]
      exact (hQk k).add (hQk' k)
    · rw [← polyEval_add]
      congr 1
      funext m
      simp [specB]
  | smul c _ ih =>
    obtain ⟨Q, hQ, hQk, rfl⟩ := ih
    refine ⟨c • Q, fun i hi => by simp [hQ i hi], fun k _ _ => ?_, ?_⟩
    · rw [mapField_smul, polyField_C_smul]
      exact (hQk k).smul _
    · rw [← polyEval_smul]
      congr 1
      funext m
      simp [specB]
  | bracket _ _ ihY ihZ =>
    obtain ⟨Q, hQ, hQk, rfl⟩ := ihY
    obtain ⟨Q', hQ', hQk', rfl⟩ := ihZ
    refine ⟨polyBracket Q Q', fun i hi => ?_, fun k _ _ => ?_, ?_⟩
    · simp [polyBracket, hQ i hi, hQ' i hi]
    · rw [mapField_polyBracket, polyField_polyBracket]
      exact (hQk k).bracket (hQk' k)
    · rw [lieBracket_polyEval, specB_polyBracket D0 y0 hQ hQ']

/-- **FAST from the frozen family at one real point** (FR→ALG, block form with specialization):
if the frozen fields `v ↦ t J(D₀ + t v; y₀)` have full Lie rank at some point, then
`Fast (map (algebraMap ℝ k) F)` for every field `k ⊇ ℝ`. -/
theorem fast_of_lieDim (F : MvPolynomial (ιZ ⊕ ιY) ℝ) {x₀ : ιZ → ℝ}
    (h : lieDim (fun t : ℝ => polyEval (frz F D0 y0 t)) x₀ = Fintype.card ιZ)
    (k : Type) [Field k] [Algebra ℝ k] : Fast (map (algebraMap ℝ k) F) := by
  obtain ⟨Zf, hZl, -, hdet⟩ := exists_frame_of_lieDim_eq h
  choose Q hQs hQk hQe using fun a => lift_lieSpan D0 y0 F (hZl a)
  refine ⟨fun a => polyField (mapField k (Q a)), fun a => hQk a k, ?_⟩
  have hspec : ∀ a m, specDY D0 y0 (Q a (B m)) = Zf a m := fun a m =>
    MvPolynomial.funext fun x => by
      have := congrFun (congrFun (hQe a) x) m
      simp only [polyEval_apply, specB] at this
      exact this.symm
  set M : Matrix ιZ ιZ (MvPolynomial (AnVar ιZ ιY) ℝ) := Matrix.of fun a b => Q a (B b)
  have hM : M.det ≠ 0 := by
    intro h0
    apply hdet
    have e : (specDY D0 y0).toRingHom.mapMatrix M = Matrix.of Zf := by
      ext a b; simp [M, hspec]
    rw [← e, ← RingHom.map_det, h0, map_zero, map_zero]
  have e1 : (Matrix.of fun a b => polyField (mapField k (Q a)) (B b)) =
      (algebraMap (MvPolynomial (AnVar ιZ ιY) k)
        (FractionRing (MvPolynomial (AnVar ιZ ιY) k))).mapMatrix
        ((map (algebraMap ℝ k)).mapMatrix M) := by
    ext a b; rfl
  rw [e1, ← RingHom.map_det, ← RingHom.map_det]
  intro h0
  apply hM
  apply map_injective _ (algebraMap ℝ k).injective
  rw [map_zero]
  exact IsFractionRing.injective _ (FractionRing (MvPolynomial (AnVar ιZ ιY) k))
    (by rw [h0, map_zero])

end

end Heavy

end ConservationLaws
