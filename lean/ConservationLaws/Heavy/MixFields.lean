/-
**MIX, the two-scale form of the AN-fields** (blueprint `polynomial-heavy` §4.3).

For a polynomial `F(Z; y)` (`Z ∈ ℝ^m`, `y ∈ ℝ^Y`) and a multiplier `ds`, the AN-fields
`X_s = s J(D + sB)·∂_B + ds J(D + sB)·∂_D + ∇_y F(D + sB)·∂_y` (`anField F 1 ds s`) are, in the
split coordinates `(B; D, y)` (`splitL`), the fields `(s g(sB, y'), q(sB, y'))` with
`g(w; D, y) = J(D + w; y)` (`gM`) and `q(w; D, y) = (ds J(D + w; y), ∇_y F(D + w; y))` (`qM`),
the frozen fields of the pipeline N0–N4 with fast block `B` and slow block `y' = (D, y)`.

* `splitL_anField`: the identity above;
* `analyticOnNhd_gM`, `analyticOnNhd_qM`, `hpoly_M` (the frozen fields are polynomial in `t`);
* `mix_of_targets`: **the assembly** (Lemma TS, `TwoScale.eventually_le_lieDim_zField`, and the
  rescaling `B = εv`, `s = t/ε`): if on a nonempty open set `U` of slow points the frozen system
  has a constant frame and smooth fields `T_j` with values in the vertical space have full rank,
  then the AN-fields have full rank at some point.
-/
import ConservationLaws.Heavy.MixStmt
import ConservationLaws.Heavy.OneNeuronFRCoef
import ConservationLaws.Poly.AssembleTargets

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Mix

open MvPolynomial Finset AnVar Module Filter PolyFrame
open scoped Topology ContDiff

noncomputable section

variable {m : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The slow space `(D, y)`. -/
abbrev Ys (m : ℕ) (Y : Type) : Type := (Fin m → ℝ) × EuclideanSpace ℝ Y

/-- The point `(D + w, y)` of the variables of `F`, as a linear map of `(w, (D, y))`. -/
def evL : (Fin m → ℝ) × Ys m Y →L[ℝ] (Fin m ⊕ Y → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Sum.elim (p.1 + p.2.1) fun l => p.2.2 l
      map_add' := fun p p' => by
        funext i; rcases i with i | l
        · simp only [Sum.elim_inl, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        · simp
      map_smul' := fun r p => by
        funext i; rcases i with i | l
        · simp [mul_add]
        · simp }

theorem evL_apply (p : (Fin m → ℝ) × Ys m Y) :
    evL p = Sum.elim (p.1 + p.2.1) fun l => p.2.2 l := rfl

variable (F : MvPolynomial (Fin m ⊕ Y) ℝ) (ds : ℝ)

/-- The fast frozen field `g(w; D, y) = J(D + w; y)`. -/
def gM (p : (Fin m → ℝ) × Ys m Y) : Fin m → ℝ := fun i => eval (evL p) (Jg F i)

/-- The slow frozen field `q(w; D, y) = (ds J(D + w; y), ∇_y F(D + w; y))`. -/
def qM (p : (Fin m → ℝ) × Ys m Y) : Ys m Y :=
  (fun i => ds * eval (evL p) (Jg F i), WithLp.toLp 2 fun l => eval (evL p) (Fy F l))

theorem analyticOnNhd_evalL (G : MvPolynomial (Fin m ⊕ Y) ℝ) :
    AnalyticOnNhd ℝ (fun p : (Fin m → ℝ) × Ys m Y => eval (evL p) G) Set.univ :=
  AnalyticOnNhd.eval_continuousLinearMap (𝕜 := ℝ) (B := ℝ) (evL (m := m) (Y := Y)) G

theorem analyticOnNhd_gM : AnalyticOnNhd ℝ (gM (Y := Y) F) Set.univ := fun p _ =>
  AnalyticAt.pi fun i => analyticOnNhd_evalL (Jg F i) p (Set.mem_univ _)

theorem analyticOnNhd_qM : AnalyticOnNhd ℝ (qM (Y := Y) F ds) Set.univ := by
  intro p _
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.pi fun i => (analyticAt_const.mul
      (analyticOnNhd_evalL (Jg F i) p (Set.mem_univ _)))
  · have h1 : AnalyticAt ℝ (fun p : (Fin m → ℝ) × Ys m Y => fun l => eval (evL p) (Fy F l)) p :=
      AnalyticAt.pi fun l => analyticOnNhd_evalL (Fy F l) p (Set.mem_univ _)
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Y => ℝ).symm.analyticAt _).comp h1

/-! ### The split coordinates -/

/-- The linear isomorphism `(B, D, y) ↦ (B, (D, y))`. -/
def splitLE : (AnVar (Fin m) Y → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) × Ys m Y where
  toFun x := (fun i => x (B i), (fun i => x (D i), WithLp.toLp 2 fun l => x (y l)))
  invFun p := Sum.elim p.1 (Sum.elim p.2.1 fun l => p.2.2 l)
  map_add' x x' := rfl
  map_smul' r x := rfl
  left_inv x := by funext v; rcases v with i | i | l <;> rfl
  right_inv p := rfl

/-- The split coordinates as a continuous linear isomorphism. -/
def splitL : (AnVar (Fin m) Y → ℝ) ≃L[ℝ] (Fin m → ℝ) × Ys m Y :=
  (splitLE (m := m) (Y := Y)).toContinuousLinearEquiv

theorem splitL_apply (x : AnVar (Fin m) Y → ℝ) :
    splitL x = ((fun i => x (B i)), ((fun i => x (D i)), WithLp.toLp 2 fun l => x (y l))) := rfl

theorem eval_shiftAt (s : ℝ) (G : MvPolynomial (Fin m ⊕ Y) ℝ) (x : AnVar (Fin m) Y → ℝ) :
    eval x (shiftAt ℝ s G) = eval (evL (s • (splitL x).1, (splitL x).2)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shiftAt]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, shiftAt, aeval_X] at hp ⊢
    congr 1
    rcases i with i | l
    · simp [evL_apply, splitL_apply]; ring
    · simp [evL_apply, splitL_apply]

/-- **The AN-fields in the split coordinates**: `X_s = (s g(sB, y'), q(sB, y'))`. -/
theorem splitL_anField (s : ℝ) (x : AnVar (Fin m) Y → ℝ) :
    splitL (polyEval (anField F 1 ds s) x) =
      (s • gM F (s • (splitL x).1, (splitL x).2), qM F ds (s • (splitL x).1, (splitL x).2)) := by
  rw [splitL_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [polyEval, anField, eval_shiftAt, gM]
  · funext i
    simp [polyEval, anField, eval_shiftAt, qM]
  · simp only [qM]
    congr 1
    funext l
    simp [polyEval, anField, eval_shiftAt]

/-- The same, read in the original coordinates. -/
theorem anField_eq_split (s : ℝ) (v : Fin m → ℝ) (y' : Ys m Y) :
    splitL (polyEval (anField F 1 ds s) (splitL.symm (v, y'))) =
      (s • gM F (s • v, y'), qM F ds (s • v, y')) := by
  rw [splitL_anField]; simp

/-- **The frozen fields are polynomial in `t`** (blueprint `polynomial` Step N1). -/
theorem hpoly_M (c : ℝ) : HPoly (gM (Y := Y) F) (qM F ds) (OneNeuron.sdeg F ds c) := by
  intro v y'
  set x := splitL.symm (v, y')
  refine ⟨fun k => splitL (polyEval (OneNeuron.Ycoef F ds k) x), fun t => ?_⟩
  have h := anField_eq_split F ds t v y'
  rw [← h, OneNeuron.polyEval_anField_eq_sum F ds c t, Finset.sum_apply, map_sum,
    ← Fin.sum_univ_eq_sum_range (fun k => splitL ((t ^ k • polyEval (OneNeuron.Ycoef F ds k)) x))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

end

end Mix

end Heavy

end ConservationLaws
