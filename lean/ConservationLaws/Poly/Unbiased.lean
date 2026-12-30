/-
**P2** of the blueprint `polynomial` in the case `σ''(0) ≠ 0`: a real polynomial activation
of degree `≥ 2` with `σ'(0) ≠ 0` and `σ''(0) ≠ 0` has full Lie rank at some parameter of every
scalar architecture without biases (`fullRankScalar_unbiased_second`).

The proof is that of P1 (`PolyMain.fullRankScalar_biased`) with the witness of Step N5 at the
bias `β = 0` (`exists_witness_unbiased`). The condition `K(S₀) ≠ 0` is obtained by scaling the
first row of the chain tail by `c > 0`: `S₀ = c s σ(0)`. If `σ(0) = 0` then `K(0) = σ'(0)^(h-1)`;
otherwise `c ↦ K(c s σ(0))` is a nonzero polynomial. Lemma R only excludes `σ = a z^n + σ(0)`
without biases, which has `σ'(0) = 0` for `n ≥ 2`.
-/
import ConservationLaws.Poly.Main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyUnbiased

open PolySplit PolyNet PolyRead PolyChain PolyWitness Module Polynomial AnalyticStatement
open scoped Classical ContDiff

theorem Q_eval_zero (P : ℝ[X]) (hP0 : P.eval 0 = 0) (k : ℕ) : (Q P k).eval 0 = 0 := by
  induction k with
  | zero => simp [Q]
  | succ k ih => rw [Q, eval_comp, ih, hP0]

theorem Kc_eval_zero (P : ℝ[X]) (hP0 : P.eval 0 = 0) (h1 : (derivative P).eval 0 ≠ 0) (h k : ℕ) :
    (Kc P h k).eval 0 ≠ 0 := by
  rw [Kc, eval_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [eval_comp, Q_eval_zero P hP0]
  exact h1

/-- A shifted power centered at `0` has `σ'(0) = 0`. -/
theorem not_power_at_zero (P : ℝ[X]) (hn2 : 2 ≤ P.natDegree) (h1 : (derivative P).eval 0 ≠ 0) :
    P ≠ C P.leadingCoeff * (X - C 0) ^ P.natDegree + C (P.eval 0) := by
  intro e
  apply h1
  rw [e]
  obtain ⟨m, hm⟩ : ∃ m, P.natDegree = m + 1 := ⟨P.natDegree - 1, by omega⟩
  rw [hm]
  have hm0 : m ≠ 0 := by omega
  simp [derivative_mul, hm0]

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop} (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
  (hh : 0 < h) (P : ℝ[X])

include hd in
/-- The scale of the first row: `c > 0` with `K(S₀) ≠ 0` at the bias `0`. -/
theorem exists_scale (hn2 : 2 ≤ P.natDegree) (h1 : (derivative P).eval 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (Kc P h 0).eval (S0 (d := d) P c 0) ≠ 0 := by
  set s : ℝ := ∑ j : Fin (dt d 0), (((j : ℕ) : ℝ) + 1) with hsdef
  have hS : ∀ c, S0 (d := d) P c 0 = c * (s * P.eval 0) := fun c => by
    rw [S0, hsdef, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [av]; ring
  by_cases hP0 : P.eval 0 = 0
  · exact ⟨1, one_pos, by rw [hS, hP0, mul_zero, mul_zero]; exact Kc_eval_zero P hP0 h1 h 0⟩
  · have hs : s ≠ 0 := by
      apply ne_of_gt
      exact Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, dt_pos hd 0⟩, Finset.mem_univ _⟩
    set q : ℝ[X] := (Kc P h 0).comp (C (s * P.eval 0) * X) with hq
    have hq0 : q ≠ 0 := by
      intro hc
      rcases comp_eq_zero_iff.mp hc with h4 | ⟨-, h4⟩
      · exact Kc_ne_zero P hn2 h 0 h4
      · have := congrArg natDegree h4
        rw [natDegree_C, natDegree_C_mul_X _ (mul_ne_zero hs hP0)] at this
        exact one_ne_zero this
    have hfin : {c : ℝ | q.IsRoot c}.Finite := Polynomial.finite_setOf_isRoot hq0
    obtain ⟨c, hc, hcr⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff hfin).nonempty
    refine ⟨c, hc, fun e => hcr ?_⟩
    show q.IsRoot c
    rw [IsRoot, hq, eval_comp, eval_mul, eval_C, eval_X, mul_comm, ← hS]
    exact e

/-- **Step N5 without biases** (`σ''(0) ≠ 0`): the witness at the bias `β = 0`. -/
theorem exists_witness_unbiased (hn2 : 2 ≤ P.natDegree) (h1 : (derivative P).eval 0 ≠ 0)
    (h2 : (derivative (derivative P)).eval 0 ≠ 0) :
    ∃ y : Yt d wb, Kry hd hd0 hh P y ∧ Gne hd P y.2 := by
  obtain ⟨c, hc, hK⟩ := exists_scale (h := h) (d := d) hd P hn2 h1
  exact ⟨ystar c 0, kry_ystar hd hd0 hh P c 0 (Or.inr rfl) hc.ne' h1 h2 hK,
    gne_chain hd hh P c hc hn2⟩

/-- The good slow points without biases: a nonempty open set of slow points with a constant
frame and the nondegeneracy conditions of Lemma R, for every architecture. -/
def GoodOpen (wb : Prop) (P : ℝ[X]) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h),
    ∃ U : Set (Yt d wb), IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, Frm hd hd0 hh P y ∧ Gne hd P y.2

/-- P2 from the good slow points: induction on the depth with Step N4. -/
theorem fullRankScalar_unbiased_of_good (hn2 : 2 ≤ P.natDegree)
    (h1 : (derivative P).eval 0 ≠ 0) (hgood : GoodOpen False P) :
    FullRankScalar False (fun z => P.eval z) := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
  intro d hH hd hd0 hdl
  obtain ⟨h, rfl⟩ : ∃ h, H = h + 1 := ⟨H - 1, by omega⟩
  have hh : 0 < h := by omega
  have htail : ∃ ϑ : (layered (dt d) False).Param,
      ((layered (dt d) False).family (σP P) ∅).lieRank ϑ
        = finrank ℝ (layered (dt d) False).Param := by
    by_cases h1 : h = 1
    · subst h1
      exact ⟨0, PolyBase.lieRank_one_layer (dt_pos hd) _ (Polynomial.differentiable P) 0⟩
    · obtain ⟨θ', hθ'⟩ := ih h (by omega) (layered.sc (dt d)) (by omega)
        (layered.sc_pos (dt_pos hd)) (layered.sc_zero _) (layered.sc_last _)
      exact layered.exists_fullRank_of_scalar (dt d) (dt_pos hd) hh False (analyticOnNhd_poly P)
        θ' hθ'
  refine PolyStep.exists_fullRank_step_of_open hd hd0 hh P hdl hn2 (fun z₀ hz => ?_)
    (hgood h d hd hd0 hh) htail
  rcases hz with hz | rfl
  · exact hz.elim
  · exact not_power_at_zero P hn2 h1

/-- With `σ''(0) ≠ 0` the Krylov condition gives the good slow points. -/
theorem goodOpen_second (hn2 : 2 ≤ P.natDegree) (h1 : (derivative P).eval 0 ≠ 0)
    (h2 : (derivative (derivative P)).eval 0 ≠ 0) : GoodOpen wb P := by
  intro h d hd hd0 hh
  have hg : ContDiff ℝ ∞ (gN (wb := wb) hd hd0 hh (σP P)) :=
    (analyticOnNhd_gN (wb := wb) hd hd0 hh P).contDiff
  exact ⟨{y | Kry hd hd0 hh P y ∧ Gne hd P y.2},
    (isOpen_krylov hg).inter (PolyStep.isOpen_Gne hd P),
    exists_witness_unbiased hd hd0 hh P hn2 h1 h2,
    fun y hy => ⟨frm_of_kry hd hd0 hh P y hy.1, hy.2⟩⟩

/-- **P2 when `σ''(0) ≠ 0`** (paper: Section `an-fast`, the polynomial case of the main theorem
`an-main` without biases, with first nonlinear Taylor degree `s = 2`). Let `P` be a real
polynomial of degree `≥ 2` with `P'(0) ≠ 0` and `P''(0) ≠ 0`. Then every scalar layered
architecture `(1, d_1, …, d_{h-1}, 1)`, `h ≥ 2`, without biases reaches full Lie rank at some
parameter. -/
theorem fullRankScalar_unbiased_second (hn2 : 2 ≤ P.natDegree) (h1 : (derivative P).eval 0 ≠ 0)
    (h2 : (derivative (derivative P)).eval 0 ≠ 0) :
    FullRankScalar False (fun z => P.eval z) :=
  fullRankScalar_unbiased_of_good P hn2 h1 (goodOpen_second P hn2 h1 h2)

/-- **The frame for `s ≥ 3`, without biases** (paper: Section `an-fast`, "Bracketing with
`∇F_s` a total of `s − 2` times by `e` gives a symmetric linear field `Lv`, with `s ≥ 2` the first
nonlinear Taylor degree of the activation"; blueprint Steps N2 and N5 for `s ≥ 3`). For a
polynomial of degree `≥ 2` with `σ'(0) ≠ 0` and `σ''(0) = 0`, every architecture has a nonempty
open set of slow points with a constant frame and the nondegeneracy conditions of Lemma R.
Proved: `PolySWitness.sFrameUnbiased_holds` (`Poly/SWitness.lean`). -/
def SFrameUnbiased : Prop :=
  ∀ P : ℝ[X], 2 ≤ P.natDegree → (derivative P).eval 0 ≠ 0 →
    (derivative (derivative P)).eval 0 = 0 → GoodOpen False P

/-- **P2 from the frame for `s ≥ 3`** (paper: Section `an-fast`). -/
theorem fullRankScalar_unbiased (hS : SFrameUnbiased) (hn2 : 2 ≤ P.natDegree)
    (h1 : (derivative P).eval 0 ≠ 0) : FullRankScalar False (fun z => P.eval z) := by
  by_cases h2 : (derivative (derivative P)).eval 0 = 0
  · exact fullRankScalar_unbiased_of_good P hn2 h1 (hS P hn2 h1 h2)
  · exact fullRankScalar_unbiased_second P hn2 h1 h2

end PolyUnbiased

end ConservationLaws
