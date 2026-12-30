/-
Excluding `(α, β) ≠ 0` at a split: the cases `z₀ = 0` and `q = 1`, and the statement of the case
`z₀ ≠ 0`, `q ≥ 2`.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Theorem
`app-thm:analytic` for polynomials without biases, paragraph "Splitting at a layer of width one",
from "Suppose that this is the case".

After the algebra of the split (`Polynomial.eq_shift_of_split`) the activation is a shifted power
`σ = a (z - z₀)^r + c`, and the two equations `pt-ab` hold with `β ≠ 0`:
`⟨π, ∇_ϑ z_ϑ(x)⟩ = β (z_ϑ(x) - z₀)` and `⟨ν, ∇_s F(ξ; s)⟩ = -r β (ξ - c) F'(ξ; s)`.

* **The case `z₀ = 0`** (`layered.eq_zero_of_shift_zero`). Then `c ≠ 0`, since `σ` is not a
  monomial, and `σ = a z^r + c`. If the tail has a hidden layer, then `⟨ν, ∇_s F(ξ; s)⟩` has only
  exponents `≡ 0` and `F'(ξ; s)` only exponents `≡ r - 1` modulo `r` in `ξ`
  (`expClass_fieldPoly`, `expClass_backSumPoly`), so the second equation forces `β c F' = 0`.
  This replaces the paper's "coefficient of `ξ^{M-1}`".
* **The case `q = 1`** (`layered.mul_eq_zero_of_depth_one`): `z_ϑ(0) = 0` and `⟨π, ∇_ϑ z_ϑ(0)⟩ = 0`,
  so `x = 0` in the first equation gives `β z₀ = 0`.
* **The case `z₀ ≠ 0`, `q ≥ 2`** is the statement `layered.ShiftedSplitExcluded`; it is not proved
  here.
-/
import ConservationLaws.Poly.SplitNet

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open _root_.Polynomial
open scoped Classical RealInnerProductSpace Gradient

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Exponent classes for `σ = a z^r + c` -/

section expClass

variable (hpos : ∀ ℓ, 0 < d ℓ) {s : ℝ[X]} {r : ℕ} {a c : ℝ} (hs : s = C a * X ^ r + C c)
  (θ : (layered d False).Param)
include hpos hs

/-- For `σ = a z^r + c`, the pre-activations of the layer `1` have only exponents `≡ 1`, those of
the layers `≥ 2` only exponents `≡ 0` modulo `r`. -/
theorem expClass_prePoly :
    ∀ n : ℕ, ∀ v : LayeredVertex d, v.1.val = n + 1 →
      ExpClass r (if n = 0 then 1 else 0) (prePoly s θ v) := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [prePoly_eq, ite_eq_left rfl]
    refine ExpClass.sum _ fun b _ => ?_
    by_cases hb : (layered d False).adj b v
    · have hb0 : b.1.val = 0 := by have : b.1.val + 1 = v.1.val := hb; omega
      unfold actPoly
      rw [ite_eq_left ((isInput_iff hpos b).2 hb0)]
      exact ExpClass.C_mul _ ExpClass.X'
    · rw [Graph.weight_of_not_adj θ hb, C_0, zero_mul]; exact ExpClass.zero
  | succ n ih =>
    intro v hv
    rw [prePoly_eq, ite_eq_right (Nat.succ_ne_zero n)]
    refine ExpClass.sum _ fun b _ => ?_
    by_cases hb : (layered d False).adj b v
    · have hb1 : b.1.val = n + 1 := by have : b.1.val + 1 = v.1.val := hb; omega
      unfold actPoly
      rw [ite_eq_right fun hi => by rw [(isInput_iff hpos b).1 hi] at hb1; omega,
        show s.comp (prePoly s θ b) = (C a * X ^ r + C c).comp (prePoly s θ b) from
          congrArg (fun t : ℝ[X] => t.comp (prePoly s θ b)) hs]
      exact ExpClass.C_mul _ (ExpClass.shiftPow_comp a c (ih b hb1))
    · rw [Graph.weight_of_not_adj θ hb, C_0, zero_mul]; exact ExpClass.zero

/-- For `σ = a z^r + c`, the activations of the layers `≥ 1` have only exponents `≡ 0`. -/
theorem expClass_actPoly (b : LayeredVertex d) (hb : 1 ≤ b.1.val) :
    ExpClass r 0 (actPoly s θ b) := by
  unfold actPoly
  rw [ite_eq_right fun hi => by rw [(isInput_iff hpos b).1 hi] at hb; omega,
    show s.comp (prePoly s θ b) = (C a * X ^ r + C c).comp (prePoly s θ b) from
      congrArg (fun t : ℝ[X] => t.comp (prePoly s θ b)) hs]
  exact ExpClass.shiftPow_comp a c (expClass_prePoly hpos hs θ (b.1.val - 1) b (by omega))

variable (hlast : d (Fin.last h) = 1) {o : LayeredVertex d} (ho : o.1 = Fin.last h)
include hlast ho

/-- For `σ = a z^r + c`, the backward values of the layers `≥ 2` have only exponents `≡ 0`. -/
theorem expClass_backPoly :
    ∀ m : ℕ, ∀ v : LayeredVertex d, v.1.val + m = h → 2 ≤ v.1.val →
      ExpClass r 0 (backPoly s θ o v)
  | 0, v, hv, _ => by
    rw [eq_of_last hpos hlast ho v (by omega), backPoly_self, ← C_1]
    exact ExpClass.C' 1
  | m + 1, v, hv, hv2 => by
    have hvo : v ≠ o := fun e => by
      have := congrArg (fun w : LayeredVertex d => w.1.val) e
      simp only [ho, Fin.val_last] at this
      omega
    rw [backPoly_eq s θ hvo]
    have h1 : ExpClass r 0 ((derivative s).comp (prePoly s θ v)) := by
      have := expClass_prePoly hpos hs θ (v.1.val - 1) v (by omega)
      rw [ite_eq_right (by omega)] at this
      rw [show (derivative s).comp (prePoly s θ v)
          = (derivative (C a * X ^ r + C c)).comp (prePoly s θ v) from
        congrArg (fun t => (derivative t).comp _) hs]
      exact (ExpClass.derivative_shiftPow_comp a c this).congr (by simp)
    have h2 : ExpClass r 0 (∑ t, C (Graph.weight θ v t) * backPoly s θ o t) := by
      refine ExpClass.sum _ fun t _ => ?_
      by_cases ht : (layered d False).adj v t
      · have ht' : t.1.val = v.1.val + 1 := by have : v.1.val + 1 = t.1.val := ht; omega
        exact ExpClass.C_mul _ (expClass_backPoly m t (by omega) (by omega))
      · rw [Graph.weight_of_not_adj θ ht, C_0, zero_mul]; exact ExpClass.zero
    exact (h1.mul h2).congr (by simp)

/-- For `σ = a z^r + c` and `h ≥ 2`, the backward values of the layer `1` have only exponents
`≡ r - 1`. -/
theorem expClass_backPoly_one (hh : 2 ≤ h) (v : LayeredVertex d) (hv : v.1.val = 1) :
    ExpClass r (r - 1) (backPoly s θ o v) := by
  have hvo : v ≠ o := fun e => by
    have := congrArg (fun w : LayeredVertex d => w.1.val) e
    simp only [ho, Fin.val_last] at this
    omega
  rw [backPoly_eq s θ hvo]
  have h1 : ExpClass r (1 * (r - 1)) ((derivative s).comp (prePoly s θ v)) := by
    have := expClass_prePoly hpos hs θ 0 v hv
    rw [ite_eq_left rfl] at this
    rw [show (derivative s).comp (prePoly s θ v)
        = (derivative (C a * X ^ r + C c)).comp (prePoly s θ v) from
      congrArg (fun t => (derivative t).comp _) hs]
    exact ExpClass.derivative_shiftPow_comp a c this
  have h2 : ExpClass r 0 (∑ t, C (Graph.weight θ v t) * backPoly s θ o t) := by
    refine ExpClass.sum _ fun t _ => ?_
    by_cases ht : (layered d False).adj v t
    · have ht' : t.1.val = 2 := by have : v.1.val + 1 = t.1.val := ht; omega
      exact ExpClass.C_mul _ (expClass_backPoly hpos hs θ hlast ho (h - 2) t (by omega) (by omega))
    · rw [Graph.weight_of_not_adj θ ht, C_0, zero_mul]; exact ExpClass.zero
  exact (h1.mul h2).congr (by simp)

/-- For `σ = a z^r + c` and `h ≥ 2`, the derivative `F'(ξ) = ∑_t w_{v₀ t} g_t` of the output with
respect to the input has only exponents `≡ r - 1`. -/
theorem expClass_backSumPoly (hh : 2 ≤ h) (v₀ : LayeredVertex d) (hv₀ : v₀.1.val = 0) :
    ExpClass r (r - 1) (backSumPoly s θ o v₀) := by
  refine ExpClass.sum _ fun t _ => ?_
  by_cases ht : (layered d False).adj v₀ t
  · exact ExpClass.C_mul _ (expClass_backPoly_one hpos hs θ hlast ho hh t
      (by have : v₀.1.val + 1 = t.1.val := ht; omega))
  · rw [Graph.weight_of_not_adj θ ht, C_0, zero_mul]; exact ExpClass.zero

/-- For `σ = a z^r + c` and `h ≥ 2`, `⟨w, ∇_θ f_θ(ξ)⟩` has only exponents `≡ 0` in `ξ`. -/
theorem expClass_fieldPoly (hr : 1 ≤ r) (hh : 2 ≤ h) (w : (layered d False).Param) :
    ExpClass r 0 (fieldPoly s θ o w) := by
  refine ExpClass.sum _ fun b _ => ExpClass.sum _ fun v _ => ExpClass.C_mul _ ?_
  by_cases hbv : (layered d False).adj b v
  · rw [ite_eq_left hbv]
    have hbv' : b.1.val + 1 = v.1.val := hbv
    rcases Nat.eq_zero_or_pos b.1.val with hb0 | hb0
    · have hX : actPoly s θ b = X := by
        unfold actPoly; rw [ite_eq_left ((isInput_iff hpos b).2 hb0)]
      rw [hX]
      exact ((expClass_backPoly_one hpos hs θ hlast ho hh v (by omega)).mul ExpClass.X').congr
        (by rw [Nat.sub_add_cancel hr, Nat.mod_self, Nat.zero_mod])
    · exact ((expClass_backPoly hpos hs θ hlast ho (h - v.1.val) v
        (by have := v.1.isLt; omega) (by omega)).mul (expClass_actPoly hpos hs θ b hb0)).congr
          (by simp)
  · rw [ite_eq_right hbv]; exact ExpClass.zero

end expClass

/-! ### The case `z₀ = 0` -/

/-- **The case `z₀ = 0`** (paragraph "Splitting at a layer of width one"). Let `σ = s` have
degree `r ≥ 2` and a nonzero coefficient below `r`, and let `σ = a (X - 0)^r + c`. For a network
`(1, d_1, …, d_{h-1}, 1)` with `h ≥ 2` (the tail, which has a hidden layer), the second equation
`pt-ab`, `⟨ν, ∇_s F(ξ; s)⟩ = -r β (ξ - c) F'(ξ; s)` with `F' ≠ 0`, forces `β = 0`. -/
theorem eq_zero_of_shift_zero (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) (hh : 2 ≤ h)
    {s : ℝ[X]} (hr : 2 ≤ s.natDegree) {p : ℕ} (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    {c : ℝ} (hshape : s = C s.leadingCoeff * (X - C 0) ^ s.natDegree + C c)
    (θ w : (layered d False).Param) (o v₀ : LayeredVertex d) (ho : o.1 = Fin.last h)
    (hv₀ : v₀.1.val = 0) (hB : backSumPoly s θ o v₀ ≠ 0) {β : ℝ}
    (hQ : fieldPoly s θ o w
      = -(C ((s.natDegree : ℝ) * β) * (X - C c) * backSumPoly s θ o v₀)) : β = 0 := by
  have hs : s = C s.leadingCoeff * X ^ s.natDegree + C c := by
    rw [C_0, sub_zero] at hshape; exact hshape
  have hc : c ≠ 0 := by
    rintro rfl
    apply hsp
    rw [hs, C_0, add_zero, coeff_C_mul, coeff_X_pow, ite_eq_right hp.ne, mul_zero]
  have hcl := eq_zero_of_expClass hr (expClass_fieldPoly hpos hs θ hlast ho (by omega) hh w)
    (expClass_backSumPoly hpos hs θ hlast ho hh v₀ hv₀)
    (γ := (s.natDegree : ℝ) * β) (γ' := -((s.natDegree : ℝ) * β * c)) (by
      rw [hQ]; simp only [map_neg, map_mul]; ring)
  rcases hcl with h0 | h0
  · have hr0 : (s.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : s.natDegree ≠ 0)
    have : (s.natDegree : ℝ) * β * c = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact (mul_eq_zero.mp h1).resolve_left hr0
    · exact absurd h1 hc
  · exact absurd h0 hB

/-! ### The case `q = 1` -/

/-- In a network `(d_0, d_1)` of depth one, `z(0) = 0` and `⟨w, ∇_θ z_θ(0)⟩ = 0`. -/
theorem eval_zero_depth_one {k : ℕ} (hk : k = 1) {e : Fin (k + 1) → ℕ} (hpos : ∀ ℓ, 0 < e ℓ)
    (s : ℝ[X])
    (θ w : (layered e False).Param) (o : LayeredVertex e) :
    (prePoly s θ o).eval 0 = 0 ∧ (fieldPoly s θ o w).eval 0 = 0 := by
  have hX : ∀ b : LayeredVertex e, b.1.val = 0 → actPoly s θ b = X := fun b hb => by
    unfold actPoly; rw [ite_eq_left ((isInput_iff hpos b).2 hb)]
  constructor
  · rw [prePoly_eq, eval_finsetSum]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (layered e False).adj b o
    · have hb0 : b.1.val = 0 := by
        have : b.1.val + 1 = o.1.val := hb; have := o.1.isLt; subst hk; omega
      rw [hX b hb0, eval_mul, eval_X, mul_zero]
    · rw [Graph.weight_of_not_adj θ hb, C_0, zero_mul, eval_zero]
  · rw [fieldPoly, eval_finsetSum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hbv : (layered e False).adj b v
    · have hb0 : b.1.val = 0 := by
        have : b.1.val + 1 = v.1.val := hbv; have := v.1.isLt; subst hk; omega
      rw [ite_eq_left hbv, hX b hb0, eval_mul, eval_mul, eval_X, mul_zero, mul_zero]
    · rw [ite_eq_right hbv, mul_zero, eval_zero]

/-- **The case `q = 1`**: if the head has depth one, the first equation `pt-ab`,
`⟨π, ∇_ϑ z_ϑ(x)⟩ = β (z_ϑ(x) - z₀)`, at `x = 0` gives `β z₀ = 0`. -/
theorem mul_eq_zero_of_depth_one {k : ℕ} (hk : k = 1) {e : Fin (k + 1) → ℕ}
    (hpos : ∀ ℓ, 0 < e ℓ) (s : ℝ[X])
    (θ w : (layered e False).Param) (o : LayeredVertex e) {β z₀ : ℝ}
    (hP : fieldPoly s θ o w = C β * (prePoly s θ o - C z₀)) : β * z₀ = 0 := by
  obtain ⟨h1, h2⟩ := eval_zero_depth_one hk hpos s θ w o
  have := congrArg (eval 0) hP
  rw [h2, eval_mul, eval_sub, h1, eval_C, eval_C] at this
  linarith

/-! ### The shift of a shifted power -/

/-- The shift `z₀` of a shifted power `σ = a (X - z₀)^r + c` with `a ≠ 0` and `r ≥ 1` is
determined by `σ` when `r ≥ 2`: `z₀ = -σ_{r-1} / (r σ_r)`. -/
theorem shift_eq {s : ℝ[X]} (hr : 2 ≤ s.natDegree) {z₀ c : ℝ}
    (hs : s = C s.leadingCoeff * (X - C z₀) ^ s.natDegree + C c) :
    z₀ = -s.coeff (s.natDegree - 1) / (s.natDegree * s.leadingCoeff) := by
  have hlc : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hr)
  set r := s.natDegree with hrdef
  set a := s.leadingCoeff with hadef
  have h1 : s.coeff (r - 1) = a * (-z₀ * r) := by
    rw [hs, coeff_add, coeff_C_mul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, coeff_C,
      ite_eq_right (show r - 1 ≠ 0 by omega), add_zero, Nat.sub_sub_self (show 1 ≤ r by omega),
      pow_one, Nat.choose_symm_of_eq_add (show r = (r - 1) + 1 by omega), Nat.choose_one_right]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [h1]
  field_simp

/-- **The case `z₀ ≠ 0`, `q ≥ 2`, as a statement** (the last paragraph of the proof of Theorem
`app-thm:analytic` for polynomials without biases, not proved here). Let `σ = s` be a shifted
power `a (X - z₀)^r + c` with `z₀ ≠ 0`. Let the network `(1, d_1, …, d_{h-1}, 1)` have a layer
`q ≥ 2` of width one with `d_1, …, d_{q-1} ≥ 2`, and let its tail above `q` have a hidden layer.
Then no `C¹` law `H` on a nonempty open set `U` of generic parameters of the split satisfies the
two equations `pt-ab` with `β ≠ 0` at every parameter of `U`:
`⟨π, ∇_ϑ z_ϑ⟩ = β (z_ϑ - z₀)` and `⟨ν, ∇_s F(ξ; s)⟩ = -r β (ξ - c) F'(ξ; s)`, where
`π = ∇_ϑ H`, `ν = ∇_s H`. -/
def ShiftedSplitExcluded (s : ℝ[X]) : Prop :=
  ∀ (h q m : ℕ) (d : Fin (h + 1) → ℕ) (hqm : q + m = h) (hq2 : 2 ≤ q) (hm2 : 2 ≤ m)
    (hpos : ∀ ℓ, 0 < d ℓ), d 0 = 1 → d ⟨q, by omega⟩ = 1 → d (Fin.last h) = 1 →
    (∀ ℓ : Fin (h + 1), 1 ≤ ℓ.val → ℓ.val < q → 2 ≤ d ℓ) →
    ∀ z₀ c : ℝ, z₀ ≠ 0 → s = C s.leadingCoeff * (X - C z₀) ^ s.natDegree + C c →
    ∀ U : Set (layered d False).Param, IsOpen U → U.Nonempty →
    ∀ H : (layered d False).Param → ℝ, ContDiffOn ℝ 1 H U →
    (∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0) →
    (∀ θ ∈ U, SplitGen hqm (by omega) hpos s θ ∧ ∃ β : ℝ, β ≠ 0 ∧
      (splitPolys hqm (by omega) hpos s θ (∇ H θ)).P
        = C β * ((splitPolys hqm (by omega) hpos s θ (∇ H θ)).Z - C z₀) ∧
      (splitPolys hqm (by omega) hpos s θ (∇ H θ)).Q
        = -(C ((s.natDegree : ℝ) * β) * (X - C c)
          * (splitPolys hqm (by omega) hpos s θ (∇ H θ)).B)) →
    False

end layered

end ConservationLaws
