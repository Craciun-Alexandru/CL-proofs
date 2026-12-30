/-
**Labels in `𝒫` and the chain kernel** (Section `an-rad`, paragraph "Paths"; blueprint
blueprint `paths`, Part C, items C1 and C3).

For `σ(z)^m = M(z^m)` the variations which occur in the descent are *labelled* by quadratic
vector fields `Q = (Q₀, Q₁, Q₂)`: a variation `u̇` of a pre-activation `u` has the label `Q` if
`u^{m-1} u̇ = Q(u^m)`, i.e. `u̇ = Q₀ u^{1-m} + Q₁ u + Q₂ u^{1+m}` (the space `𝒫` of C1).

* `Paths.core_identity`: for a neuron `w σ(z)` fed by `z` with weight `w` and weight variation
  `e`, the identity which says that `𝒫` is `σ`-invariant (C1), with the label of the output
  `edgeQ w e P = (e/w) H + (D_{w^m} ∘ M)_* P` (`Mobius.push`).
* `Paths.edge_forward`, `Paths.edge_backward`: the two directions (C2 (i): one predecessor).
* `Paths.exists_edgeQ_eq`: every label is an `edgeQ`, preserving the invariant `InP` (the
  labels lie in the smaller `𝒫` of C1 when `b = 0` or `c = 0`).
* `Paths.quad_eq_zero_of_nonconst`: labels are unique on a nonconstant pre-activation.
* `Paths.chainDU_eq_zero_of_labels` (C3): if the labels along a chain satisfy the edge
  identities, start with `(e₀/w₀) H` and end with `0`, the variation of the chain's output
  vanishes for every input.
-/
import ConservationLaws.Paths.Normal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Roots

namespace ConservationLaws

namespace Paths

open Mobius Polynomial Set Filter
open scoped Topology

variable {σ : ℝ → ℝ} {m : ℕ} {a b c d : ℝ}

/-! ### Algebra of labels -/

theorem quadEval_add (q q' : Fin 3 → ℝ) (Y : ℝ) :
    quadEval (q + q') Y = quadEval q Y + quadEval q' Y := by
  simp only [quadEval, Pi.add_apply]; ring

theorem quadEval_sub (q q' : Fin 3 → ℝ) (Y : ℝ) :
    quadEval (q - q') Y = quadEval q Y - quadEval q' Y := by
  simp only [quadEval, Pi.sub_apply]; ring

theorem quadEval_smul_H (r Y : ℝ) : quadEval (r • H) Y = r * Y := by
  simp [quadEval, H]

theorem quadEval_zero (Y : ℝ) : quadEval 0 Y = 0 := by simp [quadEval]

/-- The label of a neuron `w σ(z)` whose input `z` has the label `P`, for the weight `w` with
variation `e`: `(e/w) H + (D_{w^m} ∘ M)_* P`. -/
noncomputable def edgeQ (m : ℕ) (a b c d w e : ℝ) (P : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (e / w) • H + push (w ^ m * a) (w ^ m * b) c d P

/-- The labels lie in the space `𝒫` of C1: no `z^{1+m}` term if `c = 0`, no `z^{1-m}` term if
`b = 0`. -/
def InP (b c : ℝ) (Q : Fin 3 → ℝ) : Prop := (c = 0 → Q 2 = 0) ∧ (b = 0 → Q 0 = 0)

theorem inP_zero : InP b c 0 := ⟨fun _ => rfl, fun _ => rfl⟩

theorem inP_smul_H (r : ℝ) : InP b c (r • H) := ⟨fun _ => by simp [H], fun _ => by simp [H]⟩

/-- **The identity of C1** (`𝒫` is `σ`-invariant), multiplied out. -/
theorem core_identity (h : MobiusNormal σ m a b c d) {z : ℝ} (hσ : DifferentiableAt ℝ σ z)
    {w : ℝ} (hw : w ≠ 0) (e zd : ℝ) (P : Fin 3 → ℝ) :
    ((w * σ z) ^ (m - 1) * (e * σ z + w * deriv σ z * zd)
        - quadEval (edgeQ m a b c d w e P) ((w * σ z) ^ m)) * (c * z ^ m + d) ^ 2
      = w ^ m * (a * d - b * c) * (z ^ (m - 1) * zd - quadEval P (z ^ m)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := h.one_le; omega⟩
  have hD := h.denom_ne z
  have hΔ : w ^ (k + 1) * a * d - w ^ (k + 1) * b * c ≠ 0 := by
    have : w ^ (k + 1) * a * d - w ^ (k + 1) * b * c = w ^ (k + 1) * (a * d - b * c) := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero _ hw) h.det_ne
  have hY : (w * σ z) ^ (k + 1)
      = (w ^ (k + 1) * a * z ^ (k + 1) + w ^ (k + 1) * b) / (c * z ^ (k + 1) + d) := by
    rw [mul_pow, h.pow_eq]; field_simp
  have hp := push_eval hΔ P hD
  have hdi := h.deriv_identity hσ
  have heq := h.eq z
  simp only [Nat.add_sub_cancel] at hdi ⊢
  unfold edgeQ
  rw [quadEval_add, quadEval_smul_H, hY]
  rw [← hY] at hp ⊢
  have hY' : (w * σ z) ^ (k + 1) * (c * z ^ (k + 1) + d) = w ^ (k + 1) * (a * z ^ (k + 1) + b) := by
    rw [mul_pow, mul_assoc, heq]
  field_simp
  linear_combination (e * (c * z ^ (k + 1) + d)) * hY' - w * hp
    + (w ^ (k + 1) * zd * w) * hdi - (e * w ^ (k + 1) * (c * z ^ (k + 1) + d)) * heq

/-- **C2 (i), forward**: the label of `w σ(z)`. -/
theorem edge_forward (h : MobiusNormal σ m a b c d) {z : ℝ} (hσ : DifferentiableAt ℝ σ z)
    {w : ℝ} (hw : w ≠ 0) (e zd : ℝ) {P : Fin 3 → ℝ} (hP : z ^ (m - 1) * zd = quadEval P (z ^ m)) :
    (w * σ z) ^ (m - 1) * (e * σ z + w * deriv σ z * zd)
      = quadEval (edgeQ m a b c d w e P) ((w * σ z) ^ m) := by
  have := core_identity h hσ hw e zd P
  rw [hP, sub_self, mul_zero] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 (h.denom_ne z)))

/-- **C2 (i), backward**: the label of `z` from the label of `w σ(z)`. -/
theorem edge_backward (h : MobiusNormal σ m a b c d) {z : ℝ} (hσ : DifferentiableAt ℝ σ z)
    {w : ℝ} (hw : w ≠ 0) (e zd : ℝ) {P : Fin 3 → ℝ}
    (hQ : (w * σ z) ^ (m - 1) * (e * σ z + w * deriv σ z * zd)
      = quadEval (edgeQ m a b c d w e P) ((w * σ z) ^ m)) :
    z ^ (m - 1) * zd = quadEval P (z ^ m) := by
  have := core_identity h hσ hw e zd P
  rw [hQ, sub_self, zero_mul] at this
  have hne : w ^ m * (a * d - b * c) ≠ 0 := mul_ne_zero (pow_ne_zero _ hw) h.det_ne
  exact sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hne)

/-- Every label is an `edgeQ` of a label, and the invariant `InP` descends. -/
theorem exists_edgeQ_eq (h : MobiusNormal σ m a b c d) {w : ℝ} (hw : w ≠ 0) (e : ℝ)
    {Q : Fin 3 → ℝ} (hQ : InP b c Q) : ∃ P, InP b c P ∧ edgeQ m a b c d w e P = Q := by
  set R := Q - (e / w) • H
  have hΔ : d * (w ^ m * a) - -(w ^ m * b) * -c ≠ 0 := by
    have : d * (w ^ m * a) - -(w ^ m * b) * -c = w ^ m * (a * d - b * c) := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero _ hw) h.det_ne
  refine ⟨push d (-(w ^ m * b)) (-c) (w ^ m * a) R, ⟨fun hc => ?_, fun hb => ?_⟩, ?_⟩
  · have hR2 : R 2 = 0 := by
      simp only [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hQ.1 hc]; simp [H]
    rw [push_two, hc, hR2]; ring
  · have hR0 : R 0 = 0 := by
      simp only [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hQ.2 hb]; simp [H]
    rw [push_zero, hb, hR0]; ring
  · have := push_inv hΔ R
    simp only [neg_neg] at this
    rw [edgeQ, this]
    simp [R]

/-! ### Uniqueness of labels -/

/-- An analytic function which is constant on a nondegenerate interval is constant. -/
theorem eq_of_const_on_uIcc {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {p q C : ℝ} (hpq : p ≠ q)
    (hC : ∀ z ∈ uIcc p q, f z = C) (z : ℝ) : f z = C := by
  have hmid : (p + q) / 2 ∈ Ioo (min p q) (max p q) := by
    constructor
    · rcases lt_or_gt_of_ne hpq with h | h
      · rw [min_eq_left h.le]; linarith
      · rw [min_eq_right h.le]; linarith
    · rcases lt_or_gt_of_ne hpq with h | h
      · rw [max_eq_right h.le]; linarith
      · rw [max_eq_left h.le]; linarith
  have hev : f =ᶠ[𝓝 ((p + q) / 2)] fun _ => C := by
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with y hy
    exact hC y (Ioo_subset_Icc_self hy)
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ _) hev (mem_univ z)

/-- A continuous nonconstant function takes every value between two of its values. -/
theorem uIcc_subset_range {g : ℝ → ℝ} (hg : Continuous g) (x₁ x₂ : ℝ) :
    uIcc (g x₁) (g x₂) ⊆ range g := by
  intro y hy
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hg.continuousOn hy
  exact ⟨x, hx⟩

/-- `σ ∘ g` is not constant if `g` is continuous and not constant and `σ` is analytic and not
constant. -/
theorem nonconst_comp {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hfc : ∃ z₁ z₂, f z₁ ≠ f z₂)
    (hg : Continuous g) {x₁ x₂ : ℝ} (hx : g x₁ ≠ g x₂) : ∃ y₁ y₂, f (g y₁) ≠ f (g y₂) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z₁, z₂, hz⟩ := hfc
  have hC : ∀ z ∈ uIcc (g x₁) (g x₂), f z = f (g x₁) := by
    intro z hz'
    obtain ⟨y, rfl⟩ := uIcc_subset_range hg x₁ x₂ hz'
    exact hcon y x₁
  exact hz ((eq_of_const_on_uIcc hf hx hC z₁).trans (eq_of_const_on_uIcc hf hx hC z₂).symm)

/-- **Uniqueness of labels**: if `Q(g^m) = 0` along a continuous nonconstant `g`, then `Q = 0`. -/
theorem quad_eq_zero_of_nonconst (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) {x₁ x₂ : ℝ}
    (hx : g x₁ ≠ g x₂) {q : Fin 3 → ℝ} (hq : ∀ x, quadEval q (g x ^ m) = 0) : q = 0 := by
  let p : ℝ[X] := C (q 0) + C (q 1) * X ^ m + C (q 2) * X ^ (2 * m)
  have hev : ∀ z, p.eval z = quadEval q (z ^ m) := fun z => by
    simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, quadEval]
    ring
  have hp : p = 0 := by
    refine p.eq_zero_of_infinite_isRoot ?_
    refine Set.Infinite.mono (fun z hz => ?_) (Set.Icc_infinite (min_lt_max.mpr hx))
    obtain ⟨y, rfl⟩ := uIcc_subset_range hg x₁ x₂ hz
    show p.IsRoot (g y)
    rw [IsRoot, hev]
    exact hq y
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) hp
  have h1 := congrArg (fun p : ℝ[X] => p.coeff m) hp
  have h2 := congrArg (fun p : ℝ[X] => p.coeff (2 * m)) hp
  have hm0 : m ≠ 0 := by omega
  have h2m : 2 * m ≠ 0 := by omega
  have hm2 : m ≠ 2 * m := by omega
  simp only [p, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_zero] at h0 h1 h2
  simp only [hm0, h2m, hm2, Ne.symm hm2, if_false, if_true, Ne.symm hm0, Ne.symm h2m] at h0 h1 h2
  ext i
  fin_cases i <;> simp_all

theorem quad_eq_of_nonconst (hm : 1 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) {x₁ x₂ : ℝ}
    (hx : g x₁ ≠ g x₂) {q q' : Fin 3 → ℝ}
    (hq : ∀ x, quadEval q (g x ^ m) = quadEval q' (g x ^ m)) : q = q' :=
  sub_eq_zero.mp (quad_eq_zero_of_nonconst hm hg hx fun x => by rw [quadEval_sub, hq, sub_self])

/-! ### C3: the chain kernel from labels -/

/-- **Labels along a chain** (C3). If `Q₀ = (e₀/w₀) H` and `Q_{k+1} = edgeQ w_{k+1} e_{k+1} Q_k`,
then `u_k^{m-1} u̇_k = Q_k(u_k^m)` along the chain, for every input. -/
theorem chain_labels (h : MobiusNormal σ m a b c d) (hσ : Differentiable ℝ σ) {w e : ℕ → ℝ}
    (hw : ∀ k, w k ≠ 0) {Q : ℕ → Fin 3 → ℝ} {n : ℕ} (hQ0 : Q 0 = (e 0 / w 0) • H)
    (hQs : ∀ k, k + 1 ≤ n → Q (k + 1) = edgeQ m a b c d (w (k + 1)) (e (k + 1)) (Q k))
    (x : ℝ) : ∀ k, k ≤ n →
      chainU σ w x k ^ (m - 1) * chainDU σ w e x k = quadEval (Q k) (chainU σ w x k ^ m) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have := h.one_le; omega⟩
    rw [hQ0, quadEval_smul_H]
    simp only [chainU, chainDU, hj, Nat.add_sub_cancel]
    field_simp [hw 0]
    ring
  | succ k ih =>
    intro hk
    rw [hQs k hk]
    simp only [chainU, chainDU]
    exact edge_forward h (hσ _) (hw (k + 1)) _ _ (ih (by omega))

theorem continuous_chainU (hσ : Continuous σ) (w : ℕ → ℝ) :
    ∀ k, Continuous fun x => chainU σ w x k
  | 0 => by simp only [chainU]; fun_prop
  | k + 1 => by
    simp only [chainU]
    exact continuous_const.mul (hσ.comp (continuous_chainU hσ w k))

theorem analytic_chainU (hσ : AnalyticOnNhd ℝ σ univ) (w : ℕ → ℝ) :
    ∀ k, AnalyticOnNhd ℝ (fun x => chainU σ w x k) univ
  | 0 => fun x _ => by simp only [chainU]; exact analyticAt_const.mul analyticAt_id
  | k + 1 => fun x _ => by
    simp only [chainU]
    exact analyticAt_const.mul ((hσ _ (mem_univ _)).comp (analytic_chainU hσ w k x (mem_univ _)))

theorem continuous_chainDU (hσ : Continuous σ) (hσ' : Continuous (deriv σ)) (w e : ℕ → ℝ) :
    ∀ k, Continuous fun x => chainDU σ w e x k
  | 0 => by simp only [chainDU]; fun_prop
  | k + 1 => by
    simp only [chainDU]
    have h1 := continuous_chainU hσ w k
    have h2 := continuous_chainDU hσ hσ' w e k
    exact (continuous_const.mul (hσ.comp h1)).add
      ((continuous_const.mul (hσ'.comp h1)).mul h2)

/-- The chain with nonzero weights is not constant in its input. -/
theorem chainU_nonconst (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    {w : ℕ → ℝ} (hw : ∀ k, w k ≠ 0) : ∀ k, ∃ x₁ x₂, chainU σ w x₁ k ≠ chainU σ w x₂ k
  | 0 => ⟨0, 1, by simp only [chainU, mul_zero, mul_one]; exact (hw 0).symm⟩
  | k + 1 => by
    have hc : Continuous σ := continuousOn_univ.mp hσ.continuousOn
    obtain ⟨x₁, x₂, hx⟩ := chainU_nonconst hσ hσc hw k
    obtain ⟨y₁, y₂, hy⟩ := nonconst_comp hσ hσc (continuous_chainU hc w k) hx
    refine ⟨y₁, y₂, fun h => hy ?_⟩
    simp only [chainU] at h
    exact mul_left_cancel₀ (hw (k + 1)) h

/-- **C3**: if the labels along a chain satisfy the edge identities, start with `(e₀/w₀) H` and
the label of the neuron `n` is `0`, the variation of `u_n` vanishes for every input. -/
theorem chainDU_eq_zero_of_labels (h : MobiusNormal σ m a b c d)
    (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂) {w e : ℕ → ℝ}
    (hw : ∀ k, w k ≠ 0) {Q : ℕ → Fin 3 → ℝ} (hQ0 : Q 0 = (e 0 / w 0) • H)
    {n : ℕ} (hQs : ∀ k, k + 1 ≤ n → Q (k + 1) = edgeQ m a b c d (w (k + 1)) (e (k + 1)) (Q k))
    (hQn : Q n = 0) (x : ℝ) : chainDU σ w e x n = 0 := by
  have hc : Continuous σ := continuousOn_univ.mp hσ.continuousOn
  have hc' : Continuous (deriv σ) := continuousOn_univ.mp hσ.deriv.continuousOn
  have hd : Differentiable ℝ σ := fun z => (hσ z (mem_univ z)).differentiableAt
  have hz : ∀ x, chainU σ w x n ^ (m - 1) * chainDU σ w e x n = 0 := fun x => by
    rw [chain_labels h hd hw hQ0 hQs x n le_rfl, hQn, quadEval_zero]
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 x, chainDU σ w e y n ≠ 0 :=
    (continuous_chainDU hc hc' w e n).continuousAt.eventually_ne hne
  have hf0 : (fun y => chainU σ w y n) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev] with y hy
    exact (pow_eq_zero_iff'.mp ((mul_eq_zero.mp (hz y)).resolve_right hy)).1
  have hall := (analytic_chainU hσ w n).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x) hf0
  obtain ⟨x₁, x₂, hx⟩ := chainU_nonconst hσ hσc hw n
  exact hx ((hall (mem_univ x₁)).trans (hall (mem_univ x₂)).symm)

end Paths

end ConservationLaws
