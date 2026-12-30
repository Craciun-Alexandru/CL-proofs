/-
**The exponential network along a line** (for Theorem `app-thm:exp`,
sections/appendix/g-other.tex).

For `σ(z) = c e^{γ z}` (`c, γ ≠ 0`) and an architecture `d = (d_0, …, d_h)` we use the explicit
parameter `θexp` (all biases zero):
* `W_1[k, i] = (k + 1)/γ` if `i = 0`, and `0` otherwise;
* `W_m[k, i] = (k + 1)/(γ c)` for `2 ≤ m ≤ h - 1`;
* `W_h[k, i] = 1`.
Along the line `x(t) = x_0 + t e` (`e` the first unit vector, `s = x_0[0]`) we get
`γ u^m_k = (k + 1) V_m(t)` and `a^m_k = c Y_m^{k+1}` (`pre_line`, `act_line`), with the tower of
`ExpKernel/Tower.lean`; the variations `\dot u^m_k` lie in the classes `C_{m-1}` (`dpre_inC`); and
the Step `ℓ` of Lemma `app-lem:peel` holds on each such line (`step_line`).

Difference from the paper: the paper takes a *generic* parameter (rows of the `W_m` linearly
independent over `ℚ`) and proves the algebraic independence of `t` and all `a^m_i` along suitable
lines by the theorem of Ax (Lemma `app-lem:exp-indep`). Here the parameter is explicit (its rows
are even proportional), and only the *linear* independence of `1, a^ℓ_1, …, a^ℓ_{d_ℓ}` over the
class `C_{ℓ-1}` is proved, by comparing growth as `t → ∞` (`ExpTower.indep`). That is all that the
Step `ℓ` uses.
-/
import ConservationLaws.ExpKernel.Tower
import ConservationLaws.Peel
import ConservationLaws.TwoLayer.Network

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace ExpNet

open scoped Classical
open Finset Filter ExpTower

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The weights of `θexp`. -/
noncomputable def wexp (c γ : ℝ) : LayeredVertex d → LayeredVertex d → ℝ := fun a v =>
  if v.1.val = h then 1
  else if v.1.val = 1 then (if a.2.val = 0 then ((v.2.val : ℝ) + 1) / γ else 0)
  else ((v.2.val : ℝ) + 1) / (γ * c)

/-- **The explicit parameter** `θexp`: weights `wexp`, all biases zero. -/
noncomputable def θexp (c γ : ℝ) : (layered d wb).Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => wexp c γ e.1.1 e.1.2
    | Sum.inr _ => 0

theorem weight_θexp (c γ : ℝ) (a v : LayeredVertex d) :
    Graph.weight (θexp (wb := wb) c γ) a v = if (layered d wb).adj a v then wexp c γ a v else 0 := by
  unfold Graph.weight
  split_ifs <;> simp [θexp]

theorem weight_θexp_of (c γ : ℝ) {a v : LayeredVertex d} (hadj : a.1.val + 1 = v.1.val) :
    Graph.weight (θexp (wb := wb) c γ) a v = wexp c γ a v := by
  rw [weight_θexp]; exact if_pos (c := (layered d wb).adj a v) hadj

theorem bias_θexp (c γ : ℝ) (v : LayeredVertex d) : Graph.bias (θexp (wb := wb) c γ) v = 0 := by
  unfold Graph.bias
  split_ifs <;> simp [θexp]

/-- The layer `0`. -/
def L0 : Fin (h + 1) := ⟨0, Nat.succ_pos h⟩

/-- The input `0`. -/
def i0 (hd : ∀ ℓ, 0 < d ℓ) : (layered d wb).Input :=
  ⟨⟨L0, ⟨0, hd _⟩⟩, (layered.isInput_iff hd _).mpr rfl⟩

/-- The line `x_0 + t e`, `e` the first unit vector. -/
noncomputable def line (hd : ∀ ℓ, 0 < d ℓ) (x0 : (layered d wb).Input → ℝ) (t : ℝ) :
    (layered d wb).Input → ℝ :=
  fun i => x0 i + t * (if i = i0 hd then 1 else 0)

/-- The activation `σ(z) = c e^{γ z}`. -/
noncomputable abbrev σe (c γ : ℝ) : ℝ → ℝ := fun z => c * Real.exp (γ * z)

theorem deriv_σe (c γ z : ℝ) : deriv (σe c γ) z = γ * σe c γ z := by
  have : HasDerivAt (σe c γ) (c * (Real.exp (γ * z) * (γ * 1))) z :=
    (((hasDerivAt_id z).const_mul γ).exp).const_mul c
  rw [this.deriv]; simp only [σe]; ring

theorem admissible_all (c γ : ℝ) (θ : (layered d wb).Param) (x : (layered d wb).Input → ℝ) :
    x ∈ (layered d wb).admissible (σe c γ) ∅ θ := fun _ _ => Set.notMem_empty _

theorem hK_σe (c γ : ℝ) : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (σe c γ) z := fun _ _ =>
  ((differentiableAt_id.const_mul γ).exp).const_mul c

/-- **The layered recursion of the variation** (`app-eq:var`) for `σ = c e^{γ z}`. -/
theorem dpre_layer (hd : ∀ ℓ, 0 < d ℓ) (c γ : ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (ξ : (layered d wb).Param) {ℓ' ℓ : Fin (h + 1)}
    (hℓ : ℓ'.val + 1 = ℓ.val) (k : Fin (d ℓ)) :
    (layered d wb).dpre (σe c γ) θ x ξ ⟨ℓ, k⟩
      = ∑ j : Fin (d ℓ'), (Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (layered d wb).act (σe c γ) θ x ⟨ℓ', j⟩
          + Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (if ℓ'.val = 0 then 0 else
            γ * (layered d wb).act (σe c γ) θ x ⟨ℓ', j⟩
              * (layered d wb).dpre (σe c γ) θ x ξ ⟨ℓ', j⟩))
        + Graph.bias ξ ⟨ℓ, k⟩ := by
  rw [Graph.dpre_eq_of_admissible (hK_σe c γ) (admissible_all c γ θ x), Fintype.sum_sigma]
  congr 1
  rw [Finset.sum_eq_single ℓ' (fun m _ hm => ?_) (fun hm => absurd (Finset.mem_univ _) hm)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hadj : (layered d wb).adj ⟨ℓ', j⟩ ⟨ℓ, k⟩ := hℓ
    rw [if_pos hadj]
    by_cases h0 : ℓ'.val = 0
    · rw [if_pos ((layered.isInput_iff hd _).mpr h0), if_pos h0]
    · rw [if_neg (fun hi => h0 ((layered.isInput_iff hd _).mp hi)), if_neg h0, deriv_σe,
        layered.act_layer_pos hd _ θ x _ (Nat.pos_of_ne_zero h0)]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hnadj : ¬ (layered d wb).adj ⟨m, j⟩ ⟨ℓ, k⟩ := by
      intro hadj
      have hadj' : m.val + 1 = ℓ.val := hadj
      exact hm (Fin.ext (by omega))
    rw [if_neg hnadj]

theorem line_i0 (hd : ∀ ℓ, 0 < d ℓ) (x0 : (layered d wb).Input → ℝ) (t : ℝ) :
    line hd x0 t (i0 hd) = x0 (i0 hd) + t := by
  simp [line]

/-- **The pre-activations along the line**: `γ u^{n+1}_k = (k + 1) V_{n+1}(t)` for the hidden
layers. -/
theorem pre_line (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (x0 : (layered d wb).Input → ℝ) (t : ℝ) : ∀ n : ℕ, ∀ (ℓ : Fin (h + 1)) (k : Fin (d ℓ)),
    ℓ.val = n + 1 → ℓ.val < h →
    γ * (layered d wb).pre (σe c γ) (θexp c γ) (line hd x0 t) ⟨ℓ, k⟩
      = ((k.val : ℝ) + 1) * V d (x0 (i0 hd)) (n + 1) t := by
  intro n
  induction n with
  | zero =>
    intro ℓ k hℓ hℓh
    have hℓ' : (L0 : Fin (h + 1)).val + 1 = ℓ.val := by simp [L0, hℓ]
    rw [layered.pre_eq_layer _ _ _ hℓ', bias_θexp, add_zero,
      Finset.sum_eq_single (⟨0, hd _⟩ : Fin (d L0))]
    · rw [weight_θexp_of c γ hℓ', layered.act_layer_zero hd _ _ _ _ rfl]
      have hx : (⟨⟨L0, ⟨0, hd _⟩⟩, (layered.isInput_iff hd _).mpr rfl⟩ : (layered d wb).Input)
          = i0 hd := rfl
      rw [hx, line_i0]
      simp only [wexp, show ℓ.val = 1 by omega, show (1 : ℕ) ≠ h by omega, ↓reduceIte]
      rw [show V d (x0 (i0 hd)) (0 + 1) = fun t => t + x0 (i0 hd) from rfl]
      field_simp
      ring
    · intro j _ hj
      rw [weight_θexp_of c γ hℓ']
      simp only [wexp, show ℓ.val = 1 by omega, show (1 : ℕ) ≠ h by omega, ↓reduceIte]
      rw [if_neg (fun h0 => hj (Fin.ext h0)), zero_mul]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  | succ n ih =>
    intro ℓ k hℓ hℓh
    let ℓ' : Fin (h + 1) := ⟨n + 1, by omega⟩
    have hℓ' : ℓ'.val + 1 = ℓ.val := by simp [ℓ', hℓ]
    rw [layered.pre_eq_layer _ _ _ hℓ', bias_θexp, add_zero, V_succ_succ]
    have hact : ∀ j : Fin (d ℓ'), (layered d wb).act (σe c γ) (θexp c γ) (line hd x0 t) ⟨ℓ', j⟩
        = c * Real.exp (V d (x0 (i0 hd)) (n + 1) t) ^ (j.val + 1) := by
      intro j
      rw [layered.act_layer_pos hd _ _ _ _ (by simp [ℓ'])]
      simp only [σe]
      rw [ih ℓ' j rfl (by simp [ℓ']; omega), ← Real.exp_natCast_mul]
      push_cast; ring_nf
    have hw : ∀ j : Fin (d ℓ'), Graph.weight (θexp (wb := wb) c γ) ⟨ℓ', j⟩ ⟨ℓ, k⟩
        = ((k.val : ℝ) + 1) / (γ * c) := by
      intro j
      rw [weight_θexp_of c γ hℓ']
      simp only [wexp, show ℓ.val ≠ h by omega, show ℓ.val ≠ 1 by omega, ↓reduceIte]
    simp only [hact, hw]
    have hdd : dd d (n + 1) = d ℓ' := dd_val d ℓ'
    rw [hdd, ← Fin.sum_univ_eq_sum_range (fun i => Real.exp (V d (x0 (i0 hd)) (n + 1) t) ^ (i + 1)),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

/-- **The activations along the line**: `a^{n+1}_k = c Y_{n+1}^{k+1}`. -/
theorem act_line (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (x0 : (layered d wb).Input → ℝ) (t : ℝ) (n : ℕ) (ℓ : Fin (h + 1)) (k : Fin (d ℓ))
    (hℓ : ℓ.val = n + 1) (hℓh : ℓ.val < h) :
    (layered d wb).act (σe c γ) (θexp c γ) (line hd x0 t) ⟨ℓ, k⟩
      = c * Real.exp (V d (x0 (i0 hd)) (n + 1) t) ^ (k.val + 1) := by
  rw [layered.act_layer_pos hd _ _ _ _ (by simp [hℓ])]
  simp only [σe]
  rw [pre_line hd hc hγ x0 t n ℓ k hℓ hℓh, ← Real.exp_natCast_mul]
  push_cast; ring_nf

/-- The coefficients `c (\dot W_{ℓ}[k, i] + γ W_ℓ[k, i] \dot u^{ℓ'}_i)` of the variation of the
layer `ℓ = ℓ' + 1`, indexed by `i : ℕ`. -/
noncomputable def coefs (hd : ∀ ℓ, 0 < d ℓ) (c γ : ℝ) (x0 : (layered d wb).Input → ℝ)
    (ξ : (layered d wb).Param) (ℓ' ℓ : Fin (h + 1)) (k : Fin (d ℓ)) : ℕ → ℝ → ℝ :=
  fun i t => if hi : i < d ℓ' then
    c * (Graph.weight ξ ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩ + γ * Graph.weight (θexp (wb := wb) c γ) ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩
      * (layered d wb).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ', ⟨i, hi⟩⟩)
  else 0

/-- **The variation of a layer above a hidden layer**, along the line:
`\dot u^ℓ_k = \dot b_{ℓ,k} + ∑_i Y_{n+1}^{i+1} c (\dot W + γ W \dot u^{n+1}_i)`. -/
theorem dpre_line (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (x0 : (layered d wb).Input → ℝ) (ξ : (layered d wb).Param) (t : ℝ) (n : ℕ)
    {ℓ' ℓ : Fin (h + 1)} (hℓ' : ℓ'.val = n + 1) (hℓ : ℓ'.val + 1 = ℓ.val) (k : Fin (d ℓ)) :
    (layered d wb).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ, k⟩
      = Graph.bias ξ ⟨ℓ, k⟩ + ∑ i ∈ range (dd d (n + 1)),
          Real.exp (V d (x0 (i0 hd)) (n + 1) t) ^ (i + 1) * coefs hd c γ x0 ξ ℓ' ℓ k i t := by
  have hℓh : ℓ'.val < h := by have := ℓ.isLt; omega
  rw [dpre_layer hd c γ _ _ ξ hℓ k, add_comm]
  congr 1
  have hdd : dd d (n + 1) = d ℓ' := by rw [← hℓ']; exact dd_val d ℓ'
  rw [hdd, ← Fin.sum_univ_eq_sum_range (fun i => Real.exp (V d (x0 (i0 hd)) (n + 1) t) ^ (i + 1)
    * coefs hd c γ x0 ξ ℓ' ℓ k i t)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [coefs, j.isLt, ↓reduceDIte, Fin.eta, if_neg (show ℓ'.val ≠ 0 by omega),
    act_line hd hc hγ x0 t n ℓ' j hℓ' hℓh]
  ring

/-- **The variations lie in the classes `C_n`**: `t ↦ \dot u^{n+1}_k(x(t)) ∈ C_n`. -/
theorem dpre_inC (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (x0 : (layered d wb).Input → ℝ) (ξ : (layered d wb).Param) : ∀ n : ℕ,
    ∀ (ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ.val = n + 1 →
    InC d (x0 (i0 hd)) n fun t => (layered d wb).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ, k⟩ := by
  intro n
  induction n with
  | zero =>
    intro ℓ k hℓ
    have hℓ' : (L0 : Fin (h + 1)).val + 1 = ℓ.val := by simp [L0, hℓ]
    refine ⟨Graph.weight ξ ⟨L0, ⟨0, hd _⟩⟩ ⟨ℓ, k⟩,
      ∑ j : Fin (d L0), Graph.weight ξ ⟨L0, j⟩ ⟨ℓ, k⟩
        * x0 ⟨⟨L0, j⟩, (layered.isInput_iff hd _).mpr rfl⟩ + Graph.bias ξ ⟨ℓ, k⟩, fun t => ?_⟩
    beta_reduce
    rw [dpre_layer hd c γ _ _ ξ hℓ' k]
    simp only [show (L0 : Fin (h + 1)).val = 0 from rfl, ↓reduceIte, mul_zero, add_zero]
    rw [← add_assoc]
    congr 1
    have hact0 : ∀ j : Fin (d L0), (layered d wb).act (σe c γ) (θexp c γ) (line hd x0 t) ⟨L0, j⟩
        = line hd x0 t ⟨⟨L0, j⟩, (layered.isInput_iff hd _).mpr rfl⟩ :=
      fun j => layered.act_layer_zero hd _ _ _ _ rfl
    simp only [hact0, line, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single (⟨0, hd _⟩ : Fin (d L0))]
    · simp [i0]
    · intro j _ hj
      have : (⟨⟨L0, j⟩, (layered.isInput_iff hd _).mpr rfl⟩ : (layered d wb).Input) ≠ i0 hd := by
        intro e
        apply hj
        have := congrArg (fun v : (layered d wb).Input => v.1.2.val) e
        exact Fin.ext (by simpa [i0] using this)
      simp [this]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  | succ n ih =>
    intro ℓ k hℓ
    let ℓ' : Fin (h + 1) := ⟨n + 1, by omega⟩
    have hℓ' : ℓ'.val + 1 = ℓ.val := by simp [ℓ', hℓ]
    refine ⟨Graph.bias ξ ⟨ℓ, k⟩, coefs hd c γ x0 ξ ℓ' ℓ k, fun i => ?_,
      fun t => dpre_line hd hc hγ x0 ξ t n rfl hℓ' k⟩
    by_cases hi : i < d ℓ'
    · have := InC.affine d (x0 (i0 hd)) n (ih ℓ' ⟨i, hi⟩ rfl)
        (c * Graph.weight ξ ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩)
        (c * (γ * Graph.weight (θexp (wb := wb) c γ) ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩))
      refine (funext fun t => ?_ : _ = coefs hd c γ x0 ξ ℓ' ℓ k i) ▸ this
      simp only [coefs, hi, ↓reduceDIte]
      ring
    · have : coefs hd c γ x0 ξ ℓ' ℓ k i = fun _ => 0 := by
        funext t; simp [coefs, hi]
      rw [this]
      exact InC.const d _ n 0

/-- **The Step `ℓ` of Lemma `app-lem:peel` for `σ = c e^{γ z}` on a line** (equation
`app-eq:exp-step` with `s = 0`): if `\dot u^{ℓ}_k ≡ 0` along the line for the layer `ℓ = ℓ' + 1`
above the hidden layer `ℓ'`, then `\dot b_{ℓ,k} = 0` and
`\dot W_ℓ[k, i] + γ W_ℓ[k, i] \dot u^{ℓ'}_i ≡ 0` along the line. -/
theorem step_line (hd : ∀ ℓ, 0 < d ℓ) {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0)
    (x0 : (layered d wb).Input → ℝ) (ξ : (layered d wb).Param) {ℓ' ℓ : Fin (h + 1)}
    (hℓ'0 : 0 < ℓ'.val) (hℓ : ℓ'.val + 1 = ℓ.val) (k : Fin (d ℓ)) (b0 : ℝ)
    (h0 : ∀ t, (layered d wb).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ, k⟩ = b0) :
    Graph.bias ξ ⟨ℓ, k⟩ = b0 ∧ ∀ (i : Fin (d ℓ')) (t : ℝ),
      Graph.weight ξ ⟨ℓ', i⟩ ⟨ℓ, k⟩ + γ * Graph.weight (θexp (wb := wb) c γ) ⟨ℓ', i⟩ ⟨ℓ, k⟩
        * (layered d wb).dpre (σe c γ) (θexp c γ) (line hd x0 t) ξ ⟨ℓ', i⟩ = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ'.val = n + 1 := ⟨ℓ'.val - 1, by omega⟩
  have hg : ∀ i, InC d (x0 (i0 hd)) n (coefs hd c γ x0 ξ ℓ' ℓ k i) := by
    intro i
    by_cases hi : i < d ℓ'
    · have := InC.affine d (x0 (i0 hd)) n (dpre_inC hd hc hγ x0 ξ n ℓ' ⟨i, hi⟩ hn)
        (c * Graph.weight ξ ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩)
        (c * (γ * Graph.weight (θexp (wb := wb) c γ) ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩))
      refine (funext fun t => ?_ : _ = coefs hd c γ x0 ξ ℓ' ℓ k i) ▸ this
      simp only [coefs, hi, ↓reduceDIte]
      ring
    · have : coefs hd c γ x0 ξ ℓ' ℓ k i = fun _ => 0 := by
        funext t; simp [coefs, hi]
      rw [this]
      exact InC.const d _ n 0
  have hev : ∀ᶠ t in atTop, (Graph.bias ξ ⟨ℓ, k⟩ - b0) + ∑ i ∈ range (dd d (n + 1)),
      Real.exp (V d (x0 (i0 hd)) (n + 1) t) ^ (i + 1) * coefs hd c γ x0 ξ ℓ' ℓ k i t = 0 :=
    Eventually.of_forall fun t => by
      have := h0 t
      rw [dpre_line hd hc hγ x0 ξ t n hn hℓ k] at this
      linarith
  obtain ⟨hb, hz⟩ := indep d (x0 (i0 hd)) hd n hg hev
  have hdd : dd d (n + 1) = d ℓ' := by rw [← hn]; exact dd_val d ℓ'
  refine ⟨by linarith, fun i t => ?_⟩
  have := hz i.val (by rw [hdd]; exact i.isLt) t
  simp only [coefs, i.isLt, ↓reduceDIte, Fin.eta] at this
  exact (mul_eq_zero.mp this).resolve_left hc

end ExpNet

end ConservationLaws
