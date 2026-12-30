/-
The Möbius normal form of Section `an-rad` (sections/appendix/c2-analytic.tex, paragraph
"Paths"; blueprint `paths`, Lemma A1 case 1 and Part E3), and the
identities along a scalar chain.

`MobiusNormal σ m a b c d`: `σ(z)^m = M(z^m)` for all real `z`, with the real Möbius map
`M(t) = (at + b)/(ct + d)`, `ad - bc ≠ 0`, written without division:
`σ(z)^m (c z^m + d) = a z^m + b`. Then `c z^m + d ≠ 0` for every real `z` (`denom_ne`), and
`σ^{m-1} σ' (c z^m + d)² = (ad - bc) z^{m-1}` (`deriv_identity`), which is the identity
`σ' z^{1+km} = σ^{1-m} q_k(σ^m)` of Part C1 of the blueprint in multiplied-out form.

Along a scalar chain `u₀ = w₀ x`, `u_{j+1} = w_{j+1} σ(u_j)` (`chainU`) with the derivative
`u̇_j` in the direction of the weight `w_k` (`chainDU`), the coefficient vector
`P_{k,j}` (`Pnet`: `P_{k,k} = H = Y∂_Y`, `P_{k,j+1} = (D_{w_{j+1}^m} ∘ M)_* P_{k,j}`) satisfies
`w_k u_j^{m-1} u̇_j = P_{k,j}(u_j^m)` (`chain_identity`). This is the realization of the chain in
`PGL₂(ℝ)` (blueprint B1–B2), read from the output side: the derivative of the output in the
direction `w_k` is `w_k⁻¹ f^{1-m} P_k(f^m)` with a quadratic vector field `P_k`.
-/
import ConservationLaws.ForMathlib.MobiusField
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace ConservationLaws

namespace Paths

open Mobius

/-- **The Möbius normal form** (blueprint Lemma A1, case 1): `σ(z)^m = M(z^m)` with the real
Möbius map `M(t) = (at + b)/(ct + d)`, `ad - bc ≠ 0`, `m ≥ 1`, written without division. -/
structure MobiusNormal (σ : ℝ → ℝ) (m : ℕ) (a b c d : ℝ) : Prop where
  one_le : 1 ≤ m
  det_ne : a * d - b * c ≠ 0
  eq : ∀ z, σ z ^ m * (c * z ^ m + d) = a * z ^ m + b

variable {σ : ℝ → ℝ} {m : ℕ} {a b c d : ℝ}

namespace MobiusNormal

/-- The normal form from the hypotheses in the form of `AnalyticStatement.algRadMobiusUnbiased`:
`(c z^m + d) σ(z)^m = a z^m + b`, `ad - bc ≠ 0`, `m ≥ 1`. -/
theorem of_eq (hm : 1 ≤ m) (hΔ : a * d - b * c ≠ 0)
    (h : ∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) : MobiusNormal σ m a b c d :=
  ⟨hm, hΔ, fun z => by rw [mul_comm]; exact h z⟩

/-- The denominator `c z^m + d` never vanishes on the real line. -/
theorem denom_ne (h : MobiusNormal σ m a b c d) (z : ℝ) : c * z ^ m + d ≠ 0 := by
  intro h0
  have e := h.eq z
  rw [h0, mul_zero] at e
  apply h.det_ne
  have hd : d = -(c * z ^ m) := by linarith
  have hb : b = -(a * z ^ m) := by linarith
  rw [hd, hb]; ring

theorem d_ne (h : MobiusNormal σ m a b c d) : d ≠ 0 := by
  have := h.denom_ne 0
  rwa [zero_pow (by have := h.one_le; omega), mul_zero, zero_add] at this

/-- `σ(z)^m = (a z^m + b)/(c z^m + d)`. -/
theorem pow_eq (h : MobiusNormal σ m a b c d) (z : ℝ) :
    σ z ^ m = (a * z ^ m + b) / (c * z ^ m + d) := by
  rw [eq_div_iff (h.denom_ne z)]
  exact h.eq z

/-- **The derivative identity** `σ^{m-1} σ' (c z^m + d)² = (ad - bc) z^{m-1}`. -/
theorem deriv_identity (h : MobiusNormal σ m a b c d) {z : ℝ} (hσ : DifferentiableAt ℝ σ z) :
    σ z ^ (m - 1) * deriv σ z * (c * z ^ m + d) ^ 2 = (a * d - b * c) * z ^ (m - 1) := by
  have h1 : HasDerivAt (fun z => σ z ^ m * (c * z ^ m + d))
      ((m * σ z ^ (m - 1) * deriv σ z) * (c * z ^ m + d) + σ z ^ m * (c * (m * z ^ (m - 1))))
      z := by
    have hp := hσ.hasDerivAt.pow m
    have hq := ((hasDerivAt_pow m z).const_mul c).add_const d
    exact hp.mul hq
  have h2 : HasDerivAt (fun z => a * z ^ m + b) (a * (m * z ^ (m - 1))) z :=
    ((hasDerivAt_pow m z).const_mul a).add_const b
  have hfun : (fun z => σ z ^ m * (c * z ^ m + d)) = fun z => a * z ^ m + b := funext h.eq
  rw [hfun] at h1
  have E1 := h1.unique h2
  have E0 := h.eq z
  have hm : (m : ℝ) ≠ 0 := by have := h.one_le; positivity
  have key : (m : ℝ) * (σ z ^ (m - 1) * deriv σ z * (c * z ^ m + d) ^ 2
      - (a * d - b * c) * z ^ (m - 1)) = 0 := by
    linear_combination (c * z ^ m + d) * E1 - (c * m * z ^ (m - 1)) * E0
  have := (mul_eq_zero.mp key).resolve_left hm
  linarith

end MobiusNormal

/-! ### The chain as sequences -/

/-- The pre-activations of the scalar chain: `u₀ = w₀ x`, `u_{j+1} = w_{j+1} σ(u_j)`. -/
noncomputable def chainU (σ : ℝ → ℝ) (w : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => w 0 * x
  | j + 1 => w (j + 1) * σ (chainU σ w x j)

/-- The derivatives of the pre-activations in the direction `e` of the weights:
`u̇₀ = e₀ x`, `u̇_{j+1} = e_{j+1} σ(u_j) + w_{j+1} σ'(u_j) u̇_j`. -/
noncomputable def chainDU (σ : ℝ → ℝ) (w e : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => e 0 * x
  | j + 1 => e (j + 1) * σ (chainU σ w x j) + w (j + 1) * deriv σ (chainU σ w x j)
      * chainDU σ w e x j

/-- The coefficient vector `P_{k,j}` of the quadratic vector field which describes the
derivative of the pre-activation `u_j` in the direction of the weight `w_k`:
`P_{k,j} = H` for `j ≤ k`, `P_{k,j+1} = (D_{w_{j+1}^m} ∘ M)_* P_{k,j}` for `j ≥ k`. -/
noncomputable def Pnet (m : ℕ) (a b c d : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℕ → Fin 3 → ℝ
  | 0 => H
  | j + 1 => if j < k then H else
      push (w (j + 1) ^ m * a) (w (j + 1) ^ m * b) c d (Pnet m a b c d w k j)

theorem Pnet_self (w : ℕ → ℝ) (k : ℕ) : Pnet m a b c d w k k = H := by
  cases k with
  | zero => rfl
  | succ k => simp [Pnet]

theorem Pnet_succ (w : ℕ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    Pnet m a b c d w k (j + 1)
      = push (w (j + 1) ^ m * a) (w (j + 1) ^ m * b) c d (Pnet m a b c d w k j) := by
  simp [Pnet, not_lt.mpr hkj]

theorem quadEval_H (Y : ℝ) : quadEval H Y = Y := by simp [quadEval, H]

/-- **The identity along the chain** (blueprint B1–B2, from the output side). Let the weights be
nonzero and let `e` be the direction of the weight `w_k`. Then `u̇_j = 0` for `j < k`, and
`w_k u_j^{m-1} u̇_j = P_{k,j}(u_j^m)` for `j ≥ k`. -/
theorem chain_identity (h : MobiusNormal σ m a b c d) (hσ : Differentiable ℝ σ) {w : ℕ → ℝ}
    (hw : ∀ j, w j ≠ 0) (x : ℝ) (k : ℕ) :
    ∀ j, (j < k → chainDU σ w (fun i => if i = k then 1 else 0) x j = 0) ∧
      (k ≤ j → w k * chainU σ w x j ^ (m - 1) * chainDU σ w (fun i => if i = k then 1 else 0) x j
        = quadEval (Pnet m a b c d w k j) (chainU σ w x j ^ m)) := by
  have hm := h.one_le
  have hpow : ∀ y : ℝ, y ^ (m - 1) * y = y ^ m := fun y => by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  intro j
  induction j with
  | zero =>
    refine ⟨fun h0 => ?_, fun hk => ?_⟩
    · simp [chainDU, (Nat.pos_of_ne_zero (by omega : k ≠ 0)).ne]
    · obtain rfl : k = 0 := by omega
      simp only [chainDU, chainU, ↓reduceIte, one_mul, Pnet, quadEval_H]
      rw [← hpow (w 0 * x)]
      ring
  | succ j ih =>
    refine ⟨fun hjk => ?_, fun hkj => ?_⟩
    · simp only [chainDU, ih.1 (by omega), mul_zero, add_zero]
      rw [if_neg (by omega), zero_mul]
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · -- `j + 1 = k`
        obtain rfl : k = j + 1 := by omega
        simp only [chainDU, chainU, ↓reduceIte, one_mul, ih.1 (by omega), mul_zero, add_zero,
          Pnet_self, quadEval_H]
        rw [← hpow (w (j + 1) * σ (chainU σ w x j))]
        ring
      · have IH := ih.2 hjk
        set Z := chainU σ w x j ^ m with hZ
        set l := w (j + 1) ^ m with hl
        have hl0 : l ≠ 0 := pow_ne_zero _ (hw _)
        have hD := h.denom_ne (chainU σ w x j)
        have hΔ : l * a * d - l * b * c ≠ 0 := by
          have : l * a * d - l * b * c = l * (a * d - b * c) := by ring
          rw [this]; exact mul_ne_zero hl0 h.det_ne
        have hU : chainU σ w x (j + 1) ^ m = (l * a * Z + l * b) / (c * Z + d) := by
          simp only [chainU, mul_pow, h.pow_eq, hZ, hl]
          rw [mul_div_assoc', mul_add, mul_assoc]
        have hpe := push_eval hΔ (Pnet m a b c d w k j) hD
        rw [Pnet_succ w hjk, hU]
        have hDsq : (c * Z + d) ^ 2 ≠ 0 := pow_ne_zero 2 hD
        refine mul_right_cancel₀ hDsq ?_
        rw [hpe, ← IH]
        have hdi := h.deriv_identity (hσ (chainU σ w x j))
        simp only [chainDU, chainU, if_neg (show j + 1 ≠ k by omega), zero_mul, zero_add]
        have e1 : (w (j + 1) * σ (chainU σ w x j)) ^ (m - 1) * w (j + 1)
            = l * σ (chainU σ w x j) ^ (m - 1) := by
          rw [mul_pow, hl, ← hpow (w (j + 1))]; ring
        calc w k * (w (j + 1) * σ (chainU σ w x j)) ^ (m - 1)
              * (w (j + 1) * deriv σ (chainU σ w x j) * chainDU σ w (fun i => if i = k then 1 else 0) x j)
              * (c * Z + d) ^ 2
            = w k * ((w (j + 1) * σ (chainU σ w x j)) ^ (m - 1) * w (j + 1))
              * (deriv σ (chainU σ w x j) * (c * Z + d) ^ 2)
              * chainDU σ w (fun i => if i = k then 1 else 0) x j := by ring
          _ = w k * l * (σ (chainU σ w x j) ^ (m - 1) * deriv σ (chainU σ w x j)
              * (c * chainU σ w x j ^ m + d) ^ 2)
              * chainDU σ w (fun i => if i = k then 1 else 0) x j := by rw [e1, hZ]; ring
          _ = _ := by rw [hdi]; ring

end Paths

end ConservationLaws
