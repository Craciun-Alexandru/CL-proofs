/-
**The chain tail with an arbitrary first row** (blueprint `polynomial-heavy` §4.4, "This fails at
generic parameters": the generalized chain).

The chain tail of `Poly/Chain.lean` (`PolyChain.ϑch`) has first-layer row `((j + 1) c)_j`. Here
the first row is an arbitrary `w`: the first layer sends `A` to `S_w(A) = ∑_j w_j A_j` at the
first neuron of the next layer, followed by a chain of weights `1` through the first neurons,
all biases `0`. Then `G_i(A) = w_i K(S_w(A))` with the same nonzero polynomial
`K = PolyChain.Kc P h 0` (`Gi_chainW`).
-/
import ConservationLaws.Poly.Chain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Heavy

namespace Mix

open PolySplit PolyChain Graph Graph.Bi Finset Module Polynomial
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-- The weights of the chain with first row `w`. -/
noncomputable def wchW (w : ℕ → ℝ) (a v : LayeredVertex (dt d)) : ℝ :=
  if v.2.val = 0 then
    (if a.1.val = 0 then w a.2.val else if a.2.val = 0 then 1 else 0)
  else 0

/-- The chain parameter with first row `w`. -/
noncomputable def ϑW (w : ℕ → ℝ) : (layered (dt d) wb).Param := paramOf (wchW w) fun _ => 0

theorem weight_ϑW (w : ℕ → ℝ) (a v : LayeredVertex (dt d)) :
    weight (ϑW (wb := wb) w) a v = if (layered (dt d) wb).adj a v then wchW w a v else 0 :=
  weight_paramOf _ _ a v

theorem bias_ϑW (w : ℕ → ℝ) (v : LayeredVertex (dt d)) : bias (ϑW (wb := wb) w) v = 0 := by
  rw [ϑW, bias_paramOf]; simp

/-- `S_w(A) = ∑_j w_j A_j`. -/
noncomputable def SW (w : ℕ → ℝ) (A : Fin (dt d 0) → ℝ) : ℝ :=
  ∑ j : Fin (dt d 0), w j * A j

section forward

variable (hd : ∀ ℓ, 0 < d ℓ) (w : ℕ → ℝ) (σ : ℝ → ℝ) (A : Fin (dt d 0) → ℝ)

theorem pre_cvW_one (hh : 0 < h) :
    (layered (dt d) wb).pre σ (ϑW w) (tin A) (cv hd 1 (by omega)) = SW w A := by
  rw [cv, layered.pre_eq_layer σ _ _ (ℓ' := 0) (by simp), bias_ϑW w, add_zero, SW]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight_ϑW w, if_pos (by show (0 : ℕ) + 1 = 1; rfl),
    layered.act_layer_zero (dt_pos hd) σ _ _ ⟨0, j⟩ (by simp)]
  simp [wchW, tin_apply]

theorem pre_cvW_succ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ + 1 < h + 1) :
    (layered (dt d) wb).pre σ (ϑW w) (tin A) (cv hd (ℓ + 1) h2)
      = σ ((layered (dt d) wb).pre σ (ϑW w) (tin A) (cv hd ℓ (by omega))) := by
  rw [cv, layered.pre_eq_layer σ _ _ (ℓ' := ⟨ℓ, by omega⟩) (by simp), bias_ϑW w, add_zero]
  rw [Finset.sum_eq_single ⟨0, dt_pos hd _⟩]
  · rw [weight_ϑW w, if_pos (by show ℓ + 1 = ℓ + 1; rfl),
      layered.act_layer_pos (dt_pos hd) σ _ _ _ (by show 0 < ℓ; omega)]
    simp only [wchW, ↓reduceIte]
    rw [if_neg (by show ℓ ≠ 0; omega), one_mul]
    rfl
  · intro j _ hj
    rw [weight_ϑW w, if_pos (by show ℓ + 1 = ℓ + 1; rfl)]
    simp only [wchW, ↓reduceIte]
    rw [if_neg (by show ℓ ≠ 0; omega), if_neg (fun e => hj (Fin.ext e)), zero_mul]
  · simp

theorem pre_cvW_eq (P : ℝ[X]) (k : ℕ) (hk : k + 1 < h + 1) :
    (layered (dt d) wb).pre (fun z => P.eval z) (ϑW w) (tin A) (cv hd (k + 1) hk)
      = (Q P k).eval (SW w A) := by
  induction k with
  | zero => simp [Q, pre_cvW_one hd w _ A (by omega)]
  | succ k ih =>
    rw [pre_cvW_succ hd w _ A (k + 1) (by omega) hk, ih (by omega), Q, eval_comp]

end forward

section backward

variable (hd : ∀ ℓ, 0 < d ℓ) (w : ℕ → ℝ) (P : ℝ[X]) (A : Fin (dt d 0) → ℝ)

theorem back_cvW (r k : ℕ) (hr : k + 1 + r = h) :
    (layered (dt d) wb).back (fun z => P.eval z) (ϑW w) (tin A) (oT hd) (cv hd (k + 1) (by omega))
      = (Kc P h k).eval (SW w A) := by
  induction r generalizing k with
  | zero =>
    have hk : k + 1 = h := by omega
    have e : cv hd (k + 1) (by omega) = oT hd :=
      vx_ext (Fin.ext (by simp [cv, oT]; omega)) rfl
    rw [e, Graph.back_self, Kc]
    rw [show h - 1 = k by omega, Finset.Ico_self, Finset.prod_empty, eval_one]
  | succ r ih =>
    have hne : cv hd (k + 1) (by omega) ≠ oT hd := by
      intro e
      have := congrArg (fun v : LayeredVertex (dt d) => v.1.val) e
      simp [cv, oT] at this
      omega
    rw [Graph.back_eq_ite, if_neg hne]
    rw [Finset.sum_eq_single (cv hd (k + 2) (by omega))]
    · rw [if_pos (by show k + 1 + 1 = k + 2; rfl), weight_ϑW w,
        if_pos (by show k + 1 + 1 = k + 2; rfl), ih (k + 1) (by omega), Polynomial.deriv,
        pre_cvW_eq hd w A P k (by omega)]
      simp only [wchW, cv, ↓reduceIte]
      rw [if_neg (by omega), one_mul, Kc, Kc,
        Finset.prod_eq_prod_Ico_succ_bot (a := k) (b := h - 1) (by omega), eval_mul, eval_comp]
    · intro t _ ht
      split_ifs with hadj
      · rw [weight_ϑW w, if_pos hadj]
        have h1 : t.1.val = k + 2 := by
          have : (k + 1) + 1 = t.1.val := hadj
          omega
        have h2 : t.2.val ≠ 0 := by
          intro h0
          apply ht
          exact vx_ext (Fin.ext (by simp [cv, h1])) (by simp [cv, h0])
        simp only [wchW, if_neg h2, zero_mul]
      · rfl
    · simp

/-- **The functions `G_i` of the chain tail with first row `w`**: `G_i(A) = w_i K(S_w(A))`. -/
theorem Gi_chainW (hh : 0 < h) (i : Fin (dt d 0)) :
    Gi hd (fun z => P.eval z) (ϑW (wb := wb) w) (tin A) i
      = w i * (Kc P h 0).eval (SW w A) := by
  rw [Gi, Finset.sum_eq_single (cv hd 1 (by omega))]
  · rw [weight_ϑW w, if_pos (by show (0 : ℕ) + 1 = 1; rfl), back_cvW hd w P A (h - 1) 0 (by omega)]
    simp [wchW, cv]
  · intro t _ ht
    by_cases hadj : (layered (dt d) wb).adj ⟨0, i⟩ t
    · rw [weight_ϑW w, if_pos hadj]
      have h1 : t.1.val = 1 := by
        have : (0 : ℕ) + 1 = t.1.val := hadj
        omega
      have h2 : t.2.val ≠ 0 := by
        intro h0
        exact ht (vx_ext (Fin.ext (by simp [cv, h1])) (by simp [cv, h0]))
      simp [wchW, h2]
    · rw [weight_ϑW w, if_neg hadj, zero_mul]
  · simp

end backward

end Mix

end Heavy

end ConservationLaws
