/-
The witness tail of Step N5 of the blueprint `polynomial`: the tail parameter `ϑ*` whose
first layer sends the input `A` to `S(A) = ∑_j (j + 1) A_j` at the first neuron of the next
layer, followed by a chain of weights `1` through the first neurons, all biases `0`. Then the
tail output is a polynomial `Ĝ(S(A))` and `G_i(A) = (i + 1) K(S(A))` with an explicit nonzero
polynomial `K = Ĝ'` (`Gi_chain`, `Kc_ne_zero`).
-/
import ConservationLaws.Poly.Split
import ConservationLaws.SubNetwork

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolyChain

open PolySplit Graph Graph.Bi Finset Module Polynomial
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-! ### The polynomials -/

/-- `Q k`: the pre-activation of the first neuron of the tail layer `k + 1` as a polynomial in
`S`. -/
noncomputable def Q (P : ℝ[X]) : ℕ → ℝ[X]
  | 0 => X
  | k + 1 => P.comp (Q P k)

/-- `Kc h k`: the backward value of the first neuron of the tail layer `k + 1`. -/
noncomputable def Kc (P : ℝ[X]) (h k : ℕ) : ℝ[X] :=
  ∏ i ∈ Finset.Ico k (h - 1), (derivative P).comp (Q P i)

theorem natDegree_Q (P : ℝ[X]) (k : ℕ) : (Q P k).natDegree = P.natDegree ^ k := by
  induction k with
  | zero => simp [Q]
  | succ k ih => rw [Q, natDegree_comp, ih, pow_succ, mul_comm]

theorem Kc_ne_zero (P : ℝ[X]) (hP : 2 ≤ P.natDegree) (h k : ℕ) : Kc P h k ≠ 0 := by
  rw [Kc, Finset.prod_ne_zero_iff]
  intro i _ hc
  rcases comp_eq_zero_iff.mp hc with h1 | ⟨-, h2⟩
  · exact derivative_ne_zero.mpr (by omega) h1
  · have := congrArg natDegree h2
    rw [natDegree_C, natDegree_Q] at this
    exact pow_ne_zero i (by omega) this

/-! ### The chain parameter -/

/-- The weights of the chain. -/
noncomputable def wch (c : ℝ) (a v : LayeredVertex (dt d)) : ℝ :=
  if v.2.val = 0 then
    (if a.1.val = 0 then ((a.2.val : ℝ) + 1) * c else if a.2.val = 0 then 1 else 0)
  else 0

/-- The chain parameter `ϑ*` of the tail. -/
noncomputable def ϑch (c : ℝ) : (layered (dt d) wb).Param := paramOf (wch c) fun _ => 0

theorem weight_ϑch (c : ℝ) (a v : LayeredVertex (dt d)) :
    weight (ϑch (wb := wb) c) a v = if (layered (dt d) wb).adj a v then wch c a v else 0 :=
  weight_paramOf _ _ a v

theorem bias_ϑch (c : ℝ) (v : LayeredVertex (dt d)) : bias (ϑch (wb := wb) c) v = 0 := by
  rw [ϑch, bias_paramOf]; simp

/-- The first neuron of the tail layer `ℓ`. -/
def cv (hd : ∀ ℓ, 0 < d ℓ) (ℓ : ℕ) (hℓ : ℓ < h + 1) : LayeredVertex (dt d) :=
  ⟨⟨ℓ, hℓ⟩, ⟨0, dt_pos hd _⟩⟩

/-- `S(A) = ∑_j (j + 1) A_j`. -/
noncomputable def S (c : ℝ) (A : Fin (dt d 0) → ℝ) : ℝ :=
  ∑ j : Fin (dt d 0), ((((j : ℕ) : ℝ) + 1) * c) * A j

section forward

variable (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) (σ : ℝ → ℝ) (A : Fin (dt d 0) → ℝ)

theorem pre_cv_one (hh : 0 < h) :
    (layered (dt d) wb).pre σ (ϑch c) (tin A) (cv hd 1 (by omega)) = S c A := by
  rw [cv, layered.pre_eq_layer σ _ _ (ℓ' := 0) (by simp), bias_ϑch c, add_zero, S]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weight_ϑch c, if_pos (by show (0 : ℕ) + 1 = 1; rfl),
    layered.act_layer_zero (dt_pos hd) σ _ _ ⟨0, j⟩ (by simp)]
  simp [wch, tin_apply]

theorem pre_cv_succ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ + 1 < h + 1) :
    (layered (dt d) wb).pre σ (ϑch c) (tin A) (cv hd (ℓ + 1) h2)
      = σ ((layered (dt d) wb).pre σ (ϑch c) (tin A) (cv hd ℓ (by omega))) := by
  rw [cv, layered.pre_eq_layer σ _ _ (ℓ' := ⟨ℓ, by omega⟩) (by simp), bias_ϑch c, add_zero]
  rw [Finset.sum_eq_single ⟨0, dt_pos hd _⟩]
  · rw [weight_ϑch c, if_pos (by show ℓ + 1 = ℓ + 1; rfl),
      layered.act_layer_pos (dt_pos hd) σ _ _ _ (by show 0 < ℓ; omega)]
    simp only [wch, ↓reduceIte]
    rw [if_neg (by show ℓ ≠ 0; omega), one_mul]
    rfl
  · intro j _ hj
    rw [weight_ϑch c, if_pos (by show ℓ + 1 = ℓ + 1; rfl)]
    simp only [wch, ↓reduceIte]
    rw [if_neg (by show ℓ ≠ 0; omega), if_neg (fun e => hj (Fin.ext e)), zero_mul]
  · simp

theorem pre_cv_eq (P : ℝ[X]) (k : ℕ) (hk : k + 1 < h + 1) :
    (layered (dt d) wb).pre (fun z => P.eval z) (ϑch c) (tin A) (cv hd (k + 1) hk)
      = (Q P k).eval (S c A) := by
  induction k with
  | zero => simp [Q, pre_cv_one hd c _ A (by omega)]
  | succ k ih =>
    rw [pre_cv_succ hd c _ A (k + 1) (by omega) hk, ih (by omega), Q, eval_comp]

end forward

section backward

variable (hd : ∀ ℓ, 0 < d ℓ) (c : ℝ) (P : ℝ[X]) (A : Fin (dt d 0) → ℝ)

theorem cv_last : cv hd h (by omega) = oT hd := rfl

theorem back_cv (r k : ℕ) (hr : k + 1 + r = h) :
    (layered (dt d) wb).back (fun z => P.eval z) (ϑch c) (tin A) (oT hd) (cv hd (k + 1) (by omega))
      = (Kc P h k).eval (S c A) := by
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
    · rw [if_pos (by show k + 1 + 1 = k + 2; rfl), weight_ϑch c,
        if_pos (by show k + 1 + 1 = k + 2; rfl), ih (k + 1) (by omega), Polynomial.deriv,
        pre_cv_eq hd c A P k (by omega)]
      simp only [wch, cv, ↓reduceIte]
      rw [if_neg (by omega), one_mul, Kc, Kc, Finset.prod_eq_prod_Ico_succ_bot (a := k) (b := h - 1) (by omega), eval_mul,
        eval_comp]
    · intro t _ ht
      split_ifs with hadj
      · rw [weight_ϑch c, if_pos hadj]
        have h1 : t.1.val = k + 2 := by
          have : (k + 1) + 1 = t.1.val := hadj
          omega
        have h2 : t.2.val ≠ 0 := by
          intro h0
          apply ht
          exact vx_ext (Fin.ext (by simp [cv, h1])) (by simp [cv, h0])
        simp only [wch, if_neg h2, zero_mul]
      · rfl
    · simp

/-- **The functions `G_i` of the chain tail**: `G_i(A) = (i + 1) K(S(A))`. -/
theorem Gi_chain (hh : 0 < h) (i : Fin (dt d 0)) :
    Gi hd (fun z => P.eval z) (ϑch (wb := wb) c) (tin A) i
      = ((((i : ℕ) : ℝ) + 1) * c) * (Kc P h 0).eval (S c A) := by
  rw [Gi, Finset.sum_eq_single (cv hd 1 (by omega))]
  · rw [weight_ϑch c, if_pos (by show (0 : ℕ) + 1 = 1; rfl), back_cv hd c P A (h - 1) 0 (by omega)]
    simp [wch, cv]
  · intro t _ ht
    by_cases hadj : (layered (dt d) wb).adj ⟨0, i⟩ t
    · rw [weight_ϑch c, if_pos hadj]
      have h1 : t.1.val = 1 := by
        have : (0 : ℕ) + 1 = t.1.val := hadj
        omega
      have h2 : t.2.val ≠ 0 := by
        intro h0
        exact ht (vx_ext (Fin.ext (by simp [cv, h1])) (by simp [cv, h0]))
      simp [wch, h2]
    · rw [weight_ϑch c, if_neg hadj, zero_mul]
  · simp

end backward

end PolyChain

end ConservationLaws
