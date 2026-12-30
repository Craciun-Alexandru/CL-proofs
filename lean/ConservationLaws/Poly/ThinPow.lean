/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.Net
import ConservationLaws.ForMathlib.PolynomialResidue

/-!
# Networks with `σ = a z^n + c` without biases depend on the input `A` through `A^n`
(blueprint `polynomial-deep` §2.1, Lemma N(G))

For a layered network `(1, e_1, …, e_H)` without biases, `H ≥ 2`, `σ(z) = a z^n + c`, and the
scalar input `A`:
* the activations of the hidden and output neurons, and the backward values at the layers `≥ 2`,
  are polynomials in `A^n` (`Pw`);
* the backward values at the first layer are `A^{n−1}` times polynomials in `A^n` (`Pw1`), since
  `σ'(w A) = a n w^{n−1} A^{n−1}`;
* so every linear form of the gradient `∇_ϑ G(A)` is a polynomial in `A^n` (`pw_field`), and
  `G_i(A) = Σ_t w_{0i,t} g_t(A)` is `A^{n−1}` times a polynomial in `A^n` (`pw1_Gi`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace ThinPow

open Graph Finset Module Polynomial
open scoped Classical

/-! ### Polynomials in `A^n` -/

/-- `f(A)` is a polynomial in `A^n`. -/
def Pw (n : ℕ) (f : ℝ → ℝ) : Prop := ∃ Q : ℝ[X], ∀ A, f A = Q.eval (A ^ n)

/-- `f(A)` is `A^{n−1}` times a polynomial in `A^n`. -/
def Pw1 (n : ℕ) (f : ℝ → ℝ) : Prop := ∃ Q : ℝ[X], ∀ A, f A = A ^ (n - 1) * Q.eval (A ^ n)

variable {n : ℕ} {f g : ℝ → ℝ}

theorem Pw.const (n : ℕ) (k : ℝ) : Pw n fun _ => k := ⟨C k, fun A => by simp⟩

theorem Pw.add (hf : Pw n f) (hg : Pw n g) : Pw n fun A => f A + g A := by
  obtain ⟨Q, hQ⟩ := hf; obtain ⟨R, hR⟩ := hg
  exact ⟨Q + R, fun A => by simp [hQ, hR]⟩

theorem Pw.mul (hf : Pw n f) (hg : Pw n g) : Pw n fun A => f A * g A := by
  obtain ⟨Q, hQ⟩ := hf; obtain ⟨R, hR⟩ := hg
  exact ⟨Q * R, fun A => by simp [hQ, hR]⟩

theorem Pw.const_mul (k : ℝ) (hf : Pw n f) : Pw n fun A => k * f A :=
  (Pw.const n k).mul hf

theorem Pw.comp (P : ℝ[X]) (hf : Pw n f) : Pw n fun A => P.eval (f A) := by
  obtain ⟨Q, hQ⟩ := hf
  exact ⟨P.comp Q, fun A => by simp [hQ, eval_comp]⟩

theorem Pw.sum {κ : Type*} (s : Finset κ) {F : κ → ℝ → ℝ} (h : ∀ k ∈ s, Pw n (F k)) :
    Pw n fun A => ∑ k ∈ s, F k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pw.const n 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pw.congr (hf : Pw n f) (h : ∀ A, f A = g A) : Pw n g := by
  obtain ⟨Q, hQ⟩ := hf
  exact ⟨Q, fun A => by rw [← h, hQ]⟩

theorem Pw1.zero (n : ℕ) : Pw1 n fun _ => 0 := ⟨0, fun A => by simp⟩

theorem Pw1.add (hf : Pw1 n f) (hg : Pw1 n g) : Pw1 n fun A => f A + g A := by
  obtain ⟨Q, hQ⟩ := hf; obtain ⟨R, hR⟩ := hg
  exact ⟨Q + R, fun A => by simp [hQ, hR]; ring⟩

theorem Pw1.mul_pw (hf : Pw1 n f) (hg : Pw n g) : Pw1 n fun A => f A * g A := by
  obtain ⟨Q, hQ⟩ := hf; obtain ⟨R, hR⟩ := hg
  exact ⟨Q * R, fun A => by simp [hQ, hR]; ring⟩

theorem Pw1.const_mul (k : ℝ) (hf : Pw1 n f) : Pw1 n fun A => k * f A := by
  obtain ⟨Q, hQ⟩ := hf
  exact ⟨C k * Q, fun A => by simp [hQ]; ring⟩

theorem Pw1.sum {κ : Type*} (s : Finset κ) {F : κ → ℝ → ℝ} (h : ∀ k ∈ s, Pw1 n (F k)) :
    Pw1 n fun A => ∑ k ∈ s, F k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pw1.zero n
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Pw1.congr (hf : Pw1 n f) (h : ∀ A, f A = g A) : Pw1 n g := by
  obtain ⟨Q, hQ⟩ := hf
  exact ⟨Q, fun A => by rw [← h, hQ]⟩

theorem Pw1.mul_X (hn : 1 ≤ n) (hf : Pw1 n f) : Pw n fun A => f A * A := by
  obtain ⟨Q, hQ⟩ := hf
  refine ⟨X * Q, fun A => ?_⟩
  beta_reduce
  rw [hQ]
  simp only [eval_mul, eval_X]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-! ### The network -/

variable {H : ℕ} {e : Fin (H + 1) → ℕ} (he : ∀ ℓ, 0 < e ℓ) (hH : 2 ≤ H) {a c : ℝ}

/-- `σ(z) = a z^n + c`. -/
noncomputable def σn (a c : ℝ) (n : ℕ) : ℝ → ℝ := fun z => (C a * X ^ n + C c).eval z

theorem deriv_σn (z : ℝ) : deriv (σn a c n) z = (derivative (C a * X ^ n + C c)).eval z :=
  Polynomial.deriv _

/-- The constant input `A`. -/
def xA (A : ℝ) : (layered e False).Input → ℝ := fun _ => A

theorem not_biased (v : LayeredVertex e) : ¬ (layered e False).biased v := fun hb => hb.1

theorem bias_zero (ϑ : (layered e False).Param) (v : LayeredVertex e) : bias ϑ v = 0 :=
  bias_of_not_biased _ (not_biased v)

include he in
/-- At the first layer, `u_v = W_v A`. -/
theorem pre_one (ϑ : (layered e False).Param) (v : LayeredVertex e) (hv : v.1.val = 1) (A : ℝ) :
    (layered e False).pre (σn a c n) ϑ (xA A) v = (∑ b, weight ϑ b v) * A := by
  rw [pre_eq, bias_zero, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : (layered e False).adj b v
  · have hb0 : b.1.val = 0 := by have : b.1.val + 1 = v.1.val := hb; omega
    rw [act_of_isInput _ _ _ ((layered.isInput_iff he b).mpr hb0)]
    rfl
  · rw [weight_of_not_adj _ hb, zero_mul, zero_mul]

include he in
theorem act_pw (ϑ : (layered e False).Param) :
    ∀ k : ℕ, ∀ v : LayeredVertex e, v.1.val = k + 1 →
      Pw n fun A => (layered e False).act (σn a c n) ϑ (xA A) v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have hni : ¬ (layered e False).IsInput v := fun h =>
      absurd ((layered.isInput_iff he v).mp h) (by omega)
    refine ⟨C (a * (∑ b, weight ϑ b v) ^ n) * X + C c, fun A => ?_⟩
    beta_reduce
    rw [act_of_not_isInput _ _ _ hni, pre_one he ϑ v hv]
    simp only [σn, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  | succ k ih =>
    intro v hv
    have hni : ¬ (layered e False).IsInput v := fun h =>
      absurd ((layered.isInput_iff he v).mp h) (by omega)
    have hpre : Pw n fun A => (layered e False).pre (σn a c n) ϑ (xA A) v := by
      refine (Pw.sum Finset.univ (F := fun b A =>
        weight ϑ b v * (layered e False).act (σn a c n) ϑ (xA A) b) fun b _ => ?_).congr
        fun A => by rw [pre_eq, bias_zero, add_zero]
      by_cases hb : (layered e False).adj b v
      · have hb1 : b.1.val = k + 1 := by have : b.1.val + 1 = v.1.val := hb; omega
        exact (ih b hb1).const_mul _
      · exact (Pw.const n 0).congr fun A => by rw [weight_of_not_adj _ hb, zero_mul]
    exact (hpre.comp (C a * X ^ n + C c)).congr fun A => by
      rw [act_of_not_isInput _ _ _ hni]; rfl

include he in
theorem pre_pw (ϑ : (layered e False).Param) (v : LayeredVertex e) (hv : 2 ≤ v.1.val) :
    Pw n fun A => (layered e False).pre (σn a c n) ϑ (xA A) v := by
  refine (Pw.sum Finset.univ (F := fun b A =>
    weight ϑ b v * (layered e False).act (σn a c n) ϑ (xA A) b) fun b _ => ?_).congr
    fun A => by rw [pre_eq, bias_zero, add_zero]
  by_cases hb : (layered e False).adj b v
  · have hb1 : b.1.val = (v.1.val - 2) + 1 := by have : b.1.val + 1 = v.1.val := hb; omega
    exact (act_pw he ϑ _ b hb1).const_mul _
  · exact (Pw.const n 0).congr fun A => by rw [weight_of_not_adj _ hb, zero_mul]

include he in
/-- The backward values at the layers `≥ 2` are polynomials in `A^n`. -/
theorem back_pw (ϑ : (layered e False).Param) (o v : LayeredVertex e) (hv : 2 ≤ v.1.val) :
    Pw n fun A => (layered e False).back (σn a c n) ϑ (xA A) o v := by
  induction v using (layered e False).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = o
    · exact (Pw.const n 1).congr fun A => by rw [hvo, back_self]
    have hd : Pw n fun A => deriv (σn a c n) ((layered e False).pre (σn a c n) ϑ (xA A) v) :=
      ((pre_pw he ϑ v hv).comp (derivative (C a * X ^ n + C c))).congr fun A => by
        rw [deriv_σn]
    have hs : Pw n fun A => ∑ t, if (layered e False).adj v t then weight ϑ v t *
        (layered e False).back (σn a c n) ϑ (xA A) o t else 0 := by
      refine Pw.sum Finset.univ fun t _ => ?_
      by_cases ht : (layered e False).adj v t
      · simp only [ht, ↓reduceIte]
        have : 2 ≤ t.1.val := by have : v.1.val + 1 = t.1.val := ht; omega
        exact (ih t ht this).const_mul _
      · simp only [ht, ↓reduceIte]
        exact Pw.const n 0
    exact (hd.mul hs).congr fun A => by rw [back_eq_ite, if_neg hvo]

include he hH in
/-- The backward values at the first layer are `A^{n−1}` times polynomials in `A^n`. -/
theorem back_one_pw1 (hn : 1 ≤ n) (ϑ : (layered e False).Param) (o v : LayeredVertex e)
    (ho : o.1.val = H) (hv : v.1.val = 1) :
    Pw1 n fun A => (layered e False).back (σn a c n) ϑ (xA A) o v := by
  have hvo : v ≠ o := fun h => by rw [h] at hv; omega
  have hs : Pw n fun A => ∑ t, if (layered e False).adj v t then weight ϑ v t *
      (layered e False).back (σn a c n) ϑ (xA A) o t else 0 := by
    refine Pw.sum Finset.univ fun t _ => ?_
    by_cases ht : (layered e False).adj v t
    · simp only [ht, ↓reduceIte]
      have : 2 ≤ t.1.val := by have : v.1.val + 1 = t.1.val := ht; omega
      exact (back_pw he ϑ o t this).const_mul _
    · simp only [ht, ↓reduceIte]
      exact Pw.const n 0
  set W := ∑ b, weight ϑ b v
  have hd : Pw1 n fun A => deriv (σn a c n) ((layered e False).pre (σn a c n) ϑ (xA A) v) := by
    refine ⟨C (a * n * W ^ (n - 1)), fun A => ?_⟩
    beta_reduce
    rw [deriv_σn, pre_one he ϑ v hv]
    simp only [derivative_add, derivative_C, add_zero, derivative_C_mul_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    ring
  exact (hd.mul_pw hs).congr fun A => by rw [back_eq_ite, if_neg hvo]

include he hH in
/-- **`G_i(A)` is `A^{n−1}` times a polynomial in `A^n`.** -/
theorem pw1_Gi (hn : 1 ≤ n) (ϑ : (layered e False).Param) (o : LayeredVertex e)
    (ho : o.1.val = H) (i : LayeredVertex e) (hi : i.1.val = 0) :
    Pw1 n fun A => ∑ t, weight ϑ i t * (layered e False).back (σn a c n) ϑ (xA A) o t := by
  refine Pw1.sum Finset.univ fun t _ => ?_
  by_cases ht : (layered e False).adj i t
  · have : t.1.val = 1 := by have : i.1.val + 1 = t.1.val := ht; omega
    exact (back_one_pw1 he hH hn ϑ o t ho this).const_mul _
  · exact (Pw1.zero n).congr fun A => by rw [weight_of_not_adj _ ht, zero_mul]

include he hH in
/-- **Every coordinate of `∇_ϑ G(A)` is a polynomial in `A^n`.** -/
theorem pw_field_coord (hn : 1 ≤ n) (ϑ : (layered e False).Param) (o : (layered e False).Output)
    (ho : o.1.1.val = H) (j : (layered e False).Index) :
    Pw n fun A => ((layered e False).family (σn a c n) ∅).field ϑ (xA A) o j := by
  have hσ : Differentiable ℝ (σn a c n) := Polynomial.differentiable _
  rcases j with ⟨⟨b, v⟩, hbv⟩ | ⟨v, hv⟩
  · have hw : ∀ A, ((layered e False).family (σn a c n) ∅).field ϑ (xA A) o
        (Sum.inl ⟨(b, v), hbv⟩) = (layered e False).back (σn a c n) ϑ (xA A) o v
          * (layered e False).act (σn a c n) ϑ (xA A) b := fun A => by
      have := weight_field hσ ϑ (xA A) o b v
      rw [if_pos hbv] at this
      rw [← this, weight, dif_pos hbv]
    have hbv' : b.1.val + 1 = v.1.val := hbv
    by_cases hb0 : b.1.val = 0
    · refine ((back_one_pw1 (a := a) (c := c) he hH hn ϑ o.1 v ho (by omega)).mul_X hn).congr fun A => ?_
      rw [hw, act_of_isInput _ _ _ ((layered.isInput_iff he b).mpr hb0)]
      rfl
    · refine ((back_pw (a := a) (c := c) he ϑ o.1 v (by omega)).mul
        (act_pw (a := a) (c := c) he ϑ (b.1.val - 1) b (by omega))).congr fun A => (hw A).symm
  · exact absurd hv (not_biased v)

include he hH in
/-- **Every linear form of `∇_ϑ G(A)` is a polynomial in `A^n`.** -/
theorem pw_field (hn : 1 ≤ n) (ϑ : (layered e False).Param) (o : (layered e False).Output)
    (ho : o.1.1.val = H) (δ : (layered e False).Param →L[ℝ] ℝ) :
    Pw n fun A => δ (((layered e False).family (σn a c n) ∅).field ϑ (xA A) o) := by
  refine (Pw.sum Finset.univ (F := fun j A =>
    ((layered e False).family (σn a c n) ∅).field ϑ (xA A) o j * δ (EuclideanSpace.single j 1))
    fun j _ => (pw_field_coord he hH hn ϑ o ho j).mul (Pw.const n _)).congr fun A => ?_
  conv_rhs => rw [PolyNet.euclid_sum (((layered e False).family (σn a c n) ∅).field ϑ (xA A) o)]
  simp only [map_sum, map_smul, smul_eq_mul]
  congr 1
  funext x
  congr
  exact Subsingleton.elim _ _

/-! ### Lemma N(G) -/

/-- **Lemma N(G)**, the polynomial core: if `Q(A^n) = m (A − c) A^{n−1} Pi0(A^n)` for all `A` in an
infinite set, `n ≥ 2`, `c ≠ 0`, then `m = 0` or `Pi0 = 0`. -/
theorem lemma_NG (hn : 2 ≤ n) {c m : ℝ} (hc : c ≠ 0) {Q Pi0 : ℝ[X]} {S : Set ℝ} (hS : S.Infinite)
    (h : ∀ A ∈ S, Q.eval (A ^ n) = m * (A - c) * (A ^ (n - 1) * Pi0.eval (A ^ n))) :
    m = 0 ∨ Pi0 = 0 := by
  set R : ℝ[X] := Q.comp (X ^ n) - C m * (X - C c) * (X ^ (n - 1) * Pi0.comp (X ^ n)) with hR
  have hR0 : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot R (hS.mono fun A hA => ?_)
    show R.eval A = 0
    simp only [hR, eval_sub, eval_mul, eval_comp, eval_pow, eval_X, eval_C]
    rw [h A hA]; ring
  have hXn : (X ^ (n - 1) : ℝ[X]) * X = X ^ n := by
    rw [← pow_succ]; congr 1; omega
  -- `R = (Q − m X Pi0)(X^n) + X^{n−1} (m c Pi0)(X^n)`
  have hsplit : R = (Q - C m * X * Pi0).comp (X ^ n) + X ^ (n - 1) * (C (m * c) * Pi0).comp (X ^ n) := by
    simp only [hR, sub_comp, mul_comp, C_comp, X_comp, C_mul]
    rw [← hXn]; ring
  have hdeg : (X ^ n : ℝ[X]).natDegree = n := natDegree_X_pow n
  let Qf : Fin n → ℝ[X] := fun i =>
    if (i : ℕ) = 0 then Q - C m * X * Pi0 else if (i : ℕ) = n - 1 then C (m * c) * Pi0 else 0
  have hsum : ∑ i : Fin n, X ^ (i : ℕ) * (Qf i).comp (X ^ n) = 0 := by
    rw [← hR0, hsplit]
    have h0 : (0 : ℕ) < n := by omega
    have h1 : n - 1 < n := by omega
    rw [Finset.sum_eq_add_of_mem ⟨0, h0⟩ ⟨n - 1, h1⟩ (mem_univ _) (mem_univ _)
      (fun e => by have := congrArg Fin.val e; simp at this; omega)]
    · simp only [Qf, ↓reduceIte, pow_zero, one_mul]
      rw [if_neg (by omega)]
    · intro i _ hi
      simp only [Qf]
      rw [if_neg (fun e => hi.1 (Fin.ext e)), if_neg (fun e => hi.2 (Fin.ext e))]
      simp
  have := eq_zero_of_sum_X_pow_mul_comp_eq_zero hdeg (by omega) Qf hsum ⟨n - 1, by omega⟩
  simp only [Qf, show n - 1 ≠ 0 by omega, ↓reduceIte] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · left
    have := C_eq_zero.mp h1
    rcases mul_eq_zero.mp this with h2 | h2
    · exact h2
    · exact absurd h2 hc
  · exact Or.inr h1

end ThinPow

end ConservationLaws
