/-
Networks with a polynomial activation are polynomial in the input, along every line of inputs,
with a degree bound which does not depend on the parameter or on the line.

Used in blueprint `polynomial`, Steps N1 (the fields `t ↦ X_t` are polynomial in `t`
of bounded degree, so their coefficient fields exist) and N4 (the functions `G_i` and `δ·∇_ϑG`
of Lemma R are polynomial in each variable separately).
-/
import ConservationLaws.Backprop
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyLine

open Polynomial Finset Graph
open scoped Classical

/-- `f` is a polynomial function of degree at most `N`. -/
def PolyLe (f : ℝ → ℝ) (N : ℕ) : Prop := ∃ p : ℝ[X], p.natDegree ≤ N ∧ ∀ t, f t = p.eval t

variable {f g : ℝ → ℝ} {N M : ℕ}

theorem PolyLe.mono (hf : PolyLe f N) (h : N ≤ M) : PolyLe f M := by
  obtain ⟨p, hp, e⟩ := hf
  exact ⟨p, hp.trans h, e⟩

theorem polyLe_const (c : ℝ) : PolyLe (fun _ => c) 0 := ⟨C c, by simp, fun t => by simp⟩

theorem polyLe_affine (a b : ℝ) : PolyLe (fun t => a + t * b) 1 :=
  ⟨C a + X * C b, by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_mul_le).trans (by simp), fun t => by simp; ring⟩

theorem PolyLe.add (hf : PolyLe f N) (hg : PolyLe g M) : PolyLe (fun t => f t + g t) (max N M) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le_max hp hq), fun t => by simp [ep, eq]⟩

theorem PolyLe.mul (hf : PolyLe f N) (hg : PolyLe g M) : PolyLe (fun t => f t * g t) (N + M) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (add_le_add hp hq), fun t => by simp [ep, eq]⟩

theorem PolyLe.comp (P : ℝ[X]) (hf : PolyLe f N) :
    PolyLe (fun t => P.eval (f t)) (N * P.natDegree) := by
  obtain ⟨p, hp, ep⟩ := hf
  refine ⟨P.comp p, ?_, fun t => by simp [ep, eval_comp]⟩
  rw [natDegree_comp, mul_comm]
  exact Nat.mul_le_mul_right _ hp

theorem PolyLe.sum {κ : Type*} (s : Finset κ) {F : κ → ℝ → ℝ} (h : ∀ k ∈ s, PolyLe (F k) N) :
    PolyLe (fun t => ∑ k ∈ s, F k t) N := by
  induction s using Finset.induction_on with
  | empty => exact (polyLe_const 0).mono (Nat.zero_le _) |>.imp fun p hp => ⟨hp.1, by simpa using hp.2⟩
  | insert k s hk ih =>
    have h1 := h k (mem_insert_self k s)
    have h2 := ih fun j hj => h j (mem_insert_of_mem hj)
    have := h1.add h2
    rw [max_self] at this
    simpa [sum_insert hk] using this

theorem PolyLe.const_mul (c : ℝ) (hf : PolyLe f N) : PolyLe (fun t => c * f t) N := by
  have := (polyLe_const c).mul hf
  simpa using this

/-! ### Networks on a graph -/

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The pre-activations are polynomial along every line of inputs, with a uniform degree. -/
theorem exists_polyLe_pre (P : ℝ[X]) (v : V) :
    ∃ N, ∀ (θ : G.Param) (x₀ x₁ : G.Input → ℝ),
      PolyLe (fun t => G.pre (fun z => P.eval z) θ (x₀ + t • x₁) v) N := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    choose N hN using ih
    let B : V → ℕ := fun a => if h : G.adj a v then N a h * P.natDegree + 1 else 0
    refine ⟨∑ a, B a, fun θ x₀ x₁ => ?_⟩
    have e : (fun t : ℝ => G.pre (fun z => P.eval z) θ (x₀ + t • x₁) v) = fun t =>
        (∑ a, if G.adj a v then weight θ a v * G.act (fun z => P.eval z) θ (x₀ + t • x₁) a
          else 0) + bias θ v := funext fun t => Graph.pre_eq_sum_ite _ θ _ v
    rw [e]
    have hs : PolyLe (fun t => ∑ a, if G.adj a v then weight θ a v
        * G.act (fun z => P.eval z) θ (x₀ + t • x₁) a else 0) (∑ a, B a) := by
      refine PolyLe.sum _ fun a _ => ?_
      by_cases h : G.adj a v
      · simp only [h, ↓reduceIte]
        refine PolyLe.const_mul _ (PolyLe.mono ?_ (single_le_sum (f := B)
          (fun _ _ => Nat.zero_le _) (mem_univ a)))
        simp only [B, h, ↓reduceDIte]
        by_cases ha : G.IsInput a
        · simp only [Graph.act_of_isInput _ _ _ ha]
          refine (PolyLe.mono ?_ (Nat.le_add_left 1 _))
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
            polyLe_affine (x₀ ⟨a, ha⟩) (x₁ ⟨a, ha⟩)
        · simp only [Graph.act_of_not_isInput _ _ _ ha]
          exact ((hN a h θ x₀ x₁).comp P).mono (Nat.le_succ _)
      · simp only [h, ↓reduceIte]
        exact (polyLe_const 0).mono (Nat.zero_le _)
    have := hs.add (polyLe_const (bias θ v))
    simpa using this

theorem exists_polyLe_act (P : ℝ[X]) (v : V) :
    ∃ N, ∀ (θ : G.Param) (x₀ x₁ : G.Input → ℝ),
      PolyLe (fun t => G.act (fun z => P.eval z) θ (x₀ + t • x₁) v) N := by
  obtain ⟨N, hN⟩ := exists_polyLe_pre (G := G) P v
  refine ⟨N * P.natDegree + 1, fun θ x₀ x₁ => ?_⟩
  by_cases ha : G.IsInput v
  · simp only [Graph.act_of_isInput _ _ _ ha]
    refine (PolyLe.mono ?_ (Nat.le_add_left 1 _))
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      polyLe_affine (x₀ ⟨v, ha⟩) (x₁ ⟨v, ha⟩)
  · simp only [Graph.act_of_not_isInput _ _ _ ha]
    exact ((hN θ x₀ x₁).comp P).mono (Nat.le_succ _)

/-- The backward values are polynomial along every line of inputs, with a uniform degree. -/
theorem exists_polyLe_back (P : ℝ[X]) (o v : V) :
    ∃ N, ∀ (θ : G.Param) (x₀ x₁ : G.Input → ℝ),
      PolyLe (fun t => G.back (fun z => P.eval z) θ (x₀ + t • x₁) o v) N := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    choose N hN using ih
    obtain ⟨Np, hNp⟩ := exists_polyLe_pre (G := G) P v
    let B : V → ℕ := fun t => if h : G.adj v t then N t h else 0
    refine ⟨Np * P.derivative.natDegree + ∑ t, B t, fun θ x₀ x₁ => ?_⟩
    by_cases hvo : v = o
    · subst hvo
      simp only [Graph.back_self]
      exact (polyLe_const 1).mono (Nat.zero_le _)
    have e : (fun t : ℝ => G.back (fun z => P.eval z) θ (x₀ + t • x₁) o v) = fun t =>
        P.derivative.eval (G.pre (fun z => P.eval z) θ (x₀ + t • x₁) v)
          * ∑ s, if G.adj v s then weight θ v s
            * G.back (fun z => P.eval z) θ (x₀ + t • x₁) o s else 0 := by
      funext t
      rw [Graph.back_eq_ite]
      simp only [hvo, ↓reduceIte, Polynomial.deriv]
    rw [e]
    refine ((hNp θ x₀ x₁).comp _).mul (PolyLe.sum _ fun s _ => ?_)
    by_cases h : G.adj v s
    · simp only [h, ↓reduceIte]
      refine PolyLe.const_mul _ ((hN s h θ x₀ x₁).mono ?_)
      have := single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (mem_univ s)
      simpa [B, h] using this
    · simp only [h, ↓reduceIte]
      exact (polyLe_const 0).mono (Nat.zero_le _)

/-- **The gradient of a network with polynomial activation is polynomial in the input along
every line, with a degree bound independent of the parameter, the line, the output and the
coordinate.** -/
theorem exists_polyLe_field (P : ℝ[X]) :
    ∃ N, ∀ (θ : G.Param) (x₀ x₁ : G.Input → ℝ) (o : G.Output) (i : G.Index),
      PolyLe (fun t => (G.family (fun z => P.eval z) ∅).field θ (x₀ + t • x₁) o i) N := by
  have hσ : Differentiable ℝ fun z => P.eval z := Polynomial.differentiable P
  choose Nb hNb using fun (o v : V) => exists_polyLe_back (G := G) P o v
  choose Na hNa using fun (v : V) => exists_polyLe_act (G := G) P v
  refine ⟨∑ o, ∑ v, Nb o v + ∑ a, Na a, fun θ x₀ x₁ o i => ?_⟩
  have hb : ∀ v, Nb o v ≤ ∑ o, ∑ v, Nb o v := fun v =>
    (single_le_sum (f := fun v => Nb o v) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
      (single_le_sum (f := fun o => ∑ v, Nb o v) (fun _ _ => Nat.zero_le _) (mem_univ (o : V)))
  rcases i with e | u
  · simp only [Graph.field_apply_edge hσ]
    exact ((hNb o e.1.2 θ x₀ x₁).mul (hNa e.1.1 θ x₀ x₁)).mono (add_le_add (hb _)
      (single_le_sum (f := Na) (fun _ _ => Nat.zero_le _) (mem_univ _)))
  · have e : ∀ t : ℝ, (G.family (fun z => P.eval z) ∅).field θ (x₀ + t • x₁) o (Sum.inr u)
        = G.back (fun z => P.eval z) θ (x₀ + t • x₁) o u.1 := by
      intro t
      have := Graph.bias_field hσ θ (x₀ + t • x₁) o u.1
      simp only [Graph.bias, u.2, ↓reduceDIte] at this
      exact this
    simp only [e]
    exact (hNb o u.1 θ x₀ x₁).mono ((hb _).trans (Nat.le_add_right _ _))

end PolyLine

end ConservationLaws
