/-
The gradient field of a network with polynomial activation is a polynomial function of the
input and the parameter jointly (needed by WP-B1 of the blueprint `polynomial-b2` to write
the frozen system `(t g(t v, y), q(t v, y))` as polynomial data over `ℝ[v, y]`).

* `IsPolyFn c f`: `f z = p(c z)` for a real polynomial `p` in the coordinates `c z`.
* `exists_isPolyFn_field`: on a graph `G` with activation `σ = P`, every coordinate of the field
  `(x, θ) ↦ ∇_θ f_o(θ, x)` is a polynomial in the coordinates `(x, θ)`.
(The same proof structure as `PolyLine.exists_polyLe_field`, which treats lines in `x`.)
-/
import ConservationLaws.Backprop
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset Graph
open scoped Classical

/-- `f` is a polynomial function of the coordinates `c`. -/
def IsPolyFn {E ι : Type*} (c : E → ι → ℝ) (f : E → ℝ) : Prop :=
  ∃ p : MvPolynomial ι ℝ, ∀ z, f z = eval (c z) p

namespace IsPolyFn

variable {E ι : Type*} {c : E → ι → ℝ} {f g : E → ℝ}

theorem const (c : E → ι → ℝ) (a : ℝ) : IsPolyFn c fun _ => a := ⟨C a, fun z => by simp⟩

theorem coord (c : E → ι → ℝ) (i : ι) : IsPolyFn c fun z => c z i := ⟨X i, fun z => by simp⟩

theorem add (hf : IsPolyFn c f) (hg : IsPolyFn c g) : IsPolyFn c fun z => f z + g z := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun z => by simp [hp, hq]⟩

theorem mul (hf : IsPolyFn c f) (hg : IsPolyFn c g) : IsPolyFn c fun z => f z * g z := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun z => by simp [hp, hq]⟩

theorem sum {κ : Type*} (s : Finset κ) {F : κ → E → ℝ} (h : ∀ k ∈ s, IsPolyFn c (F k)) :
    IsPolyFn c fun z => ∑ k ∈ s, F k z := by
  induction s using Finset.induction_on with
  | empty => simpa using const c 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (mem_insert_self _ _)).add (ih fun k' hk' => h k' (mem_insert_of_mem hk'))

theorem polyComp (P : Polynomial ℝ) (hf : IsPolyFn c f) : IsPolyFn c fun z => P.eval (f z) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨Polynomial.aeval p P, fun z => ?_⟩
  show P.eval (f z) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← hp z]
  have : (eval (c z)).comp (algebraMap ℝ (MvPolynomial ι ℝ)) = RingHom.id ℝ := by ext; simp
  rw [this]; rfl

/-- Composition with a map whose coordinates are polynomial. -/
theorem comp {E' κ : Type*} {c' : E' → κ → ℝ} (hf : IsPolyFn c f) {φ : E' → E}
    (hφ : ∀ i, IsPolyFn c' fun z => c (φ z) i) : IsPolyFn c' (f ∘ φ) := by
  obtain ⟨p, hp⟩ := hf
  choose r hr using hφ
  refine ⟨bind₁ r p, fun z => ?_⟩
  simp only [Function.comp_apply, hp]
  show eval₂Hom (RingHom.id ℝ) (c (φ z)) p = eval₂Hom (RingHom.id ℝ) (c' z) (bind₁ r p)
  rw [eval₂Hom_bind₁]
  exact congrArg (fun x => eval₂Hom (RingHom.id ℝ) x p) (funext fun i => hr i z)

end IsPolyFn

/-! ### Networks -/

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The coordinates `(x, θ)` of an input and a parameter. -/
def xθ (z : (G.Input → ℝ) × G.Param) : G.Input ⊕ G.Index → ℝ := Sum.elim z.1 fun i => z.2 i

theorem isPolyFn_weight (a v : V) :
    IsPolyFn (xθ (G := G)) fun z => weight z.2 a v := by
  unfold weight
  by_cases h : G.adj a v
  · simp only [h, ↓reduceDIte]
    exact IsPolyFn.coord (xθ (G := G)) (Sum.inr (Sum.inl ⟨(a, v), h⟩))
  · simpa [h] using IsPolyFn.const (xθ (G := G)) 0

theorem isPolyFn_bias (v : V) : IsPolyFn (xθ (G := G)) fun z => bias z.2 v := by
  unfold bias
  by_cases h : G.biased v
  · simp only [h, ↓reduceDIte]
    exact IsPolyFn.coord (xθ (G := G)) (Sum.inr (Sum.inr ⟨v, h⟩))
  · simpa [h] using IsPolyFn.const (xθ (G := G)) 0

variable (P : Polynomial ℝ)

theorem isPolyFn_pre (v : V) :
    IsPolyFn (xθ (G := G)) fun z => G.pre (fun u => P.eval u) z.2 z.1 v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    have e : (fun z : (G.Input → ℝ) × G.Param => G.pre (fun u => P.eval u) z.2 z.1 v) = fun z =>
        (∑ a, if G.adj a v then weight z.2 a v * G.act (fun u => P.eval u) z.2 z.1 a else 0)
          + bias z.2 v := funext fun z => Graph.pre_eq_sum_ite _ _ _ v
    rw [e]
    refine (IsPolyFn.sum _ fun a _ => ?_).add (isPolyFn_bias v)
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte]
      refine (isPolyFn_weight a v).mul ?_
      by_cases ha : G.IsInput a
      · simp only [Graph.act_of_isInput _ _ _ ha]
        exact IsPolyFn.coord (xθ (G := G)) (Sum.inl ⟨a, ha⟩)
      · simp only [Graph.act_of_not_isInput _ _ _ ha]
        exact (ih a h).polyComp P
    · simpa [h] using IsPolyFn.const (xθ (G := G)) 0

theorem isPolyFn_act (v : V) :
    IsPolyFn (xθ (G := G)) fun z => G.act (fun u => P.eval u) z.2 z.1 v := by
  by_cases ha : G.IsInput v
  · simp only [Graph.act_of_isInput _ _ _ ha]
    exact IsPolyFn.coord (xθ (G := G)) (Sum.inl ⟨v, ha⟩)
  · simp only [Graph.act_of_not_isInput _ _ _ ha]
    exact (isPolyFn_pre P v).polyComp P

theorem isPolyFn_back (o v : V) :
    IsPolyFn (xθ (G := G)) fun z => G.back (fun u => P.eval u) z.2 z.1 o v := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = o
    · subst hvo
      simpa using IsPolyFn.const (xθ (G := G)) 1
    have e : (fun z : (G.Input → ℝ) × G.Param => G.back (fun u => P.eval u) z.2 z.1 o v) =
        fun z => P.derivative.eval (G.pre (fun u => P.eval u) z.2 z.1 v)
          * ∑ s, if G.adj v s then weight z.2 v s
            * G.back (fun u => P.eval u) z.2 z.1 o s else 0 := by
      funext z
      rw [Graph.back_eq_ite]
      simp only [hvo, ↓reduceIte, Polynomial.deriv]
    rw [e]
    refine ((isPolyFn_pre P v).polyComp _).mul (IsPolyFn.sum _ fun s _ => ?_)
    by_cases h : G.adj v s
    · simp only [h, ↓reduceIte]
      exact (isPolyFn_weight v s).mul (ih s h)
    · simpa [h] using IsPolyFn.const (xθ (G := G)) 0

/-- **The gradient of a network with polynomial activation is polynomial** in the input and
the parameter jointly. -/
theorem isPolyFn_field (o : G.Output) (i : G.Index) :
    IsPolyFn (xθ (G := G)) fun z => (G.family (fun u => P.eval u) ∅).field z.2 z.1 o i := by
  have hσ : Differentiable ℝ fun u => P.eval u := Polynomial.differentiable P
  rcases i with e | u
  · simp only [Graph.field_apply_edge hσ]
    exact (isPolyFn_back P (o : V) e.1.2).mul (isPolyFn_act P e.1.1)
  · have e : ∀ z : (G.Input → ℝ) × G.Param,
        (G.family (fun u => P.eval u) ∅).field z.2 z.1 o (Sum.inr u)
          = G.back (fun u => P.eval u) z.2 z.1 o u.1 := by
      intro z
      have := Graph.bias_field hσ z.2 z.1 o u.1
      simp only [Graph.bias, u.2, ↓reduceDIte] at this
      exact this
    simp only [e]
    exact isPolyFn_back P (o : V) u.1

end PolyB2

end ConservationLaws
