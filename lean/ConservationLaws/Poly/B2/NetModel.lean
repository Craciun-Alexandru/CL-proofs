/-
WP-B1 of the blueprint `polynomial-b2`: the frozen system of the network
`(1, d_1, …, d_{h+1})` with polynomial activation `P` is a polynomial frozen system.

* `ιY d wb = FB d wb ⊕ Index(tail)`: the coordinates of the slow space `Yt d wb`, and
  `eyL : Yt d wb ≃L[ℝ] (ιY d wb → ℝ)`.
* `exists_rep`: there are polynomials `g : Fin d_1 → ℝ[v, y]`, `q : ιY → ℝ[v, y]` with
  `Rep eyL (gN …) (qN …) g q`, i.e. `gN(v, y)_i = g_i(v, y)` and `qN(v, y)_j = q_j(v, y)`.
  Hence every polynomial word evaluates into `lieEval (auxB2 … y) (v, 0)` (`Rep.evW_mem_lieEval`).
-/
import ConservationLaws.Poly.B2.Eval
import ConservationLaws.Poly.B2.NetPoly
import ConservationLaws.Poly.B2.Good

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset PolySplit PolyFrame PolyNet PolyRead Graph
open scoped Classical

variable {h : ℕ} {d : Fin (h + 2) → ℕ} {wb : Prop}

/-- The coordinates of the slow space: first biases and tail parameters. -/
abbrev ιY (d : Fin (h + 2) → ℕ) (wb : Prop) : Type := FB d wb ⊕ (layered (dt d) wb).Index

/-- The coordinates of the slow space, as a linear equivalence. -/
noncomputable def eyLin : Yt d wb ≃ₗ[ℝ] (ιY d wb → ℝ) :=
  ((LinearEquiv.refl ℝ (FB d wb → ℝ)).prodCongr
    (WithLp.linearEquiv 2 ℝ ((layered (dt d) wb).Index → ℝ))).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm

/-- The coordinates of the slow space, as a continuous linear equivalence. -/
noncomputable def eyL : Yt d wb ≃L[ℝ] (ιY d wb → ℝ) :=
  (eyLin (d := d) (wb := wb)).toContinuousLinearEquiv

@[simp] theorem eyL_inl (y : Yt d wb) (r : FB d wb) : eyL y (Sum.inl r) = y.1 r := by
  simp [eyL, eyLin]

@[simp] theorem eyL_inr (y : Yt d wb) (e : (layered (dt d) wb).Index) :
    eyL y (Sum.inr e) = y.2 e := by
  simp [eyL, eyLin]

/-- The coordinates of a point `(v, y)`. -/
noncomputable def vyL : (Vt d × Yt d wb) ≃ₗ[ℝ] (Fin (dt d 0) ⊕ ιY d wb → ℝ) :=
  ((LinearEquiv.refl ℝ (Vt d)).prodCongr (eyLin (d := d) (wb := wb))).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin (dt d 0)) (ιY d wb) ℝ ℝ).symm

theorem vyL_apply (p : Vt d × Yt d wb) : vyL p = vy p.1 (eyL p.2) := by
  funext x
  rcases x with i | j
  · simp [vyL, vy]
  · simp [vyL, vy, eyL]

/-- A linear function of `(v, y)` is a polynomial in the coordinates. -/
theorem isPolyFn_linear (ℓ : (Vt d × Yt d wb) →ₗ[ℝ] ℝ) :
    IsPolyFn (fun p : Vt d × Yt d wb => vy p.1 (eyL p.2)) ℓ := by
  set ℓ' : (Fin (dt d 0) ⊕ ιY d wb → ℝ) →ₗ[ℝ] ℝ :=
    ℓ.comp (vyL (d := d) (wb := wb)).symm.toLinearMap
  refine ⟨∑ x, C (ℓ' fun j => if x = j then 1 else 0) * X x, fun p => ?_⟩
  have e : ℓ p = ℓ' (vyL p) := by simp [ℓ']
  rw [e, LinearMap.pi_apply_eq_sum_univ ℓ' (vyL p), vyL_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, eval_C, eval_X, smul_eq_mul, mul_comm]

/-- A linear function of the gradient of a network is a polynomial in `(x, θ)`. -/
theorem isPolyFn_linear_param {V : Type*} [Fintype V] {G : Graph V} (P : Polynomial ℝ)
    (o : G.Output) (ℓ : G.Param →ₗ[ℝ] ℝ) :
    IsPolyFn (xθ (G := G)) fun z => ℓ ((G.family (fun u => P.eval u) ∅).field z.2 z.1 o) := by
  have e : ∀ z : (G.Input → ℝ) × G.Param, ℓ ((G.family (fun u => P.eval u) ∅).field z.2 z.1 o)
      = ∑ i, (G.family (fun u => P.eval u) ∅).field z.2 z.1 o i
          * ℓ (EuclideanSpace.single i (1 : ℝ)) := by
    intro z
    conv_lhs => rw [euclid_sum ((G.family (fun u => P.eval u) ∅).field z.2 z.1 o)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr
    exact Subsingleton.elim _ _
  simp only [e]
  exact IsPolyFn.sum _ fun i _ => (isPolyFn_field P o i).mul (IsPolyFn.const _ _)

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

/-- A linear function of the network gradient at the input `1` and the parameter `Φ(v, y)` is a
polynomial in `(v, y)`. -/
theorem isPolyFn_F (ℓ : (layered d wb).Param →ₗ[ℝ] ℝ) :
    IsPolyFn (fun p : Vt d × Yt d wb => vy p.1 (eyL p.2))
      fun p => ℓ (F hd hh (σP P) (Φ hd0 p.1 p.2) 1) := by
  have h1 := isPolyFn_linear_param (G := layered d wb) P (outF hd hh) ℓ
  have h2 := h1.comp (φ := fun p : Vt d × Yt d wb => ((xs 1 : (layered d wb).Input → ℝ),
    ΦL hd0 p)) (c' := fun p : Vt d × Yt d wb => vy p.1 (eyL p.2)) (fun x => ?_)
  · convert h2 using 2 with p
    simp only [Function.comp_apply, F, ΦL_apply]
  · rcases x with u | e
    · simpa [xθ, xs] using IsPolyFn.const (fun p : Vt d × Yt d wb => vy p.1 (eyL p.2)) 1
    · simp only [xθ, Sum.elim_inr]
      exact isPolyFn_linear
        ((LinearMap.proj (R := ℝ) (φ := fun _ : (layered d wb).Index => ℝ) e).comp
          ((WithLp.linearEquiv 2 ℝ ((layered d wb).Index → ℝ)).toLinearMap.comp
            (ΦL hd0 : (Vt d × Yt d wb) →L[ℝ] (layered d wb).Param).toLinearMap))

/-- **The frozen system of the network is polynomial** (blueprint `polynomial-b2` §1, §10
conventions): `gN(v, y)_i = g_i(v, y)`, `qN(v, y)_j = q_j(v, y)` for real polynomials. -/
theorem exists_rep : ∃ (g : Fin (dt d 0) → A (dt d 0) (ιY d wb))
    (q : ιY d wb → A (dt d 0) (ιY d wb)),
    Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q := by
  have hg : ∀ i, IsPolyFn (fun p : Vt d × Yt d wb => vy p.1 (eyL p.2))
      fun p => gN hd hd0 hh (σP P) (p.1, p.2) i := fun i =>
    isPolyFn_F hd hd0 hh P ((LinearMap.proj i).comp
      (wtL hd0 : (layered d wb).Param →L[ℝ] Vt d).toLinearMap)
  have hq : ∀ j, IsPolyFn (fun p : Vt d × Yt d wb => vy p.1 (eyL p.2))
      fun p => eyL (qN hd hd0 hh (σP P) (p.1, p.2)) j := fun j =>
    isPolyFn_F hd hd0 hh P ((LinearMap.proj j).comp ((eyLin (d := d) (wb := wb)).toLinearMap.comp
      ((btYL (d := d)).prod tPL : (layered d wb).Param →L[ℝ] Yt d wb).toLinearMap))
  choose g hg' using hg
  choose q hq' using hq
  exact ⟨g, q, ⟨fun v y i => hg' i (v, y), fun v y j => hq' j (v, y)⟩⟩

end PolyB2

end ConservationLaws
