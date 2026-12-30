/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Heavy.TailPoly
import ConservationLaws.Heavy.A2Red

/-!
# The tail gradient fields as polynomial fields

For the tail network `T = layered (dt d) True` (widths `(d_1, …, d_{h+1})`, biases) and the
polynomial activation `P`, in the coordinates `x = (ϑ_l)_l` of the tail parameters:

* `Gpoly A`: the tail output `G(A; ϑ)` at the input `A` as a polynomial in `ϑ`;
* `Xp A l = ∂_l Gpoly A`: the gradient fields `∇_ϑ G(A; ϑ)` (`eval_Xp`);
* `Gp i A = ∑_t W_{t,i} (∇_ϑ G(A; ϑ))_{β_t}`: the functions `G_i(A; ϑ)` (`eval_Gp`); this uses
  `∂_{β_t} G = g_t` (the backward value of the first hidden layer of the tail) and
  `G_i = ∑_t W_{t,i} g_t`.

Blueprint `polynomial-heavy` §4.5 (the data of L(G)).
-/

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace HeavyLG

open MvPolynomial PolySplit PolyRead PolyB2 Graph Finset Heavy HeavyA2 PolyBiasedNet
open scoped Classical

section generic

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The coordinates of a parameter. -/
def crd (θ : G.Param) : G.Index → ℝ := fun i => θ i

/-- **The gradient of a polynomial function of the parameters.** -/
theorem eval_pderiv_eq_field {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : G.Input → ℝ)
    (o : G.Output) (p : MvPolynomial G.Index ℝ) (hp : ∀ θ, G.pre σ θ x o = eval (crd θ) p)
    (θ : G.Param) (l : G.Index) :
    eval (crd θ) (pderiv l p) = (G.family σ ∅).field θ x o l := by
  set e : G.Param := sI l
  have h1 := hasDerivAt_eval_line p (crd θ) (Pi.single l (1 : ℝ))
  simp only [Pi.single_apply] at h1
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)] at h1
  simp only [↓reduceIte, one_mul] at h1
  have e1 : (fun s : ℝ => eval (crd θ + s • (Pi.single l (1 : ℝ) : G.Index → ℝ)) p) =
      fun s => G.pre σ (θ + s • e) x o := by
    funext s
    rw [hp]
    refine congrArg (fun y => eval y p) (funext fun i => ?_)
    simp [crd, e, sI_apply, Pi.single_apply]
  rw [e1] at h1
  have h2 : HasDerivAt (fun s : ℝ => G.pre σ (θ + s • e) x o)
      (fderiv ℝ (fun θ' => G.pre σ θ' x o) θ e) 0 := by
    have hl : HasDerivAt (fun s : ℝ => θ + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    exact (differentiableAt_pre' hσ θ _ _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [h1.unique h2, field_apply_sI]

/-- The weight `W_{a v}` as a polynomial in the coordinates. -/
noncomputable def wP (a v : V) : MvPolynomial G.Index ℝ :=
  if h : G.adj a v then X (Sum.inl ⟨(a, v), h⟩) else 0

theorem eval_wP (θ : G.Param) (a v : V) : eval (crd θ) (wP (G := G) a v) = weight θ a v := by
  unfold wP weight; split_ifs <;> simp [crd]

/-- The bias component of a polynomial vector. -/
noncomputable def bP (Q : G.Index → MvPolynomial G.Index ℝ) (v : V) : MvPolynomial G.Index ℝ :=
  if h : G.biased v then Q (Sum.inr ⟨v, h⟩) else 0

end generic

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (P : Polynomial ℝ)

/-- The tail output `G(A; ϑ)` as a polynomial in the tail parameters. -/
noncomputable def Gpoly (A : Fin (dt d 0) → ℝ) : MvPolynomial (TY d True) ℝ :=
  bind₁ (Sum.elim (fun u => C (tin A u)) X)
    (isPolyFn_pre (G := layered (dt d) True) P (oT hd)).choose

theorem eval_Gpoly (A : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) True).Param) :
    eval (crd ϑ) (Gpoly hd P A) = (layered (dt d) True).pre (σP P) ϑ (tin A) (oT hd) := by
  have hp := (isPolyFn_pre (G := layered (dt d) True) P (oT hd)).choose_spec (tin A, ϑ)
  refine Eq.trans ?_ hp.symm
  rw [Gpoly]
  show eval₂Hom (RingHom.id ℝ) (crd ϑ) (bind₁ _ _) = _
  rw [eval₂Hom_bind₁]
  refine congrArg (fun x => eval₂Hom (RingHom.id ℝ) x _) (funext fun i => ?_)
  rcases i with u | i
  · simp [xθ]
  · simp [xθ, crd]

/-- **The gradient fields of the tail as polynomial fields.** -/
noncomputable def Xp (A : Fin (dt d 0) → ℝ) : TY d True → MvPolynomial (TY d True) ℝ :=
  fun l => pderiv l (Gpoly hd P A)

theorem eval_Xp (A : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) True).Param) (l : TY d True) :
    eval (crd ϑ) (Xp hd P A l) = gradT hd hh P A ϑ l :=
  eval_pderiv_eq_field (Polynomial.differentiable P) (tin A) (outT hd hh) (Gpoly hd P A)
    (fun θ => (eval_Gpoly hd P A θ).symm) ϑ l

/-- **The functions `G_i(A; ϑ)` as polynomials**: `G_i = ∑_t W_{t,i} ∂_{β_t} G`. -/
noncomputable def Gp (i : Fin (dt d 0)) (A : Fin (dt d 0) → ℝ) : MvPolynomial (TY d True) ℝ :=
  ∑ t, wP (G := layered (dt d) True) ⟨0, i⟩ t * bP (Xp hd P A) t

include hh in
theorem eval_Gp (i : Fin (dt d 0)) (A : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) True).Param) :
    eval (crd ϑ) (Gp hd P i A) = GiT hd P i A ϑ := by
  unfold Gp GiT Gi
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, eval_wP]
  by_cases hadj : (layered (dt d) True).adj ⟨0, i⟩ t
  · have hb : (layered (dt d) True).biased t := by
      refine ⟨trivial, ⟨0, ⟨0, dt_pos hd 0⟩⟩, ?_⟩
      rw [layered.adj_iff] at hadj
      simp only [Fin.val_zero] at hadj ⊢
      omega
    have := bias_field (G := layered (dt d) True) (Polynomial.differentiable P) ϑ (tin A)
      (outT hd hh) t
    rw [if_pos hb] at this
    rw [bP, dif_pos hb, eval_Xp hd hh P A ϑ]
    congr 1
    refine Eq.trans ?_ this
    simp [bias, hb, gradT]
  · simp [weight, hadj]

end HeavyLG

end ConservationLaws
