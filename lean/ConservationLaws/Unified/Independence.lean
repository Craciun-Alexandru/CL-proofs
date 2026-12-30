/-
Linear independence of the gradients of the balances and of the first two terms of the
activations, preserved by adding a layer. Paper: Appendix D (sections/appendix/d-monomial.tex),
`app-sec:cases`.

* `LowerIndep.layer`, `LowerIndep.readoutBal`: if the gradients of the balances below the last
  layer are linearly independent at `θ`, the neurons of the last layer with a balance are
  distinct, `r ≠ 0`, and the new weights have a nonzero entry in every column of a neuron with a
  balance, then the gradients of the balances of the new network are linearly independent.
* `twoTerms_layer`: if the vectors `a_x(θ)_0` and `a_x(θ)_e` of the coefficients of `δ^0` and
  `δ^e` of the activations are linearly independent, then for suitable new weights so are those of
  a new layer of width at least two.
-/
import ConservationLaws.Unified.Free

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial

/-! ### Gradients -/

section grad

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]

theorem grad_sub {σ : Type*} (A B : MvPolynomial σ ℝ) (θ : σ → ℝ) :
    grad (A - B) θ = grad A θ - grad B θ := by
  funext i; simp [grad]

theorem grad_rename_inl_inl (p : MvPolynomial ι ℝ) (θ : ι → ℝ) (V : β → ℝ) (a : ι) :
    grad (rename (Sum.inl : ι → ι ⊕ β) p) (Sum.elim θ V) (Sum.inl a) = grad p θ a := by
  simp [grad, pderiv_inl_rename_inl, eval_rename_inl]

theorem grad_rename_inl_inr (p : MvPolynomial ι ℝ) (θ : ι → ℝ) (V : β → ℝ) (b : β) :
    grad (rename (Sum.inl : ι → ι ⊕ β) p) (Sum.elim θ V) (Sum.inr b) = 0 := by
  simp [grad, pderiv_inr_rename_inl]

theorem grad_sq_sum_inl {γ : Type*} (s : Finset γ) (f : γ → β) (c : ℝ) (y : ι ⊕ β → ℝ)
    (a : ι) : grad (C c * ∑ i ∈ s, (X (Sum.inr (f i)) : MvPolynomial (ι ⊕ β) ℝ) ^ 2) y
      (Sum.inl a) = 0 := by
  simp only [grad]; rw [pderiv_inl_sq_sum, map_zero]

theorem grad_sq_sum_inr {γ : Type*} (s : Finset γ) (f : γ → β) (c : ℝ) (y : ι ⊕ β → ℝ)
    (b : β) : grad (C c * ∑ i ∈ s, (X (Sum.inr (f i)) : MvPolynomial (ι ⊕ β) ℝ) ^ 2) y
      (Sum.inr b) = c * ∑ i ∈ s, if f i = b then 2 * y (Sum.inr b) else 0 := by
  simp only [grad]; rw [pderiv_inr_sq_sum]
  simp [apply_ite (eval y)]

theorem sum_smul_apply {κ σ : Type*} [Fintype κ] (g : κ → ℝ) (G : κ → σ → ℝ) (i : σ) :
    (∑ ν, g ν • G ν) i = ∑ ν, g ν * G ν i := by
  simp [Finset.sum_apply]

end grad

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n}

/-- The gradients of the balances below the last layer are linearly independent at `θ`. -/
def LowerIndep (𝔞 : FeatSys ι 𝒳 n) (θ : ι → ℝ) : Prop :=
  LinearIndependent ℝ fun ν => grad (𝔞.lower ν) θ

variable {θ : ι → ℝ} {r : ℕ}

theorem readoutBal_inl (ν : 𝔞.κ) : 𝔞.readoutBal r (Sum.inl ν) = rename Sum.inl (𝔞.lower ν) :=
  rfl

theorem readoutBal_inr (t : 𝔞.τ) : 𝔞.readoutBal r (Sum.inr t) =
    rename Sum.inl (𝔞.rho t) - C ((r : ℝ) / 2) * X (Sum.inr (𝔞.nb t)) ^ 2 := rfl

/-- **Independence of the gradients of the balances**, preserved by adding a layer. -/
theorem LowerIndep.layer (h : 𝔞.LowerIndep θ) (hnb : Function.Injective 𝔞.nb) (hr : r ≠ 0)
    {m : ℕ} {V : Fin m × Fin n → ℝ} (hV : ∀ t, ∃ i, V (i, 𝔞.nb t) ≠ 0) :
    (𝔞.layer r m).LowerIndep (Sum.elim θ V) := by
  rw [LowerIndep, Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have hinr : ∀ t i k, grad ((𝔞.layer r m).lower (Sum.inr t)) (Sum.elim θ V) (Sum.inr (i, k)) =
      if k = 𝔞.nb t then -((r : ℝ) * V (i, k)) else 0 := by
    intro t i k
    rw [layer_lower_inr, grad_sub, Pi.sub_apply, grad_rename_inl_inr, grad_sq_sum_inr]
    split_ifs with hk
    · subst hk
      simp only [Prod.mk.injEq, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Sum.elim_inr]
      ring
    · simp [Prod.mk.injEq, Ne.symm hk]
  have ht : ∀ t, g (Sum.inr t) = 0 := by
    intro t
    obtain ⟨i, hi⟩ := hV t
    have := congrFun hg (Sum.inr (i, 𝔞.nb t))
    rw [sum_smul_apply, Pi.zero_apply] at this
    change ∑ ν' : 𝔞.κ ⊕ 𝔞.τ, g ν' * _ = 0 at this
    rw [Fintype.sum_sum_type] at this
    simp only [layer_lower_inl, grad_rename_inl_inr, mul_zero, Finset.sum_const_zero, zero_add,
      hinr, mul_ite, mul_zero] at this
    rw [Finset.sum_eq_single t (fun b _ hb => by
      simp [show ¬ 𝔞.nb t = 𝔞.nb b from fun h => hb (hnb h).symm]) (by simp)] at this
    simp only [↓reduceIte] at this
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    have := mul_eq_zero.1 this
    rcases this with h0 | h0
    · exact h0
    · exact absurd (neg_eq_zero.1 h0) (mul_ne_zero hr' hi)
  have hl : ∀ ν, g (Sum.inl ν) = 0 := by
    refine h (fun ν => g (Sum.inl ν)) (funext fun a => ?_)
    have := congrFun hg (Sum.inl a)
    rw [sum_smul_apply, Pi.zero_apply] at this
    change ∑ ν' : 𝔞.κ ⊕ 𝔞.τ, g ν' * _ = 0 at this
    rw [Fintype.sum_sum_type] at this
    simp only [ht, zero_mul, Finset.sum_const_zero, add_zero, layer_lower_inl,
      grad_rename_inl_inl] at this
    rw [sum_smul_apply, this, Pi.zero_apply]
  rintro (ν | t)
  · exact hl ν
  · exact ht t

/-- **Independence of the gradients of the balances** of the network with one linear output. -/
theorem LowerIndep.readoutBal (h : 𝔞.LowerIndep θ) (hnb : Function.Injective 𝔞.nb) (hr : r ≠ 0)
    {w : Fin n → ℝ} (hw : ∀ t, w (𝔞.nb t) ≠ 0) :
    LinearIndependent ℝ fun b => grad (𝔞.readoutBal r b) (Sum.elim θ w) := by
  rw [LowerIndep, Fintype.linearIndependent_iff] at h
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hinr : ∀ t k, grad (𝔞.readoutBal r (Sum.inr t)) (Sum.elim θ w) (Sum.inr k) =
      if k = 𝔞.nb t then -((r : ℝ) * w k) else 0 := by
    intro t k
    rw [readoutBal_inr, show (X (Sum.inr (𝔞.nb t)) ^ 2 : MvPolynomial (ι ⊕ Fin n) ℝ) =
      ∑ i ∈ {()}, X (Sum.inr ((fun _ : Unit => 𝔞.nb t) i)) ^ 2 by simp,
      grad_sub, Pi.sub_apply, grad_rename_inl_inr, grad_sq_sum_inr]
    by_cases hk : k = 𝔞.nb t
    · subst hk; simp; ring
    · simp [hk, Ne.symm hk]
  have ht : ∀ t, g (Sum.inr t) = 0 := by
    intro t
    have := congrFun hg (Sum.inr (𝔞.nb t))
    rw [sum_smul_apply, Fintype.sum_sum_type] at this
    simp only [readoutBal_inl, grad_rename_inl_inr, mul_zero, Finset.sum_const_zero,
      zero_add, hinr, mul_ite, mul_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single t (fun b _ hb => by
      simp [show ¬ 𝔞.nb t = 𝔞.nb b from fun h => hb (hnb h).symm]) (by simp)] at this
    simp only [↓reduceIte] at this
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (neg_eq_zero.1 h0) (mul_ne_zero hr' (hw t))
  have hl : ∀ ν, g (Sum.inl ν) = 0 := by
    refine h (fun ν => g (Sum.inl ν)) (funext fun a => ?_)
    have := congrFun hg (Sum.inl a)
    rw [sum_smul_apply, Fintype.sum_sum_type] at this
    simp only [ht, zero_mul, Finset.sum_const_zero, add_zero, readoutBal_inl,
      grad_rename_inl_inl, Pi.zero_apply] at this
    rw [sum_smul_apply, this, Pi.zero_apply]
  rintro (ν | t)
  · exact hl ν
  · exact ht t

/-! ### Independence of the first two terms -/

theorem A0_layer (m : ℕ) (x : 𝒳) (V : Fin m × Fin n → ℝ) (i : Fin m) :
    (𝔞.layer r m).A0 x (Sum.elim θ V) i = (∑ k, V (i, k) * 𝔞.A0 x θ k) ^ r := by
  simp only [A0, coeff_zero_layer, map_pow, eval_coeff_pre]

theorem Ae_layer {e : ℕ} (hz : 𝔞.ZeroBelow e) (he : 0 < e) (m : ℕ) (x : 𝒳)
    (V : Fin m × Fin n → ℝ) (i : Fin m) :
    (𝔞.layer r m).Ae e x (Sum.elim θ V) i = (r : ℝ) * (∑ k, V (i, k) * 𝔞.A0 x θ k) ^ (r - 1) *
      ∑ k, V (i, k) * 𝔞.Ae e x θ k := by
  simp only [Ae, A0, coeff_e_layer hz he, map_mul, map_pow, smul_eval, eval_coeff_pre]

/-- **Independence of the first two terms**, preserved by adding a layer of width at least two
(choose two rows `v` with `(⟨v, a_x(θ)_0⟩, ⟨v, a_x(θ)_e⟩) = (1, 0)` and `(1, 1)`). -/
theorem twoTerms_layer {e : ℕ} (hz : 𝔞.ZeroBelow e) (he : 0 < e) (hr : 1 ≤ r) {m : ℕ}
    (hm : 2 ≤ m) {x : 𝒳} (hA : LinearIndependent ℝ ![𝔞.A0 x θ, 𝔞.Ae e x θ]) :
    ∃ V : Fin m × Fin n → ℝ, LinearIndependent ℝ
      ![(𝔞.layer r m).A0 x (Sum.elim θ V), (𝔞.layer r m).Ae e x (Sum.elim θ V)] := by
  obtain ⟨v0, hv0⟩ := exists_sum_mul_eq hA ![1, 0]
  obtain ⟨v1, hv1⟩ := exists_sum_mul_eq hA ![1, 1]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨fun q => if q.1 = i0 then v0 q.2 else v1 q.2, ?_⟩
  have s0 : ∑ k, v0 k * 𝔞.A0 x θ k = 1 := by simpa using hv0 0
  have t0 : ∑ k, v0 k * 𝔞.Ae e x θ k = 0 := by simpa using hv0 1
  have s1 : ∑ k, v1 k * 𝔞.A0 x θ k = 1 := by simpa using hv1 0
  have t1 : ∑ k, v1 k * 𝔞.Ae e x θ k = 1 := by simpa using hv1 1
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have e0 := congrFun hab i0
  have e1 := congrFun hab i1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A0_layer,
    Ae_layer hz he, ↓reduceIte, h01, s0, t0, s1, t1, one_pow, mul_one, mul_zero,
    add_zero] at e0 e1
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  refine ⟨e0, ?_⟩
  rw [e0, zero_add] at e1
  exact (mul_eq_zero.1 e1).resolve_right hr'

end FeatSys

end Unified

end ConservationLaws
