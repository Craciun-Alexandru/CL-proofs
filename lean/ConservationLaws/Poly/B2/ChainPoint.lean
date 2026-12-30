/-
WP-B2 of the blueprint `polynomial-b2` (§2.1 WD(a) for the network, §2.2 the chain point).

For the bias-free network `(1, d_1, …, d_{h+1})` with activation `P` and any polynomial
representation `Rep eyL (gN …) (qN …) g q` of its frozen system:
* `rowDiv_g` (Lemma WD(a), the generators): if `P` has no monomial of degree `1, …, r − 1`,
  then `v_i^{r−1} ∣ g_i` in `ℝ[v, y]`, because `g_i = P'(v_i) Γ_i` with `Γ_i` polynomial
  (`gN_eq`: `gN(v, y)_i = P'(v_i) G_i(P(v); y)`).
* `specY_g_ystar` (Lemma DIAG, the chain point `y* = (0, ϑch 1)`): at `y*`,
  `g_i(v, y*) = P'(v_i) (i + 1) K(Σ_j (j + 1) P(v_j))` with `K = PolyChain.Kc P h 0 ≠ 0`.
-/
import ConservationLaws.Poly.B2.NetModel
import ConservationLaws.Poly.B2.Diagonal
import ConservationLaws.Poly.Chain
import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset PolySplit PolyFrame PolyNet PolyRead PolyChain Graph
open scoped Classical

-- Use the classical `Decidable False` everywhere, as in `NetModel` and `Good` (generic in `wb`).
attribute [-instance] instDecidableFalse

variable {h : ℕ} {d : Fin (h + 2) → ℕ}

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) (P : Polynomial ℝ)

/-- The coordinates `(v, y)` used for polynomial representations. -/
noncomputable abbrev cvy (p : Vt d × Yt d False) : Fin (dt d 0) ⊕ ιY d False → ℝ :=
  vy p.1 (eyL p.2)

theorem eval_polyAeval {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℝ) (Q : Polynomial ℝ) :
    eval x (Polynomial.aeval p Q) = Q.eval (eval x p) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have : (eval x).comp (algebraMap ℝ (MvPolynomial σ ℝ)) = RingHom.id ℝ := by ext; simp
  rw [this]; rfl

theorem bfull_false (b : FB d False → ℝ) : bfull b = 0 := by
  funext i; simp [bfull]

/-- The functions `G_i(P(v); y)` are polynomial in `(v, y)`. -/
theorem isPolyFn_Gi (i : Fin (dt d 0)) :
    IsPolyFn (cvy (d := d)) fun p => Gi hd (σP P) p.2.2 (tin fun j => P.eval (p.1 j)) i := by
  have h1 : IsPolyFn (xθ (G := layered (dt d) False)) fun z =>
      Gi hd (σP P) z.2 z.1 i := by
    unfold Gi
    exact IsPolyFn.sum _ fun t _ => (isPolyFn_weight _ _).mul (isPolyFn_back P _ _)
  have h2 := h1.comp (φ := fun p : Vt d × Yt d False =>
    ((tin fun j => P.eval (p.1 j) : (layered (dt d) False).Input → ℝ), p.2.2))
    (c' := cvy (d := d)) (fun x => ?_)
  · exact h2
  · rcases x with u | e
    · obtain ⟨⟨ℓ, k⟩, hu⟩ := u
      have hℓ : ℓ = 0 := Fin.ext ((layered.isInput_iff (dt_pos hd) _).mp hu)
      subst hℓ
      simp only [xθ, Sum.elim_inl, tin]
      exact (IsPolyFn.coord _ (Sum.inl k)).polyComp P
    · simp only [xθ, Sum.elim_inr]
      have := IsPolyFn.coord (cvy (d := d)) (Sum.inr (Sum.inr e))
      simpa [cvy, vy] using this

/-- `P'(v_i)` divides `g_i`. -/
theorem g_eq_mul {g : Fin (dt d 0) → A (dt d 0) (ιY d False)}
    {q : ιY d False → A (dt d 0) (ιY d False)}
    (hR : Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q) (i : Fin (dt d 0)) :
    ∃ Γ, g i = Polynomial.aeval (X (Sum.inl i)) (Polynomial.derivative P) * Γ := by
  obtain ⟨Γ, hΓ⟩ := isPolyFn_Gi hd P i
  refine ⟨Γ, MvPolynomial.funext fun x => ?_⟩
  set v : Vt d := fun k => x (Sum.inl k)
  set y : Yt d False := (eyL (d := d) (wb := False)).symm fun j => x (Sum.inr j)
  have hx : x = vy v (eyL y) := by
    funext z; rcases z with k | j <;> simp [v, y, vy]
  rw [hx, ← hR.fast v y i, gN_eq hd hd0 hh (Polynomial.differentiable P), map_mul,
    ← hΓ (v, y)]
  simp only [bfull_false, Pi.zero_apply, add_zero, Polynomial.deriv]
  congr 1
  rw [eval_polyAeval, eval_X]
  rfl

/-- **Lemma WD(a) for the network** (blueprint §2.1): `v_i^{r−1} ∣ g_i`. -/
theorem rowDiv_g {r : ℕ} (hr : ∀ k, 0 < k → k < r → P.coeff k = 0)
    {g : Fin (dt d 0) → A (dt d 0) (ιY d False)} {q : ιY d False → A (dt d 0) (ιY d False)}
    (hR : Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q) (i : Fin (dt d 0)) :
    X (Sum.inl i) ^ (r - 1) ∣ g i := by
  obtain ⟨Γ, hΓ⟩ := g_eq_mul hd hd0 hh P hR i
  rw [hΓ]
  refine dvd_mul_of_dvd_left ?_ _
  have hdiv : (Polynomial.X : Polynomial ℝ) ^ (r - 1) ∣ Polynomial.derivative P := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_derivative, hr (k + 1) (by omega) (by omega), zero_mul]
  obtain ⟨R, hR'⟩ := hdiv
  rw [hR', map_mul, map_pow, Polynomial.aeval_X]
  exact dvd_mul_right _ _

/-- The chain point `y* = (0, ϑch 1)` (blueprint §2.2). -/
noncomputable def ystar : Yt d False := (0, ϑch 1)

/-- The chain polynomial `K = Kc P h 0`. -/
noncomputable abbrev Kst (h : ℕ) : Polynomial ℝ := Kc P h 0

/-- **The frozen fast field at the chain point** (blueprint §2.2):
`g_i(v, y*) = P'(v_i) (i + 1) K(Σ_j (j + 1) P(v_j))`. -/
theorem specY_g_ystar {g : Fin (dt d 0) → A (dt d 0) (ιY d False)}
    {q : ιY d False → A (dt d 0) (ιY d False)}
    (hR : Rep eyL (gN hd hd0 hh (σP P)) (qN hd hd0 hh (σP P)) g q) (i : Fin (dt d 0)) :
    specY (eyL (ystar (d := d))) (g i)
      = Polynomial.aeval (X i) (Polynomial.derivative P) * C ((i : ℝ) + 1)
        * Polynomial.aeval (∑ j : Fin (dt d 0), C ((j : ℝ) + 1) * Polynomial.aeval (X j) P)
          (Kst P h) := by
  refine MvPolynomial.funext fun v => ?_
  rw [eval_specY, ← hR.fast v ystar i, gN_eq hd hd0 hh (Polynomial.differentiable P)]
  simp only [ystar, bfull_false, Pi.zero_apply, add_zero, Polynomial.deriv]
  rw [Gi_chain hd 1 P _ hh i]
  simp only [map_mul, MvPolynomial.eval_C, eval_polyAeval, eval_X, map_sum, S, Kst]
  simp only [mul_one, eval_polyAeval, eval_X, MvPolynomial.eval_C]
  ring

end PolyB2

end ConservationLaws
