/-
**Exponents along rays of inputs** (blueprint `polynomial-heavy` §4.4, the exponent comparison), for a
network on a graph `G` with polynomial activation.

The output `pre(θ, x)` at a vertex is a polynomial `Hp` in `(x, θ)` (`isPolyFn_pre`). Along the
ray `s ↦ s x` of inputs it is the polynomial `scaleS Hp` in `s` (`eval_scaleS`). If, for every
`(x, θ)`, the polynomial `s ↦ pre(θ, s x)` has only exponents `≡ e mod n`, the same holds for
every linear form of the parameter gradient `s ↦ λ(∇_θ pre(θ, s x))` (`exists_res_field`): the
derivative in `θ` does not touch the exponents in `s` (`coeff_scaleS_pderiv`).
-/
import ConservationLaws.Poly.B2.NetPoly
import ConservationLaws.Heavy.TailPoly
import Mathlib.Algebra.MvPolynomial.Funext
import ConservationLaws.Poly.Read

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Mix

open MvPolynomial Graph PolyB2 Finset

noncomputable section

/-- The coefficients of `f` vanish outside the residue class `e mod n`. -/
def ResZero (n e : ℕ) (f : Polynomial ℝ) : Prop := ∀ j, j % n ≠ e % n → f.coeff j = 0

variable {σv : Type*} [DecidableEq σv] {τv : Type*} [DecidableEq τv]

/-- The substitution `x ↦ s x` on the input variables, as a polynomial in `s`. -/
def scaleS : MvPolynomial (σv ⊕ τv) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (σv ⊕ τv) ℝ) :=
  aeval (Sum.elim (fun u => Polynomial.X * Polynomial.C (X (Sum.inl u)))
    (fun k => Polynomial.C (X (Sum.inr k))))

/-- The point `(s x, θ)`. -/
def scalePt (s : ℝ) (y : σv ⊕ τv → ℝ) : σv ⊕ τv → ℝ :=
  Sum.elim (fun u => s * y (Sum.inl u)) (fun k => y (Sum.inr k))

theorem scaleS_C (a : ℝ) :
    scaleS (C a : MvPolynomial (σv ⊕ τv) ℝ) = Polynomial.C (C a) := by
  rw [scaleS, aeval_C]; rfl

theorem scaleS_X_inl (u : σv) :
    scaleS (X (Sum.inl u) : MvPolynomial (σv ⊕ τv) ℝ) =
      Polynomial.X * Polynomial.C (X (Sum.inl u)) := by
  rw [scaleS, aeval_X]; rfl

theorem scaleS_X_inr (k : τv) :
    scaleS (X (Sum.inr k) : MvPolynomial (σv ⊕ τv) ℝ) = Polynomial.C (X (Sum.inr k)) := by
  rw [scaleS, aeval_X]; rfl

theorem eval_scaleS (p : MvPolynomial (σv ⊕ τv) ℝ) (y : σv ⊕ τv → ℝ) (s : ℝ) :
    ((scaleS p).map (eval y)).eval s = eval (scalePt s y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [scaleS_C, Polynomial.map_C, Polynomial.eval_C, eval_C, eval_C]
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p v hp =>
    have hv : ((scaleS (X v : MvPolynomial (σv ⊕ τv) ℝ)).map (eval y)).eval s =
        eval (scalePt s y) (X v) := by
      rcases v with u | k
      · rw [scaleS_X_inl, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, eval_X, eval_X]
        simp only [scalePt, Sum.elim_inl]
      · rw [scaleS_X_inr, Polynomial.map_C, Polynomial.eval_C, eval_X, eval_X]
        simp only [scalePt, Sum.elim_inr]
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul, hv]

/-- **`∂_θ` does not touch the exponents in `s`**: the coefficients of `scaleS (∂p/∂θ_k)` are
the derivatives of those of `scaleS p`. -/
theorem coeff_scaleS_pderiv (k : τv) (p : MvPolynomial (σv ⊕ τv) ℝ) (j : ℕ) :
    (scaleS (pderiv (Sum.inr k) p)).coeff j = pderiv (Sum.inr k) ((scaleS p).coeff j) := by
  induction p using MvPolynomial.induction_on generalizing j with
  | C a =>
    rw [pderiv_C, map_zero, Polynomial.coeff_zero, scaleS_C, Polynomial.coeff_C]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p v hp =>
    have hL : pderiv (Sum.inr k) (p * X v) =
        p * pderiv (Sum.inr k) (X v) + pderiv (Sum.inr k) p * X v := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (X v)]
    rw [hL, map_add, map_mul, map_mul, Polynomial.coeff_add, map_mul]
    rcases v with u | k'
    · have h0 : pderiv (Sum.inr k) (X (Sum.inl u) : MvPolynomial (σv ⊕ τv) ℝ) = 0 :=
        pderiv_X_of_ne (by simp)
      rw [h0, map_zero, mul_zero, Polynomial.coeff_zero, zero_add, scaleS_X_inl,
        ← mul_assoc, ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
      rcases j with _ | j
      · simp
      · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, hp j, Derivation.leibniz, h0]
        simp [mul_comm]
    · rw [scaleS_X_inr, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, hp j,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      by_cases hk : k = k'
      · subst hk
        rw [pderiv_X_self, map_one, mul_one, mul_one]
        ring
      · have h0 : pderiv (Sum.inr k) (X (Sum.inr k') : MvPolynomial (σv ⊕ τv) ℝ) = 0 :=
          pderiv_X_of_ne (by simpa [eq_comm] using hk)
        rw [h0, map_zero, mul_zero, Polynomial.coeff_zero, zero_add, mul_zero, zero_add, mul_comm]

/-- If along every ray the polynomial `p` has only exponents `≡ e mod n`, the coefficients of
`scaleS p` outside that class vanish. -/
theorem coeff_scaleS_eq_zero {n e : ℕ} {p : MvPolynomial (σv ⊕ τv) ℝ}
    (hp : ∀ y, ∃ q : Polynomial ℝ, ResZero n e q ∧ ∀ s, eval (scalePt s y) p = q.eval s)
    (j : ℕ) (hj : j % n ≠ e % n) : (scaleS p).coeff j = 0 := by
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero]
  obtain ⟨q, hq, hqs⟩ := hp y
  have e1 : (scaleS p).map (eval y) = q := Polynomial.funext fun s => by
    rw [eval_scaleS, hqs]
  have := congrArg (fun f : Polynomial ℝ => f.coeff j) e1
  simp only [Polynomial.coeff_map] at this
  rw [this, hq j hj]

/-- **The parameter derivatives keep the exponents.** -/
theorem resZero_pderiv {n e : ℕ} {p : MvPolynomial (σv ⊕ τv) ℝ}
    (hp : ∀ y, ∃ q : Polynomial ℝ, ResZero n e q ∧ ∀ s, eval (scalePt s y) p = q.eval s)
    (k : τv) (y : σv ⊕ τv → ℝ) :
    ResZero n e ((scaleS (pderiv (Sum.inr k) p)).map (eval y)) := by
  intro j hj
  rw [Polynomial.coeff_map, coeff_scaleS_pderiv, coeff_scaleS_eq_zero hp j hj, map_zero,
    map_zero]

theorem ResZero.add {n e : ℕ} {f g : Polynomial ℝ} (hf : ResZero n e f) (hg : ResZero n e g) :
    ResZero n e (f + g) := fun j hj => by rw [Polynomial.coeff_add, hf j hj, hg j hj, add_zero]

theorem ResZero.smul {n e : ℕ} {f : Polynomial ℝ} (c : ℝ) (hf : ResZero n e f) :
    ResZero n e (c • f) := fun j hj => by rw [Polynomial.coeff_smul, hf j hj, smul_zero]

theorem ResZero.sum {n e : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, ResZero n e (f i)) : ResZero n e (∑ i ∈ s, f i) := fun j hj => by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => hf i hi j hj

/-- **The exponent comparison**: if `X f = g` with `f`, `g` supported in the same residue class
mod `n ≥ 2`, then `g = 0`. -/
theorem eq_zero_of_X_mul {n e : ℕ} (hn : 2 ≤ n) {f g : Polynomial ℝ} (hf : ResZero n e f)
    (hg : ResZero n e g) (h : Polynomial.X * f = g) : g = 0 := by
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j % n = e % n
  · rw [← h]
    rcases j with _ | j
    · simp
    · rw [mul_comm, Polynomial.coeff_mul_X]
      refine hf j fun hj' => ?_
      have h1 : Nat.ModEq n (j + 1) (j + 0) := by
        show (j + 1) % n = (j + 0) % n
        rw [hj, add_zero, hj']
      have h2 := (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_left_cancel' j h1)
      have := Nat.le_of_dvd one_pos h2
      omega
  · exact hg j hj

/-! ### Networks -/

open scoped Classical

variable {V : Type*} [Fintype V] {G : Graph V} (P : Polynomial ℝ)

/-- The output at the vertex `v` as a polynomial in `(x, θ)`. -/
def Hp (v : V) : MvPolynomial (G.Input ⊕ G.Index) ℝ := (isPolyFn_pre (G := G) P v).choose

theorem Hp_spec (v : V) (x : G.Input → ℝ) (θ : G.Param) :
    G.pre (fun u => P.eval u) θ x v = eval (xθ (x, θ)) (Hp (G := G) P v) :=
  (isPolyFn_pre (G := G) P v).choose_spec (x, θ)

/-- The gradient of the output in the parameters is the derivative of `Hp`. -/
theorem field_eq_pderiv (x : G.Input → ℝ) (θ : G.Param) (o : G.Output) (k : G.Index) :
    (G.family (fun u => P.eval u) ∅).field θ x o k =
      eval (xθ (x, θ)) (pderiv (Sum.inr k) (Hp (G := G) P o.1)) := by
  have h1 := hasDerivAt_eval_line (Hp (G := G) P o.1) (xθ (x, θ))
    (Sum.elim 0 (Pi.single k (1 : ℝ)) : G.Input ⊕ G.Index → ℝ)
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, Sum.elim_inr,
    Pi.single_apply] at h1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)] at h1
  simp only [↓reduceIte, one_mul] at h1
  have e1 : (fun s : ℝ => eval (xθ (x, θ) + s • (Sum.elim 0 (Pi.single k (1 : ℝ)) :
      G.Input ⊕ G.Index → ℝ)) (Hp (G := G) P o.1)) =
      fun s => G.pre (fun u => P.eval u) (θ + s • sI k) x o.1 := by
    funext s
    rw [Hp_spec]
    refine congrArg (fun z => eval z _) (funext fun i => ?_)
    rcases i with i | i
    · simp [xθ]
    · simp [xθ, sI_apply, Pi.single_apply]
  rw [e1] at h1
  have hσ : Differentiable ℝ (fun u => P.eval u) := Polynomial.differentiable P
  have h2 : HasDerivAt (fun s : ℝ => G.pre (fun u => P.eval u) (θ + s • sI k) x o.1)
      (fderiv ℝ (fun θ' : G.Param => G.pre (fun u => P.eval u) θ' x o.1) θ (sI k)) 0 := by
    have hl : HasDerivAt (fun s : ℝ => θ + s • sI k) (sI k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (sI k)).const_add θ
    exact (differentiableAt_pre' hσ θ _ _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [h1.unique h2, field_apply_sI]

theorem xθ_smul (s : ℝ) (x : G.Input → ℝ) (θ : G.Param) :
    xθ (s • x, θ) = scalePt s (xθ (x, θ)) := by
  funext i; rcases i with i | i <;> simp [xθ, scalePt]

/-- **Linear forms of the parameter gradient keep the exponents along rays.** -/
theorem exists_res_field {n e : ℕ} (o : G.Output)
    (hres : ∀ (x : G.Input → ℝ) (θ : G.Param), ∃ q : Polynomial ℝ, ResZero n e q ∧
      ∀ s, G.pre (fun u => P.eval u) θ (s • x) o.1 = q.eval s)
    (lam : G.Param →L[ℝ] ℝ) (x : G.Input → ℝ) (θ : G.Param) :
    ∃ q : Polynomial ℝ, ResZero n e q ∧
      ∀ s, lam ((G.family (fun u => P.eval u) ∅).field θ (s • x) o) = q.eval s := by
  have hp : ∀ y, ∃ q : Polynomial ℝ, ResZero n e q ∧
      ∀ s, eval (scalePt s y) (Hp (G := G) P o.1) = q.eval s := by
    intro y
    obtain ⟨q, hq, hqs⟩ := hres (fun u => y (Sum.inl u)) (WithLp.toLp 2 fun k => y (Sum.inr k))
    refine ⟨q, hq, fun s => ?_⟩
    rw [← hqs, Hp_spec, xθ_smul]
    congr 2
  refine ⟨∑ k, lam (EuclideanSpace.single k 1) •
      (scaleS (pderiv (Sum.inr k) (Hp (G := G) P o.1))).map (eval (xθ (x, θ))),
    ResZero.sum _ fun k _ => (resZero_pderiv hp k _).smul _, fun s => ?_⟩
  rw [PolyRead.lin_eq_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_smul, eval_scaleS, field_eq_pderiv, xθ_smul, smul_eq_mul, mul_comm]
  congr 2
  congr 1
  exact Subsingleton.elim _ _

end

end Mix

end Heavy

end ConservationLaws
