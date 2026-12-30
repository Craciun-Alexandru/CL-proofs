/-
WP-B3 of the blueprint `polynomial-b2` (§2.4, Lemma LOC), "division by `h_t` is allowed for
almost all `t`": the chain polynomial `h_t = K(Σ_j a_j σ(t v_j))`, `a_j = j + 1`, is divisible by
an irreducible `π ∈ ℝ[v]` for only finitely many real `t`, provided `π` does not divide both
`f_r = Σ_j a_j v_j^r` and `f_s` (Lemma COP(b)).

Proof (blueprint): in the domain `ℝ[v]/(π)`, `ū(t) = Σ_k σ_k f̄_k t^k` has `t`-degree `≥ 1`
(its coefficient `σ_r f̄_r` or `σ_s f̄_s` is nonzero), so `K(ū(t))` is a nonzero polynomial in `t`
and has finitely many roots; `ℝ → ℝ[v]/(π)` is injective.
-/
import ConservationLaws.Poly.B2.LocMod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.MvPolynomial.Funext

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyB2

open MvPolynomial Finset

variable {n : ℕ}

/-- The chain weights `a_j = j + 1`. -/
def ast (j : Fin n) : ℝ := (j : ℝ) + 1

/-- `f_k = Σ_j a_j v_j^k`. -/
noncomputable def fpow (n k : ℕ) : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, C (ast j) * X j ^ k

/-- `u_t = Σ_j a_j σ(t v_j)`. -/
noncomputable def ut (n : ℕ) (P : Polynomial ℝ) (t : ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, C (ast j) * Polynomial.aeval (C t * X j) P

/-- `h_t = K(u_t)`. -/
noncomputable def ht (n : ℕ) (P K : Polynomial ℝ) (t : ℝ) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (ut n P t) K

theorem eval_polyAeval' {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℝ) (Q : Polynomial ℝ) :
    eval x (Polynomial.aeval p Q) = Q.eval (eval x p) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  have : (eval x).comp (algebraMap ℝ (MvPolynomial σ ℝ)) = RingHom.id ℝ := by ext; simp
  rw [this]; rfl

theorem ut_eq (P : Polynomial ℝ) (t : ℝ) :
    ut n P t = ∑ k ∈ range (P.natDegree + 1), C (P.coeff k * t ^ k) * fpow n k := by
  refine MvPolynomial.funext fun v => ?_
  simp only [ut, fpow, map_sum, map_mul, eval_C, eval_polyAeval', eval_X, map_pow,
    Polynomial.eval_eq_sum_range, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

theorem C_ne_zero_not_dvd {π : MvPolynomial (Fin n) ℝ} (hπ : Prime π) {c : ℝ} (hc : c ≠ 0)
    {f : MvPolynomial (Fin n) ℝ} (hf : ¬ π ∣ f) : ¬ π ∣ C c * f := by
  intro h
  rcases hπ.dvd_or_dvd h with h1 | h1
  · exact hπ.not_unit (isUnit_of_dvd_unit h1 ((isUnit_iff_ne_zero.mpr hc).map C))
  · exact hf h1

/-- **Division by `h_t` is allowed for almost all `t`** (blueprint §2.4). -/
theorem finite_bad (P K : Polynomial ℝ) (hK : K ≠ 0) {π : MvPolynomial (Fin n) ℝ}
    (hπ : Prime π) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hσ : P.coeff k₀ ≠ 0) (hf : ¬ π ∣ fpow n k₀) :
    {t : ℝ | π ∣ ht n P K t}.Finite := by
  classical
  set I : Ideal (MvPolynomial (Fin n) ℝ) := Ideal.span {π} with hI
  have hIp : I.IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  set mk := Ideal.Quotient.mkₐ ℝ I with hmk
  have hmk0 : ∀ x, mk x = 0 ↔ π ∣ x := fun x => by
    rw [hmk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hI,
      Ideal.mem_span_singleton]
  have hinj : Function.Injective (algebraMap ℝ (MvPolynomial (Fin n) ℝ ⧸ I)) :=
    (algebraMap ℝ _).injective
  set ub : Polynomial (MvPolynomial (Fin n) ℝ ⧸ I) := ∑ k ∈ range (P.natDegree + 1),
    Polynomial.C (mk (C (P.coeff k) * fpow n k)) * Polynomial.X ^ k with hub
  have hk₀deg : k₀ ∈ range (P.natDegree + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hσ))
  have hcoeff : ub.coeff k₀ = mk (C (P.coeff k₀) * fpow n k₀) := by
    rw [hub, Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro b _ hb; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h; exact absurd hk₀deg h
  have hub0 : ub.coeff k₀ ≠ 0 := by
    rw [hcoeff, Ne, hmk0]; exact C_ne_zero_not_dvd hπ hσ hf
  have hubdeg : 1 ≤ ub.natDegree := hk₀.trans (Polynomial.le_natDegree_of_ne_zero hub0)
  set Φ := (K.map (algebraMap ℝ (MvPolynomial (Fin n) ℝ ⧸ I))).comp ub with hΦ
  have hu : ∀ t : ℝ, ub.eval (algebraMap ℝ _ t) = mk (ut n P t) := by
    intro t
    rw [ut_eq, hub, Polynomial.eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← AlgHom.commutes mk t, MvPolynomial.algebraMap_eq, ← map_pow, ← map_mul]
    congr 1
    rw [C_mul, C_pow]
    ring
  have hΦev : ∀ t : ℝ, Φ.eval (algebraMap ℝ _ t) = mk (ht n P K t) := by
    intro t
    rw [hΦ, Polynomial.eval_comp, Polynomial.eval_map_algebraMap, hu, ht,
      Polynomial.aeval_algHom_apply]
  have hΦ0 : Φ ≠ 0 := by
    by_cases hKd : K.natDegree = 0
    · have hK' := Polynomial.eq_C_of_natDegree_eq_zero hKd
      rw [hΦ, hK', Polynomial.map_C, Polynomial.C_comp, Ne, Polynomial.C_eq_zero,
        map_eq_zero_iff _ hinj]
      intro h; apply hK; rw [hK', h, map_zero]
    · intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hΦ, Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective hinj,
        Polynomial.natDegree_zero] at this
      rcases mul_eq_zero.mp this with h | h
      · exact hKd h
      · omega
  refine ((Φ.roots.toFinset.finite_toSet).preimage hinj.injOn).subset fun t ht' => ?_
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots hΦ0, Polynomial.IsRoot, hΦev]
  exact (hmk0 _).mpr ht'

end PolyB2

end ConservationLaws
