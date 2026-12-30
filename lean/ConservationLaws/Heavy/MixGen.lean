/-
**Genericity and MIX(k; 1, d²)** (blueprint `polynomial-heavy` §4.4, "This fails at generic
parameters", and §4.3).

For `l ≠ 0` with coefficients `L_i = l(e_i)`, the function `ϑ ↦ l(H_·(A; ϑ))` is a polynomial
in `ϑ` (`analyticOnNhd_GiT`). At the chain tail with first row `L` (`ϑW`) it equals
`(∑ L_i²) K(∑ L_j A_j)` with `K ≠ 0` (`Gi_chainW`, `PolyChain.Kc_ne_zero`), which is nonzero for a
suitable `A`. So it is nonzero on a dense set of `ϑ`, in particular somewhere in every nonempty
open set (`genMix`).

With the exponent comparison (`expMix`) this proves `NoPrimMix` with `κ = −c`
(`noPrimMixStmt`), hence `MIX(k; 1, d²)` (`mixStmt`).
-/
import ConservationLaws.Heavy.MixExp
import ConservationLaws.Heavy.MixChain
import ConservationLaws.Heavy.MixMain

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Heavy

namespace Mix

open PolySplit PolyRead PolyBiasedNet HeavyA2 PolyChain Graph Module Set PolyB2
open scoped Classical Topology ContDiff

noncomputable section

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ) (P : Polynomial ℝ)

/-- `ϑ ↦ H_i(A; ϑ)` is a polynomial, hence analytic. -/
theorem analyticOnNhd_GiT (A : Fin (dt d 0) → ℝ) (i : Fin (dt d 0)) :
    AnalyticOnNhd ℝ (fun ϑ : Th d False => GiT (wb := False) hd P i A ϑ) univ := by
  intro ϑ0 _
  show AnalyticAt ℝ (fun ϑ : Th d False => ∑ t, weight ϑ ⟨0, i⟩ t *
    (layered (dt d) False).back (σP P) ϑ (tin A) (oT hd) t) ϑ0
  have hb : ∀ t, AnalyticAt ℝ (fun ϑ : Th d False =>
      (layered (dt d) False).back (σP P) ϑ (tin A) (oT hd) t) ϑ0 := by
    intro t
    obtain ⟨p, hp⟩ := isPolyFn_back (G := layered (dt d) False) P (oT hd) t
    have e : (fun ϑ : Th d False =>
        (layered (dt d) False).back (σP P) ϑ (tin A) (oT hd) t) =
        fun ϑ => MvPolynomial.aeval (xθ (G := layered (dt d) False) (tin A, ϑ)) p :=
      funext fun ϑ => (hp (tin A, ϑ)).trans rfl
    rw [e]
    refine AnalyticAt.aeval_mvPolynomial (fun k => ?_) p
    rcases k with u | k
    · simp only [xθ, Sum.elim_inl]; exact analyticAt_const
    · simp only [xθ, Sum.elim_inr]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt ϑ0
  have hw : ∀ t, AnalyticAt ℝ (fun ϑ : Th d False => weight ϑ ⟨0, i⟩ t) ϑ0 := by
    intro t
    rw [weight_eq_weightL]
    exact (weightL _ _).analyticAt ϑ0
  convert Finset.analyticAt_sum Finset.univ fun t _ => (hw t).mul (hb t) using 1
  funext ϑ
  simp [Finset.sum_apply]

/-- **Genericity** (blueprint `polynomial-heavy` §4.4): `GenMix` for `σ = a z^n + c`, `n ≥ 2`. -/
theorem genMix (hh : 0 < h) {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hn2 : 2 ≤ n)
    (hP : P = Polynomial.C a * Polynomial.X ^ n + Polynomial.C c) : GenMix (d := d) hd P := by
  intro O hO hOne l hl hzero
  set L : Fin (dt d 0) → ℝ := fun i => l (Pi.single i 1) with hLdef
  have hL : L ≠ 0 := by
    intro hL0
    apply hl
    ext v
    have h0 : ∀ i, l (Pi.single i 1) = 0 := fun i => congrFun hL0 i
    rw [lin_pi]
    simp [h0]
  have hdeg : 2 ≤ P.natDegree := by
    rw [hP, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X_pow _ _ ha]; exact hn2
  obtain ⟨t, ht⟩ : ∃ t, (Kc P h 0).eval t ≠ 0 := by
    by_contra hcon
    exact Kc_ne_zero P hdeg h 0 (Polynomial.funext fun t => by
      by_contra h'
      exact hcon ⟨t, by simpa using h'⟩)
  set N : ℝ := ∑ i, L i ^ 2 with hN
  have hNpos : N ≠ 0 := by
    intro h0
    apply hL
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (L j)).1 h0 i
      (Finset.mem_univ _)
    simpa using this
  set w : ℕ → ℝ := fun j => if hj : j < dt d 0 then L ⟨j, hj⟩ else 0 with hwdef
  have hw : ∀ i : Fin (dt d 0), w i = L i := fun i => by simp [hwdef, i.isLt]
  set A : Fin (dt d 0) → ℝ := fun j => t / N * L j with hA
  have hS : SW w A = t := by
    simp only [SW, hw, hA]
    rw [show (∑ j, L j * (t / N * L j)) = t / N * N by
      rw [hN, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    field_simp
  have hval : l (fun i => GiT (wb := False) hd P i A (ϑW w)) = N * (Kc P h 0).eval t := by
    rw [lin_pi, hN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Gi hd (fun z => P.eval z) (ϑW (wb := False) w) (tin A) i * L i = _
    rw [Gi_chainW hd w P A hh i, hS, hw]
    ring
  have hdense := dense_setOf_ne_zero_of_analytic
    (g := fun ϑ : Th d False => l (fun i => GiT (wb := False) hd P i A ϑ))
    (fun ϑ0 _ => l.analyticAt _ |>.comp (AnalyticAt.pi fun i =>
      analyticOnNhd_GiT hd P A i ϑ0 (mem_univ _)))
    (θ₀ := ϑW w) (by rw [hval]; exact mul_ne_zero hNpos ht)
  obtain ⟨ϑ, hϑ, hϑO⟩ := hdense.exists_mem_open hO hOne
  exact hϑ (hzero A ϑ hϑO)

/-- **The no-primitive statement** (blueprint `polynomial-heavy` §4.4, after TL), proved. -/
theorem noPrimMixStmt {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n) :
    NoPrimMixStmt a c n := by
  intro h d hd hh hdl hT
  exact noPrim_of_exp_gen hd hh _ (-c)
    (expMix hd hh _ hn2 rfl (-c) (neg_ne_zero.mpr hc)) (genMix hd _ hh ha hn2 rfl)

/-- **MIX(k; 1, d²)** (blueprint `polynomial-heavy` §4.3, §4.4) for `σ = a z^n + c` (`a c ≠ 0`,
`n ≥ 2`), the bias-free tail `tailPoly` of every depth `≥ 1` with `C^vec` (`TailFullNB`), and
every `δ ≠ 0`: the AN-fields of the tail polynomial have full rank at some point. -/
theorem mixStmt {a c : ℝ} {n : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hn2 : 2 ≤ n) : MixStmt a c n :=
  mixStmt_of_noPrim ha hc hn2 (noPrimMixStmt ha hc hn2)

end

end Mix

end Heavy

end ConservationLaws
