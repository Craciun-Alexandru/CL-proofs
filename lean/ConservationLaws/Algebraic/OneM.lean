/-
Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"The case `a = 0`", without biases: the two one-neuron lemmas.

`R = -N/z^e` has the two exponents `1` and `k₀ = -m < 0`; `σ^{m+1} = A₀/B₀` and
`R σ^{k₀-1} = -M₀/z^{e+e₀}` is a Laurent polynomial with an exponent `j₁ = K - m ≥ 2`.

* A solution of (5) for the power `k₀` at infinitely many scales of the row `u` gives
  `u^{j₁} - β u^{k₀} ∈ V` (`Alg.noSol_of_not_powMem2`).
* The mixed equation `σ(u)^{j₁} - β σ(u)^{k₀} = c σ(u) + v σ'(u)` gives
  `R(u)(σ^{j₁-1}(u) - β σ^{k₀-1}(u) - c) = v`; if `R σ^{j₁-1}` is not a Laurent polynomial
  this has no solution at a generic scale (`Alg.noSolM_of_pole`): "poles of order `k² - 1`".
-/
import ConservationLaws.Algebraic.RowsM
import ConservationLaws.Algebraic.PoleU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp
  ConservationLaws.AnalyticStatement

/-- If `Nn/Dd` is not a Laurent polynomial, `Nn(s g) = Dd(s g) w` with `w` in a fixed
finite-dimensional space holds for finitely many scales `s` (up to a factor `Q(s g)`). -/
theorem bad_finite_core {Q Nn Dd : ℝ[X]} (hQ : Q ≠ 0) (hDd : Dd ≠ 0)
    (hnl : ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * Nn ≠ M * Dd) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] (hW : W ≤ An (Set.Icc (0 : ℝ) 1)) :
    {s : ℝ | s ≠ 0 ∧ ∃ w ∈ W, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Q.eval (s * g x) * (Nn.eval (s * g x) - Dd.eval (s * g x) * w x) = 0}.Finite := by
  obtain ⟨G, nn, dd, hG, hN, hD, hcop, hdd⟩ := lowest_terms Nn Dd hDd
  have hdnl : ∀ (κ : ℝ) (e' : ℕ), dd ≠ C κ * X ^ e' := by
    intro κ e' h
    have hκ : κ ≠ 0 := by
      rintro rfl
      exact hdd (by rw [h]; simp)
    have h1 : (C κ⁻¹ * C κ : ℝ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hκ, C_1]
    apply hnl e' (C κ⁻¹ * nn)
    rw [hN, hD, h]
    linear_combination (-(nn * G * X ^ e')) * h1
  refine (finite_bad_nonLaurent (V := W) (mem_An.mp hg).continuousOn hgc hcop hdd hdnl).subset
    ?_
  rintro s ⟨hs0, w, hw, hall⟩
  refine ⟨hs0, w, hw, ?_⟩
  have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) :=
    mem_An.mpr (analyticOnNhd_const.mul (mem_An.mp hg))
  have hf : (fun x => nn.eval (s * g x) - dd.eval (s * g x) * w x)
      ∈ An (Set.Icc (0 : ℝ) 1) :=
    mem_An.mpr ((mem_An.mp (eval_comp_mem_An nn hsg)).sub
      ((mem_An.mp (eval_comp_mem_An dd hsg)).mul (mem_An.mp (hW hw))))
  have hz := cancel_An hf (g := fun x => (Q * G).eval (s * g x))
    (mem_An.mp (eval_comp_mem_An (Q * G) hsg)).continuousOn
    (fun x hx => by
      have h1 := hall x hx
      rw [hN, hD] at h1
      simp only [eval_mul] at h1 ⊢
      linear_combination h1)
    (fun h0 => (mul_ne_zero hQ hG)
      (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _ h0))
  intro x hx
  linarith [hz x hx]

/-- **The mixed equation has no solution at a generic scale.** `q = 0`, `R = -N/z^e`,
`σ^{m+1} = A₀/B₀`, `σ^{K-m-1} = A₁/B₁`, `R σ^{-m-1}` a Laurent polynomial
(`X^{e₀} N B₀ = M₀ A₀`), and `R σ^{K-m-1}` not a Laurent polynomial. -/
theorem noSolM_of_pole {σ : ℝ → ℝ} {P1 P2 N A0 B0 A1 B1 M0 : ℝ[X]} {e e0 K m : ℕ}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) (hP1 : P1 ≠ 0)
    (hL : X ^ e * P2 = N * P1)
    (h0 : ∀ z, B0.eval z * σ z ^ (m + 1) = A0.eval z) (hA0 : A0 ≠ 0)
    (h1 : ∀ z, B1.eval z * σ z ^ (K - m - 1) = A1.eval z) (hB1 : B1 ≠ 0) (hKm : m + 1 ≤ K)
    (hM0 : X ^ e0 * (N * B0) = M0 * A0)
    (hnl : ∀ (e' : ℕ) (M : ℝ[X]), X ^ e' * (N * A1) ≠ M * B1) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) :
    NoSolM σ (K, m) g V := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = e0 + e + N.natDegree + M0.natDegree := ⟨_, rfl⟩
  have hfin := bad_finite_core (Q := P1 * A0) (Nn := X ^ e0 * (N * A1)) (Dd := B1)
    (mul_ne_zero hP1 hA0) hB1
    (fun e' M hM => hnl (e' + e0) M (by rw [← hM]; ring)) hg hgc
    (W := powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D)
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_notMem_of_finite hfin 1, hne0] with s hsB hs0 β c δ hδ hall
  apply hsB
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hdeg1 : (X ^ e0 * N : ℝ[X]).natDegree ≤ D := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    omega
  have hw : (fun x => (X ^ e0 * N : ℝ[X]).eval (s * g x) * (fun _ : ℝ => c) x
      - (X ^ (e0 + e) : ℝ[X]).eval (s * g x) * δ x
      + M0.eval (s * g x) * (fun _ : ℝ => β) x)
      ∈ powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D :=
    Submodule.add_mem _ (Submodule.sub_mem _
      (eval_scale_mem s _ hdeg1 (const_mem_withOne V c))
      (eval_scale_mem s (X ^ (e0 + e)) (by rw [natDegree_X_pow]; omega) hδW))
      (eval_scale_mem s M0 (by omega) (const_mem_withOne V β))
  refine ⟨hs0, _, hw, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = s * g x := ⟨_, rfl⟩
  have E1 := hall x hx
  have E2 := hrel (s * g x)
  have E3 := h0 (s * g x)
  have E4 := h1 (s * g x)
  have E5 : (s * g x) ^ e * P2.eval (s * g x) = N.eval (s * g x) * P1.eval (s * g x) := by
    have := congrArg (fun p : ℝ[X] => p.eval (s * g x)) hL
    simpa using this
  have E6 : (s * g x) ^ e0 * (N.eval (s * g x) * B0.eval (s * g x))
      = M0.eval (s * g x) * A0.eval (s * g x) := by
    have := congrArg (fun p : ℝ[X] => p.eval (s * g x)) hM0
    simpa using this
  have hK' : σ (s * g x) ^ K
      = σ (s * g x) ^ (K - m - 1) * (σ (s * g x) ^ m * σ (s * g x)) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  beta_reduce at E1
  rw [hK'] at E1
  rw [pow_succ] at E3
  simp only [eval_mul, eval_pow, eval_X]
  rw [← hy] at E1 E2 E3 E4 E5 E6 ⊢
  linear_combination
    (-(y ^ e0 * y ^ e)) * (B0.eval y * B1.eval y * P2.eval y * E1
      - B0.eval y * B1.eval y * σ y ^ m * δ x * E2
      - (B1.eval y * P2.eval y * c - B1.eval y * δ x * P1.eval y
          - B1.eval y * P2.eval y * σ y ^ (K - m - 1)) * E3
      + P2.eval y * A0.eval y * E4)
    + (A0.eval y * B1.eval y * c * y ^ e0 - A0.eval y * A1.eval y * y ^ e0
        + B0.eval y * B1.eval y * β * y ^ e0) * E5
    + B1.eval y * β * P1.eval y * E6

/-- **The power `k₀ = -m` of `R` in "The case `a = 0`".** If (5) for the power `-m` and the
one neuron `σ(s g)` has solutions in `V ∋ g` for infinitely many scales, then
`g^{K-m} - β g^{-m} ∈ V` for a scalar `β`, where `K - m` is an exponent of the Laurent
polynomial `R σ^{-m-1}`. -/
theorem noSol_of_not_powMem2 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P1 P2 N A0 B0 M0 : ℝ[X]} {e e0 j0 K m i1 : ℕ} {n1 n0 : ℝ}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z = 0) (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0)
    (hL : X ^ e * P2 = N * P1) (hN : N = C n1 * X ^ (e + 1) + C n0 * X ^ j0)
    (hj0 : j0 + m = e) (hm : 1 ≤ m)
    (h0 : ∀ z, B0.eval z * σ z ^ (m + 1) = A0.eval z) (hA0 : A0 ≠ 0) (hB0 : B0 ≠ 0)
    (hM0 : X ^ e0 * (N * B0) = M0 * A0) (hi1 : M0.coeff i1 ≠ 0) (hK : i1 = K + e0 + j0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1))
    (hgV : g ∈ V) (hnot : ¬ PowMem2 V g K m) : NoSol σ (-(m : ℤ)) g V := by
  have hrel' : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + (0 : ℝ[X]).eval z = 0 :=
    fun z => by
      rw [eval_zero, add_zero]
      exact hrel z
  have hk : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
  have htn : (-(-(m : ℤ))).toNat = m := by simp
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  by_cases hnrm : IsRat (fun z => σ z ^ (-(-(m : ℤ))).toNat)
  · filter_upwards [base_neg_rat (TN := 1) (TD := 0) hσ hnr hrel' rfl hP2 hk hnrm
      g hg hgc V hV] with s hs c δ hδ hall
    obtain ⟨v, -, hv⟩ := hs c δ hδ hall
    have := hv 0 ⟨le_rfl, zero_le_one⟩
    simp at this
  have hq : ∀ z, B0.eval z * σ z ^ ((-(-(m : ℤ))).toNat + 1)
      + (0 : ℝ[X]).eval z * σ z ^ (-(-(m : ℤ))).toNat + (-A0).eval z = 0 := fun z => by
    rw [htn, eval_neg, eval_zero]
    linear_combination h0 z
  have hcore := core_neg hσ hrel' hk hnrm hq hP2 hB0 g hg hgc V hV
  -- the bad scales
  have hbad : {s : ℝ | s ≠ 0 ∧ ∃ c : ℝ, ∃ δ ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((-A0) * P1).eval (s * g x) * δ x
        = (P2 * (B0 + C c * (-A0))).eval (s * g x)}.Finite := by
    by_contra hinf
    apply hnot
    -- the fixed space
    let W : Submodule ℝ (ℝ → ℝ) := V.map (LinearMap.mulLeft ℝ (g ^ (e0 + e)))
      ⊔ Submodule.span ℝ {g ^ (e0 + j0)}
    obtain ⟨S, hS, hcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (M0.natDegree + 1)
    have hmem : ∀ s ∈ S, MemI W
        (fun x => ∑ j ∈ range (M0.natDegree + 1), s ^ j * (M0.coeff j * g x ^ j)) := by
      intro s hs
      obtain ⟨hs0, c, δ, hδ, hall⟩ := hS (Finset.mem_coe.mpr hs)
      have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) :=
        mem_An.mpr (analyticOnNhd_const.mul (mem_An.mp hg))
      have hf : (fun x => M0.eval (s * g x) - ((s * g x) ^ e0 * (c * N.eval (s * g x))
          - (s * g x) ^ e0 * (s * g x) ^ e * δ x)) ∈ An (Set.Icc (0 : ℝ) 1) :=
        mem_An.mpr ((mem_An.mp (eval_comp_mem_An M0 hsg)).sub
          ((((mem_An.mp hsg).pow e0).mul (analyticOnNhd_const.mul
            (mem_An.mp (eval_comp_mem_An N hsg)))).sub
            ((((mem_An.mp hsg).pow e0).mul ((mem_An.mp hsg).pow e)).mul
              (mem_An.mp (hV hδ)))))
      have hz := cancel_An hf (g := fun x => (P1 * A0).eval (s * g x))
        (mem_An.mp (eval_comp_mem_An (P1 * A0) hsg)).continuousOn
        (fun x hx => by
          have Y1 := hall x hx
          have E5 : (s * g x) ^ e * P2.eval (s * g x)
              = N.eval (s * g x) * P1.eval (s * g x) := by
            have := congrArg (fun p : ℝ[X] => p.eval (s * g x)) hL
            simpa using this
          have E6 : (s * g x) ^ e0 * (N.eval (s * g x) * B0.eval (s * g x))
              = M0.eval (s * g x) * A0.eval (s * g x) := by
            have := congrArg (fun p : ℝ[X] => p.eval (s * g x)) hM0
            simpa using this
          simp only [eval_mul, eval_add, eval_neg, eval_C] at Y1 ⊢
          linear_combination (-P1.eval (s * g x)) * E6
            - (s * g x) ^ e0 * (s * g x) ^ e * Y1
            - (s * g x) ^ e0 * (B0.eval (s * g x) - c * A0.eval (s * g x)) * E5)
        (fun h0' => (mul_ne_zero hP1 hA0)
          (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _ h0'))
      refine ⟨(g ^ (e0 + e)) * ((c * n1 * s ^ (e0 + e + 1)) • g - s ^ (e0 + e) • δ)
          + (c * n0 * s ^ (e0 + j0)) • g ^ (e0 + j0), ?_, fun x hx => ?_⟩
      · exact Submodule.add_mem _
          (Submodule.mem_sup_left ⟨_, Submodule.sub_mem _ (V.smul_mem _ hgV)
            (V.smul_mem _ hδ), rfl⟩)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      · have h2 := hz x hx
        beta_reduce at h2
        have h3 : ∑ j ∈ range (M0.natDegree + 1), s ^ j * (M0.coeff j * g x ^ j)
            = M0.eval (s * g x) := by
          rw [eval_eq_sum_range]
          exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
        beta_reduce
        rw [h3]
        have h4 : N.eval (s * g x) = n1 * (s * g x) ^ (e + 1) + n0 * (s * g x) ^ j0 := by
          rw [hN]
          simp
        rw [h4] at h2
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        linear_combination h2
    have h5 := coeff_memI (V := W) (fun j x => M0.coeff j * g x ^ j) M0.natDegree
      (S := S) (by omega) hmem i1 (le_natDegree_of_ne_zero hi1)
    obtain ⟨w, hw, hweq⟩ := h5
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨v, hv, rfl⟩ := hw1
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw2
    refine ⟨b / M0.coeff i1, (M0.coeff i1)⁻¹ • v, V.smul_mem _ hv, ?_⟩
    have hgp : ∀ n : ℕ, (fun x => g x ^ n) ∈ An (Set.Icc (0 : ℝ) 1) := fun n =>
      mem_An.mpr ((mem_An.mp hg).pow n)
    have hf : (fun x => g x ^ K - b / M0.coeff i1 - g x ^ m * ((M0.coeff i1)⁻¹ • v) x)
        ∈ An (Set.Icc (0 : ℝ) 1) :=
      mem_An.mpr ((((mem_An.mp (hgp K)).sub analyticOnNhd_const).sub
        ((mem_An.mp (hgp m)).mul (mem_An.mp (hV (V.smul_mem _ hv))))))
    have hz := cancel_An hf (g := fun x => g x ^ (e0 + j0))
      (mem_An.mp (hgp (e0 + j0))).continuousOn
      (fun x hx => by
        have h6 := hweq x hx
        simp only [Pi.add_apply, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.pow_apply,
          Pi.smul_apply, smul_eq_mul] at h6 ⊢
        have e1 : g x ^ i1 = g x ^ (e0 + j0) * g x ^ K := by
          rw [← pow_add]
          congr 1
          omega
        have e2 : g x ^ (e0 + e) = g x ^ (e0 + j0) * g x ^ m := by
          rw [← pow_add]
          congr 1
          omega
        rw [e1, e2] at h6
        field_simp
        linear_combination h6)
      (fun h0' => hgc ⟨0, fun x hx => by
        by_contra hx0
        exact pow_ne_zero _ hx0 (h0' x hx)⟩)
    intro x hx
    linarith [hz x hx]
  filter_upwards [hcore, eventually_notMem_of_finite hbad 1, hne0] with s hs hsB hs0 c δ hδ hall
  exact hsB ⟨hs0, c, δ, hδ, (hs c δ hδ hall).1⟩

end Alg

end ConservationLaws
