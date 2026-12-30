/-
Section `an-minimal` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
with biases: the data `Alg.NetData` for a real-analytic `σ` which is not rational, with
`P₂ σ' + P₁ σ + P₀ = 0` and `R = -P₂/P₁` not affine.

"If `1, σ, σ^k` are independent over `ℂ(z)` this contradicts Lemma `an-dil` after using (2).
Otherwise `σ^k = Aσ + B` with fixed rational `A, B`, and separation gives
`v = R(u)(A(u) - a)`, `B(u) = b - (A(u) - a) q(u)`. With biases and constant `q` ... With
biases and nonconstant `q` ... the identity for `B` fixes `a, b`. Hence (4) applies to
`R(A - a)`. With biases this gives `(cz + d) σ' = σ² - aσ - b`."
-/
import ConservationLaws.Algebraic.Net
import ConservationLaws.Algebraic.Tools

namespace ConservationLaws

namespace Alg

open scoped Topology
open Finset Polynomial Filter Module ConservationLaws.Dilation
  ConservationLaws.AnalyticStatement

/-- **Lemma `an-dil` for generic scales**, for finitely many real-analytic functions which are
independent over the polynomials. -/
theorem sep_dense_gen {q : ℕ} {f : Fin q → ℝ → ℝ} (hf : ∀ i, AnalyticOnNhd ℝ (f i) Set.univ)
    (hfi : ∀ P : Fin q → ℝ[X], (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (P i).eval z * f i z = 0) → P = 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) (s1 : ℝ) :
    ∀ᶠ s in 𝓝[≠] s1, ∀ v : Fin q → ℝ → ℝ, (∀ i, v i ∈ E) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i, v i x * f i (s * g x) = 0) →
      ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) 1, v i x = 0 := by
  classical
  obtain ⟨s0, hs0⟩ := (dilation_sub zero_lt_one (fun i => hf i 0 (Set.mem_univ _)) hfi hg hgc
    E hE).exists
  let ρ : E →ₗ[ℝ] (Set.Icc (0 : ℝ) 1 → ℝ) :=
    { toFun := fun v x => (v : ℝ → ℝ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := Module.finBasis ℝ (LinearMap.range ρ)
  have hb : ∀ k, ∃ e : E, ρ e = b k := fun k => (b k).2
  choose e he using hb
  have hex : ∀ v ∈ E, ∃ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = ∑ k, c k * (e k : ℝ → ℝ) x := by
    intro v hv
    refine ⟨fun k => b.repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩ k, fun x hx => ?_⟩
    have h1 := b.sum_repr ⟨ρ ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩
    have h2 := congrArg (fun u : LinearMap.range ρ => (u : Set.Icc (0 : ℝ) 1 → ℝ) ⟨x, hx⟩) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ← he] at h2
    exact h2.symm
  have hli : ∀ c : Fin (finrank ℝ (LinearMap.range ρ)) → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ k, c k * (e k : ℝ → ℝ) x = 0) → c = 0 := by
    intro c hc
    have h1 : ∑ k, c k • b k = 0 := by
      apply Subtype.ext
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← he, Submodule.coe_zero, Pi.zero_apply]
      exact hc x.1 x.2
    funext k
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h1 k
  have hmain := eventually_indep_of_one (Set.Icc (0 : ℝ) 1)
    (fun (β : Fin q × Fin (finrank ℝ (LinearMap.range ρ))) s x =>
      (e β.2 : ℝ → ℝ) x * f β.1 (s * g x))
    (fun β x => by
      obtain ⟨i, k⟩ := β
      refine analyticOnNhd_const.mul ?_
      intro s _
      exact AnalyticAt.comp (g := f i) (f := fun s => s * g x) (hf i _ (Set.mem_univ _))
        (analyticAt_id.mul analyticAt_const)) s0
    (fun c hc => by
      have h1 := hs0 (fun i => ∑ k, c (i, k) • (e k : ℝ → ℝ))
        (fun i => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (e k).2)
        (fun x hx => by
          have h2 := hc x hx
          rw [Fintype.sum_prod_type] at h2
          refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring)
      funext β
      obtain ⟨i, k⟩ := β
      have h3 := hli (fun k => c (i, k)) (fun x hx => by
        have h4 := h1 i x hx
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h4)
      exact congrFun h3 k) s1
  filter_upwards [hmain] with s hs v hv hrel
  choose c hc using fun i => hex (v i) (hv i)
  have h5 := hs (fun β => c β.1 β.2) (fun x hx => by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (hrel x hx)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc i x hx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring)
  intro i x hx
  rw [hc i x hx]
  exact Finset.sum_eq_zero fun k _ => by
    rw [show c i k = 0 from congrFun h5 (i, k), zero_mul]

/-- `1, σ` are independent over the polynomials when `σ` is not rational. -/
theorem lin_zero {σ : ℝ → ℝ} (hσc : Continuous σ) (hnr : ¬ IsRat σ) {U W : ℝ[X]}
    (h : ∀ z, W.eval z + U.eval z * σ z = 0) : U = 0 ∧ W = 0 := by
  have hU : U = 0 := by
    by_contra hU
    exact hnr (isRat_of_mul_eq hσc (A := U) (B := -W) hU fun z => by
      rw [eval_neg]
      linarith [h z])
  refine ⟨hU, Polynomial.funext fun z => ?_⟩
  have := h z
  rw [hU, eval_zero, zero_mul, add_zero] at this
  rw [this, eval_zero]

theorem indep2_of_not_isRat {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ) :
    Indep2 σ := by
  intro P hP
  have e := fun i => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P i)
  have hF : AnalyticOnNhd ℝ (fun z => (P 0).eval z + (P 1).eval z * σ z) Set.univ :=
    (e 0).add ((e 1).mul hσ)
  have h0 : (fun z => (P 0).eval z + (P 1).eval z * σ z) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hP] with z hz
    simpa [Fin.sum_univ_two, f2] using hz
  have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h0
  obtain ⟨h1, h2⟩ := lin_zero (continuous_of_analytic hσ) hnr (U := P 1) (W := P 0)
    (fun z => hall (Set.mem_univ z))
  funext i
  fin_cases i
  · exact h2
  · exact h1

/-- A fraction in lowest terms. -/
theorem lowest_terms (N D : ℝ[X]) (hD : D ≠ 0) :
    ∃ G n d : ℝ[X], G ≠ 0 ∧ N = G * n ∧ D = G * d ∧ IsCoprime n d ∧ d ≠ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ[X], g = EuclideanDomain.gcd N D := ⟨_, rfl⟩
  have hg0 : g ≠ 0 := fun h0 => hD (EuclideanDomain.gcd_eq_zero_iff.mp (hg ▸ h0)).2
  have hN : g * (N / g) = N :=
    EuclideanDomain.mul_div_cancel' hg0 (hg ▸ EuclideanDomain.gcd_dvd_left N D)
  have hD' : g * (D / g) = D :=
    EuclideanDomain.mul_div_cancel' hg0 (hg ▸ EuclideanDomain.gcd_dvd_right N D)
  have hbez : EuclideanDomain.gcdA N D * (N / g) + EuclideanDomain.gcdB N D * (D / g) = 1 := by
    have h1 : g = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D :=
      hg ▸ EuclideanDomain.gcd_eq_gcd_ab N D
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA N D * (N / g) + EuclideanDomain.gcdB N D * (D / g))
        = (g * (N / g)) * EuclideanDomain.gcdA N D + (g * (D / g)) * EuclideanDomain.gcdB N D := by
          ring
      _ = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D := by rw [hN, hD']
      _ = g * 1 := by rw [mul_one]; exact h1.symm
  exact ⟨g, N / g, D / g, hg0, hN.symm, hD'.symm, ⟨_, _, hbez⟩, fun h0 => hD (by
    rw [← hD', h0, mul_zero])⟩

/-- Three functions `1, σ, σ²`. -/
theorem sep3 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    (h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) → p2 = 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) (s1 : ℝ) :
    ∀ᶠ s in 𝓝[≠] s1, ∀ w0 ∈ E, ∀ w1 ∈ E, ∀ w2 ∈ E,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        w0 x + w1 x * σ (s * g x) + w2 x * σ (s * g x) ^ 2 = 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, w2 x = 0 := by
  have e3 : ∀ (a : Fin 3 → ℝ) (y : ℝ),
      ∑ i : Fin 3, a i * y ^ (i : ℕ) = a 0 + a 1 * y + a 2 * y ^ 2 := fun a y => by
    rw [Fin.sum_univ_three]
    simp
  have hsep := sep_dense_gen (q := 3) (f := fun i z => σ z ^ (i : ℕ))
    (fun i => hσ.pow (i : ℕ))
    (fun P hP => by
      have e := fun i => AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) (P i)
      have hF : AnalyticOnNhd ℝ
          (fun z => (P 0).eval z + (P 1).eval z * σ z + (P 2).eval z * σ z ^ 2) Set.univ :=
        ((e 0).add ((e 1).mul hσ)).add ((e 2).mul (hσ.pow 2))
      have h0 : (fun z => (P 0).eval z + (P 1).eval z * σ z + (P 2).eval z * σ z ^ 2)
          =ᶠ[𝓝 0] 0 := by
        filter_upwards [hP] with z hz
        rw [e3 (fun i => (P i).eval z) (σ z)] at hz
        exact hz
      have hall := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) h0
      have hP2 : P 2 = 0 := h3 (P 0) (P 1) (P 2) fun z => by
        have := hall (Set.mem_univ z)
        simp only [Pi.zero_apply] at this
        linarith
      obtain ⟨h1, h2⟩ := lin_zero (continuous_of_analytic hσ) hnr (U := P 1) (W := P 0)
        (fun z => by
          have := hall (Set.mem_univ z)
          simp only [Pi.zero_apply, hP2, eval_zero, zero_mul, add_zero] at this
          exact this)
      funext i
      fin_cases i
      · exact h2
      · exact h1
      · exact hP2) hg hgc E hE s1
  filter_upwards [hsep] with s hs w0 hw0 w1 hw1 w2 hw2 hrel
  exact hs ![w0, w1, w2]
    (fun i => by
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2)
    (fun x hx => by
      rw [e3 (fun i => ![w0, w1, w2] i x) (σ (s * g x))]
      exact hrel x hx) 2

/-- Differentiating a quadratic equation of `σ` and eliminating `σ'`, `σ²`. -/
theorem quad_identities {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hq : ∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) :
    P2 * (p2 * derivative p1 - derivative p2 * p1) + P1 * p1 * p2 - 2 * P0 * p2 ^ 2 = 0 ∧
    P2 * (p2 * derivative p0 - derivative p2 * p0) - p1 * p2 * P0 + 2 * P1 * p2 * p0 = 0 := by
  have hσd := fun z => (hσ z trivial).differentiableAt.hasDerivAt
  have hE1 : ∀ z, (derivative p2).eval z * σ z ^ 2 + p2.eval z * (2 * σ z * deriv σ z)
      + ((derivative p1).eval z * σ z + p1.eval z * deriv σ z) + (derivative p0).eval z = 0 := by
    intro z
    have hd : HasDerivAt (fun z => p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z)
        ((derivative p2).eval z * σ z ^ 2 + p2.eval z * (((2 : ℕ) : ℝ) * σ z ^ (2 - 1) * deriv σ z)
          + ((derivative p1).eval z * σ z + p1.eval z * deriv σ z) + (derivative p0).eval z) z :=
      (((p2.hasDerivAt z).mul ((hσd z).pow 2)).add ((p1.hasDerivAt z).mul (hσd z))).add
        (p0.hasDerivAt z)
    have h0 : HasDerivAt (fun z => p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z) 0 z := by
      rw [show (fun z => p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z)
        = fun _ => (0 : ℝ) from funext hq]
      exact hasDerivAt_const z 0
    have h3 := hd.unique h0
    norm_num at h3
    linear_combination h3
  obtain ⟨hU, hW⟩ := lin_zero (continuous_of_analytic hσ) hnr
    (U := p2 * (P2 * derivative p1 - 2 * p2 * P0 - p1 * P1)
      - (P2 * derivative p2 - 2 * P1 * p2) * p1)
    (W := p2 * (P2 * derivative p0 - p1 * P0) - (P2 * derivative p2 - 2 * P1 * p2) * p0)
    (fun z => by
      have e1 := hE1 z
      have r := hrel z
      have q := hq z
      simp only [eval_sub, eval_mul, eval_ofNat]
      linear_combination p2.eval z * (P2.eval z * e1 - (2 * p2.eval z * σ z + p1.eval z) * r)
        - (P2.eval z * (derivative p2).eval z - 2 * P1.eval z * p2.eval z) * q)
  exact ⟨by linear_combination hU, by linear_combination hW⟩

/-- "The identity for `B` fixes `a, b`" and "With biases and constant `q` ... impossible": the
coefficient `c` of a solution of the two polynomial identities is unique. -/
theorem sol_unique {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hq : ∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0)
    (hP1 : P1 ≠ 0) (hp2 : p2 ≠ 0) {β c β' c' : ℝ}
    (h1 : P0 * (p1 + C c * p2) = P1 * (p0 + C β * p2))
    (h2 : P0 * (p1 + C c' * p2) = P1 * (p0 + C β' * p2)) : c = c' := by
  by_contra hne
  have hσc := continuous_of_analytic hσ
  have hcc : c - c' ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (c - c')⁻¹ * (β - β') := ⟨_, rfl⟩
  have hP0 : P0 = C κ * P1 := by
    have h3 : p2 * (C (c - c') * P0 - C (β - β') * P1) = 0 := by
      rw [C_sub, C_sub]
      linear_combination h1 - h2
    have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hp2)
    have h5 : C (c - c')⁻¹ * (C (c - c') * P0) = P0 := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcc, C_1, one_mul]
    rw [← h5, h4, ← mul_assoc, ← C_mul, hκ]
  subst hP0
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = β - κ * c := ⟨_, rfl⟩
  have hp0 : p0 = C κ * p1 - C γ * p2 := by
    have h3 : P1 * (p0 - (C κ * p1 - C γ * p2)) = 0 := by
      rw [hγ, C_sub, C_mul]
      linear_combination (-1 : ℝ[X]) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hP1)
  subst hp0
  obtain ⟨hU, hW⟩ := quad_identities hσ hnr hrel hq
  simp only [derivative_sub, derivative_C_mul] at hW
  have h5 : (C (κ ^ 2) - C γ) * (2 * P1 * p2 ^ 2) = 0 := by
    rw [C_pow]
    linear_combination hW - C κ * hU
  have hγ2 : γ = κ ^ 2 := by
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact (C_injective (sub_eq_zero.mp h6)).symm
    · exact absurd h6 (mul_ne_zero (mul_ne_zero two_ne_zero hP1) (pow_ne_zero 2 hp2))
  have hfac : ∀ z, (σ z + κ) * (p2.eval z * (σ z - κ) + p1.eval z) = 0 := fun z => by
    have := hq z
    simp only [eval_sub, eval_mul, eval_C] at this
    linear_combination this + p2.eval z * hγ2
  by_cases hy : ∃ z₁, σ z₁ + κ ≠ 0
  · obtain ⟨z₁, hz₁⟩ := hy
    obtain ⟨a, b, hab, hJ⟩ := exists_Ioo_ne (f := fun z => σ z + κ)
      (hσc.add continuous_const) hz₁
    have hz := eq_zero_of_Ioo (f := fun z => p2.eval z * (σ z - κ) + p1.eval z)
      (((AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p2).mul (hσ.sub analyticOnNhd_const)).add
        (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p1)) hab
      (fun z hz => (mul_eq_zero.mp (hfac z)).resolve_left (hJ z hz))
    exact hp2 (lin_zero hσc hnr (U := p2) (W := p1 - C κ * p2) (fun z => by
      simp only [eval_sub, eval_mul, eval_C]
      linear_combination hz z)).1
  · push Not at hy
    exact hnr (isRat_of_const (r := -κ) fun z => by linarith [hy z])

/-- "Hence (4) applies to `R(A - a)`. With biases this gives `(cz+d)σ' = σ² - aσ - b`":
the second rational function is not affine. -/
theorem not_affine_T {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hq : ∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0)
    (hP1 : P1 ≠ 0) (hP2 : P2 ≠ 0) (hp2 : p2 ≠ 0) {β c a b : ℝ}
    (hS : P0 * (p1 + C c * p2) = P1 * (p0 + C β * p2))
    (hT : P2 * (p1 + C c * p2) = (C a * X + C b) * (p2 * P1)) : False := by
  have hii : (C a * X + C b) * p2 * P0 = P2 * (p0 + C β * p2) := by
    have h3 : P1 * ((C a * X + C b) * p2 * P0 - P2 * (p0 + C β * p2)) = 0 := by
      linear_combination (-P0) * hT + P2 * hS
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hP1)
  have hpt : ∀ z, (P2 * p2).eval z
      * ((a * z + b) * deriv σ z - σ z ^ 2 + c * σ z + β) = 0 := by
    intro z
    have r := hrel z
    have q := hq z
    have hTz := congrArg (eval z) hT
    have hiiz := congrArg (eval z) hii
    simp only [eval_mul, eval_add, eval_C, eval_X] at hTz hiiz ⊢
    linear_combination (p2.eval z * (a * z + b)) * r - P2.eval z * q + σ z * hTz - hiiz
  obtain ⟨z₁, hz₁⟩ := exists_eval_ne (mul_ne_zero hP2 hp2)
  obtain ⟨α, γ, hαγ, hJ⟩ := exists_Ioo_ne (f := fun z => (P2 * p2).eval z)
    (Polynomial.continuous _) hz₁
  have hric := eq_zero_of_Ioo
    (f := fun z => (a * z + b) * deriv σ z - σ z ^ 2 + c * σ z + β)
    (((((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const).mul hσ.deriv).sub
      (hσ.pow 2)).add (analyticOnNhd_const.mul hσ) |>.add analyticOnNhd_const) hαγ
    (fun z hz => (mul_eq_zero.mp (hpt z)).resolve_left (hJ z hz))
  exact hnr (riccati_isRat hσ (a := a) (b := b) (c := c) (β := β)
    (fun z => by linarith [hric z]) hp2 hq)

/-- Constants are added to the coefficient space. -/
theorem withOne_le {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) :
    V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ≤ An (Set.Icc (0 : ℝ) 1) :=
  sup_le hV (Submodule.span_le.mpr fun f hf => by
    rw [Set.mem_singleton_iff.mp hf]
    exact fun _ _ => analyticAt_const)

theorem const_mem_withOne (V : Submodule ℝ (ℝ → ℝ)) (c : ℝ) :
    (fun _ : ℝ => c) ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := by
  have h1 : (fun _ : ℝ => c) = c • (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    simp
  rw [h1]
  exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

theorem eval_scale_mem {g : ℝ → ℝ} {W : Submodule ℝ (ℝ → ℝ)} {D : ℕ} (s : ℝ) (p : ℝ[X])
    (hp : p.natDegree ≤ D) {w : ℝ → ℝ} (hw : w ∈ W) :
    (fun x => p.eval (s * g x) * w x) ∈ powSpace g W D := by
  have := eval_mul_mem_powSpace (g := g) (scl p s) ((natDegree_scl_le _ _).trans hp) hw
  simpa only [eval_scl] using this

/-- "If `1, σ, σ^k` are independent over `ℂ(z)` this contradicts Lemma `an-dil` after using
(2)." -/
theorem base_indep {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP2 : P2 ≠ 0)
    (h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) → p2 = 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) :
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ β c : ℝ, ∀ δ ∈ V,
      ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
        σ (s * g x) ^ 2 = β + c * σ (s * g x) + deriv σ (s * g x) * δ x := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = P0.natDegree + P1.natDegree + P2.natDegree := ⟨_, rfl⟩
  have hsep := sep3 hσ hnr h3 hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 β c δ hδ hprem
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have key := hs
    (fun x => -(P2.eval (s * g x) * (fun _ : ℝ => β) x) + P0.eval (s * g x) * δ x)
    (Submodule.add_mem _ (Submodule.neg_mem _
      (eval_scale_mem s P2 (by omega) (const_mem_withOne V β)))
      (eval_scale_mem s P0 (by omega) hδW))
    (fun x => -(P2.eval (s * g x) * (fun _ : ℝ => c) x) + P1.eval (s * g x) * δ x)
    (Submodule.add_mem _ (Submodule.neg_mem _
      (eval_scale_mem s P2 (by omega) (const_mem_withOne V c)))
      (eval_scale_mem s P1 (by omega) hδW))
    (fun x => P2.eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x)
    (eval_scale_mem s P2 (by omega) (const_mem_withOne V 1))
    (fun x hx => by
      have e1 := hprem x hx
      have e2 := hrel (s * g x)
      linear_combination P2.eval (s * g x) * e1 + δ x * e2)
  exact hP2 (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 P2 fun x hx => by
    have := key x hx
    simpa using this)

/-- "Otherwise `σ^k = Aσ + B` with fixed rational `A, B`, and separation gives
`v = R(u)(A(u) - a)`, `B(u) = b - (A(u) - a) q(u)`." -/
theorem base_quad {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 p0 p1 p2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0)
    (hq : ∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) (hP2 : P2 ≠ 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) :
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ β c : ℝ, ∀ δ ∈ V,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        σ (s * g x) ^ 2 = β + c * σ (s * g x) + deriv σ (s * g x) * δ x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        (p2 * P1).eval (s * g x) * δ x = (P2 * (p1 + C c * p2)).eval (s * g x)) ∧
      P0 * (p1 + C c * p2) = P1 * (p0 + C β * p2) := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (P2 * p0).natDegree + (P2 * p1).natDegree
    + (P2 * p2).natDegree + (p2 * P0).natDegree + (p2 * P1).natDegree := ⟨_, rfl⟩
  have hsep := sep_dense hσ (indep2_of_not_isRat hσ hnr) hg hgc
    (powSpace g (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}) D)
    (powSpace_le_An hg (withOne_le hV) D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0 β c δ hδ hprem
  have hδW : δ ∈ V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} := Submodule.mem_sup_left hδ
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ((P2 * p0).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        + (P2 * p2).eval (s * g x) * (fun _ : ℝ => β) x - (p2 * P0).eval (s * g x) * δ x)
      + ((P2 * p1).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        + (P2 * p2).eval (s * g x) * (fun _ : ℝ => c) x - (p2 * P1).eval (s * g x) * δ x)
        * σ (s * g x) = 0 := by
    intro x hx
    have e1 := hprem x hx
    have e2 := hrel (s * g x)
    have e3 := hq (s * g x)
    simp only [eval_mul]
    linear_combination P2.eval (s * g x) * e3
      - P2.eval (s * g x) * p2.eval (s * g x) * e1 - p2.eval (s * g x) * δ x * e2
  have hv := hs
    (fun x => (P2 * p0).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        + (P2 * p2).eval (s * g x) * (fun _ : ℝ => β) x - (p2 * P0).eval (s * g x) * δ x)
    (Submodule.sub_mem _ (Submodule.add_mem _
      (eval_scale_mem s _ (by omega) (const_mem_withOne V 1))
      (eval_scale_mem s _ (by omega) (const_mem_withOne V β)))
      (eval_scale_mem s _ (by omega) hδW))
    (fun x => (P2 * p1).eval (s * g x) * (fun _ : ℝ => (1 : ℝ)) x
        + (P2 * p2).eval (s * g x) * (fun _ : ℝ => c) x - (p2 * P1).eval (s * g x) * δ x)
    (Submodule.sub_mem _ (Submodule.add_mem _
      (eval_scale_mem s _ (by omega) (const_mem_withOne V 1))
      (eval_scale_mem s _ (by omega) (const_mem_withOne V c)))
      (eval_scale_mem s _ (by omega) hδW))
    hrel'
  have hw : ∀ x ∈ Set.Icc (0 : ℝ) 1, (P2 * p0).eval (s * g x)
      + (P2 * p2).eval (s * g x) * β - (p2 * P0).eval (s * g x) * δ x = 0 := fun x hx => by
    have h1 := hrel' x hx
    have h2 := hv x hx
    beta_reduce at h1 h2
    rw [h2, zero_mul, add_zero] at h1
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · have h2 := hv x hx
    simp only [eval_mul, eval_add, eval_C] at h2 ⊢
    linarith
  · have hPi : P2 * (P0 * (p1 + C c * p2) - P1 * (p0 + C β * p2)) = 0 :=
      poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 _ fun x hx => by
        have h1 := hw x hx
        have h2 := hv x hx
        simp only [eval_mul, eval_add, eval_sub, eval_C] at h1 h2 ⊢
        linear_combination P0.eval (s * g x) * h2 - P1.eval (s * g x) * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hPi).resolve_left hP2)

/-- **The data of `an-minimal` with biases**, for a real-analytic `σ` which is not rational, with
`P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, and `R = -P₂/P₁` not affine. -/
theorem exists_netData {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hnr : ¬ IsRat σ)
    {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hna : ∀ a b : ℝ, P2 ≠ (C a * X + C b) * P1) : Nonempty (NetData σ) := by
  have hP2 : P2 ≠ 0 := fun h => hna 0 0 (by rw [h]; simp)
  obtain ⟨G, RN, RD, hG, hN, hD, hcop, hRD⟩ := lowest_terms (-P2) P1 hP1
  have hR : P1 * RN = -(P2 * RD) := by
    rw [hD]
    linear_combination (-RD) * hN
  have hRna : ∀ a b : ℝ, RN ≠ (C a * X + C b) * RD := by
    intro a b h
    apply hna (-a) (-b)
    rw [C_neg, C_neg]
    linear_combination (-1 : ℝ[X]) * hN - G * h + (C a * X + C b) * hD
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  by_cases h3 : ∀ p0 p1 p2 : ℝ[X],
      (∀ z, p2.eval z * σ z ^ 2 + p1.eval z * σ z + p0.eval z = 0) → p2 = 0
  · exact ⟨{ P0 := P0, P1 := P1, P2 := P2, RN := RN, RD := RD, TN := RN, TD := RD
             hrel := hrel, hP1 := hP1, hR := hR, hRcop := hcop, hRD := hRD, hRna := hRna
             hTcop := hcop, hTD := hRD, hTna := hRna
             hbase := fun g hg hgc V _ hV => by
               filter_upwards [base_indep hσ hnr hrel hP2 h3 hg hgc V hV] with s hs β c δ hδ hp
               exact absurd hp (hs β c δ hδ) }⟩
  push Not at h3
  obtain ⟨p0, p1, p2, hq, hp2⟩ := h3
  by_cases hsol : ∃ β c : ℝ, P0 * (p1 + C c * p2) = P1 * (p0 + C β * p2)
  · obtain ⟨β0, c0, hsol0⟩ := hsol
    obtain ⟨G', TN, TD, hG', hTN, hTD, hTcop, hTD0⟩ :=
      lowest_terms (P2 * (p1 + C c0 * p2)) (p2 * P1) (mul_ne_zero hp2 hP1)
    refine ⟨{ P0 := P0, P1 := P1, P2 := P2, RN := RN, RD := RD, TN := TN, TD := TD
              hrel := hrel, hP1 := hP1, hR := hR, hRcop := hcop, hRD := hRD, hRna := hRna
              hTcop := hTcop, hTD := hTD0, hTna := ?_, hbase := ?_ }⟩
    · intro a b hT
      refine not_affine_T hσ hnr hrel hq hP1 hP2 hp2 hsol0 (a := a) (b := b) ?_
      rw [hTN, hTD, hT]
      ring
    · intro g hg hgc V _ hV
      filter_upwards [base_quad hσ hnr hrel hq hP2 hg hgc V hV, hne0] with s hs hs0 β c δ hδ hp
      obtain ⟨hi, hS⟩ := hs β c δ hδ hp
      have hc : c = c0 := sol_unique hσ hnr hrel hq hP1 hp2 hS hsol0
      subst hc
      refine ⟨δ, hδ, ?_⟩
      have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) := (An _).smul_mem s hg
      have hf : (fun x => TN.eval (s * g x) - TD.eval (s * g x) * δ x)
          ∈ An (Set.Icc (0 : ℝ) 1) :=
        Submodule.sub_mem _ (eval_comp_mem_An TN hsg)
          ((mem_An.mp (eval_comp_mem_An TD hsg)).mul (hV hδ))
      have hz := cancel_An hf (g := fun x => G'.eval (s * g x))
        (AnalyticOnNhd.continuousOn (eval_comp_mem_An G' hsg))
        (fun x hx => by
          have h1 := hi x hx
          rw [hTN, hTD] at h1
          simp only [eval_mul] at h1
          linear_combination (-1 : ℝ) * h1)
        (fun h0 => hG' (poly_zero_of_vals (mem_An.mp hg).continuousOn hgc hs0 G' h0))
      intro x hx
      linarith [hz x hx]
  · exact ⟨{ P0 := P0, P1 := P1, P2 := P2, RN := RN, RD := RD, TN := RN, TD := RD
             hrel := hrel, hP1 := hP1, hR := hR, hRcop := hcop, hRD := hRD, hRna := hRna
             hTcop := hcop, hTD := hRD, hTna := hRna
             hbase := fun g hg hgc V _ hV => by
               filter_upwards [base_quad hσ hnr hrel hq hP2 hg hgc V hV] with s hs β c δ hδ hp
               exact absurd ⟨β, c, (hs β c δ hδ hp).2⟩ hsol }⟩

end Alg

namespace AnalyticStatement

open Polynomial

/-- **Section `an-minimal` with biases**: a real-analytic `σ` which is not rational, with
`P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, and `R = -P₂/P₁` not affine, has full Lie rank with biases
(scalar input and output, any widths). Neither transcendence nor algebraicity of `σ` is
assumed. -/
theorem fullRankScalar_of_rel_not_affine {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hnr : ¬ IsRat σ) {P0 P1 P2 : ℝ[X]}
    (hrel : ∀ z, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hna : ∀ a b : ℝ, P2 ≠ (C a * X + C b) * P1) : FullRankScalar True σ := by
  obtain ⟨A⟩ := Alg.exists_netData hσ hnr hrel hP1 hna
  exact fullRankScalar_of_netData hσ (Alg.indep2_of_not_isRat hσ hnr) A

end AnalyticStatement

end ConservationLaws
