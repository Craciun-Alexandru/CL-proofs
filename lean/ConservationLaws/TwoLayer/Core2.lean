/-
The analytic core of Theorem `app-s-thm:two` (i), continued (sections/appendix/c-no-laws.tex).

* `Rel.psi_eq_smul`: `ω_k^⊥ = 0`, i.e. `ψ_k = β φ_k`; if not, a direction `u` with `φ_k u = 0`,
  `ψ_k u = 1` gives `P[σ'(z_k)] = 0` on an open set, hence `σ^{(2m-1)} = 0` near a point of the
  half-line on which `σ` is not a polynomial, hence (analytic continuation) `σ` is a polynomial
  there.
* `Rel.polyOn_g`: then `g_k(z) = α_k σ(z) + a_k σ'(z) (β (z - c_k) + γ_k)` is a polynomial on
  each half-line.
-/
import ConservationLaws.TwoLayer.Core

namespace ConservationLaws

namespace TwoLayer

open Polynomial Filter Set
open scoped Topology

theorem polyOn_of_eventually {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) {z0 : ℝ} (hz0 : z0 ∈ U) (N : ℕ)
    (h : iteratedDeriv N f =ᶠ[𝓝 z0] 0) : PolyOn f U :=
  polyOn_of_iteratedDeriv hUo hUc N f hf fun _ hy =>
    (analyticOnNhd_iteratedDeriv hf N).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz0 h hy

namespace Rel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Rel E ι} {σ : ℝ → ℝ}

/-- The function `g_k` of the paper (with `β_k = β`, `γ_k' = γ_k - β c_k`). -/
noncomputable def g (R : Rel E ι) (σ : ℝ → ℝ) (k : ι) (β : ℝ) (z : ℝ) : ℝ :=
  R.α k * σ z + R.a k * deriv σ z * (β * (z - R.c k) + R.γ k)

theorem analyticAt_g (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (k : ι) (β : ℝ) {y : ℝ}
    (hy : y ≠ 0) : AnalyticAt ℝ (fun z => R.g σ k β z + R.γ0) y := by
  have h1 : AnalyticAt ℝ σ y := hσ y hy
  have h2 : AnalyticAt ℝ (deriv σ) y := h1.deriv
  simp only [g]
  fun_prop

/-- Moving along `u` (`φ_k u = 0`, `ψ_k u = 1`) adds `τ a_k P[σ'(z_k)]`. -/
theorem PV_term_shift (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (k : ι) {u : E}
    (hu0 : R.φ k u = 0) (hu1 : R.ψ k u = 1) (hs : List ℝ) (hl : hs.length = (R.vs k).length)
    (x : E) (τ : ℝ) :
    PV (scale hs (R.vs k)) (fun x => R.term σ k x + R.γ0) (x + τ • u)
      = PV (scale hs (R.vs k)) (fun x => R.term σ k x + R.γ0) x
        + τ * (R.a k * Dl hs (deriv σ) (R.φ k x + R.c k)) := by
  rw [← congrFun (PV_shift _ _ (τ • u)) x]
  have h2 : (fun y => R.term σ k (y + τ • u) + R.γ0)
      = fun y => (R.term σ k y + R.γ0) + τ * (R.a k * deriv σ (R.φ k y + R.c k)) := by
    funext y
    simp only [term, map_add, map_smul, hu0, hu1, smul_eq_mul, mul_zero, add_zero, mul_one]
    ring
  rw [h2, PV_add, PV_const_mul, PV_const_mul]
  beta_reduce
  rw [PV_comp (R.φ k) (R.c k) (deriv σ),
    map_scale_of_eq_one (R.φ k) hs (R.vs k) hl (vs_spec hpar k)]

/-- If `ψ_k = β φ_k`, the `k`-th term is `g_k(z_k) + γ_0` and `P` acts on it as `Dl`. -/
theorem PV_term_comp (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (k : ι) {β : ℝ}
    (hψ : R.ψ k = β • R.φ k) (hs : List ℝ) (hl : hs.length = (R.vs k).length) (x : E) :
    PV (scale hs (R.vs k)) (fun x => R.term σ k x + R.γ0) x
      = Dl hs (fun z => R.g σ k β z + R.γ0) (R.φ k x + R.c k) := by
  have h : (fun x => R.term σ k x + R.γ0)
      = fun x => (fun z => R.g σ k β z + R.γ0) (R.φ k x + R.c k) := by
    funext x
    simp only [term, g, hψ, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h, PV_comp (R.φ k) (R.c k) (fun z => R.g σ k β z + R.γ0),
    map_scale_of_eq_one (R.φ k) hs (R.vs k) hl (vs_spec hpar k)]

theorem good_of_generic {k : ι} {x0 : E} {z0 : ℝ} (hz0 : z0 ≠ 0) (hx0k : R.φ k x0 + R.c k = z0)
    (hx0j : ∀ j, j ≠ k → R.φ j x0 + R.c j ≠ 0) : R.Good x0 := fun j => by
  by_cases hj : j = k
  · subst hj; rw [hx0k]; exact hz0
  · exact hx0j j hj

/-- **`ω_k^⊥ = 0`** (proof of `app-s-thm:two` (i)): `ψ_k` is a multiple of `φ_k`. Only
`a_k ≠ 0` for this `k` is used. -/
theorem psi_eq_smul_of_ne (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (hφ : ∀ k, R.φ k ≠ 0)
    {k : ι} (hak : R.a k ≠ 0) (hrel : ∀ x, R.Good x → R.Phi σ x = 0) :
    ∃ β : ℝ, R.ψ k = β • R.φ k := by
  by_contra hne
  push Not at hne
  obtain ⟨u, hu0, hu1⟩ := exists_ker_one hne
  obtain ⟨e, he⟩ := exists_eq_one (hφ k)
  set n := (R.vs k).length with hn
  have key : ∀ z0 : ℝ, z0 ≠ 0 → iteratedDeriv (2 * n + 1) σ =ᶠ[𝓝 z0] 0 := by
    intro z0 hz0
    obtain ⟨x0, hx0k, hx0j⟩ := exists_generic R.φ R.c k (hφ k) (fun j hj => hpar j k hj) z0
    obtain ⟨η, hη, hηz, hbox⟩ :=
      exists_eta σ hpar hrel k (good_of_generic hz0 hx0k hx0j) e u n
    rw [hx0k] at hηz
    have hD : ∀ hs : List ℝ, hs.length = n → (∀ h ∈ hs, |h| < η) → ∀ y, |y - z0| < η →
        Dl hs (deriv σ) y = 0 := by
      intro hs hl hsm y hy
      have hA := hbox (y - z0) 0 hs hy (by simp; exact hη.le) hl hsm
      have hB := hbox (y - z0) (η / 2) hs hy (by rw [abs_of_pos (by linarith)]; linarith) hl hsm
      rw [zero_smul, add_zero] at hA
      rw [PV_term_shift hpar k hu0 hu1 hs hl, hA, zero_add] at hB
      have hφx : R.φ k (x0 + (y - z0) • e) + R.c k = y := by
        simp only [map_add, map_smul, he, smul_eq_mul, mul_one]
        linarith [hx0k]
      rw [hφx] at hB
      have h1 : R.a k * Dl hs (deriv σ) y = 0 :=
        (mul_eq_zero.mp hB).resolve_left (by linarith)
      exact (mul_eq_zero.mp h1).resolve_left hak
    have hz := iteratedDeriv_eq_zero_of_Dl n (deriv σ) z0 η hη (fun y hy => (hσ y (by
      rintro rfl
      rw [zero_sub, abs_neg] at hy
      linarith)).deriv) hD
    filter_upwards [Metric.ball_mem_nhds z0 hη] with y hy
    rw [iteratedDeriv_succ']
    exact hz y (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
  rcases hnp with hU | hU
  · exact hU (polyOn_of_eventually isOpen_Ioi (convex_Ioi 0).isPreconnected
      (fun y hy => hσ y (ne_of_gt hy)) (mem_Ioi.2 one_pos) _ (key 1 one_ne_zero))
  · exact hU (polyOn_of_eventually isOpen_Iio (convex_Iio 0).isPreconnected
      (fun y hy => hσ y (ne_of_lt hy)) (mem_Iio.2 (by norm_num : (-1 : ℝ) < 0)) _
      (key (-1) (by norm_num)))

/-- **`ω_k^⊥ = 0`** (proof of `app-s-thm:two` (i)): `ψ_k` is a multiple of `φ_k`. -/
theorem psi_eq_smul (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (hφ : ∀ k, R.φ k ≠ 0)
    (ha : ∀ k, R.a k ≠ 0) (hrel : ∀ x, R.Good x → R.Phi σ x = 0) (k : ι) :
    ∃ β : ℝ, R.ψ k = β • R.φ k :=
  psi_eq_smul_of_ne hσ hnp hpar hφ (ha k) hrel

/-- **`g_k^{(2(m-1))} = 0`** at every `z ≠ 0` (proof of `app-s-thm:two` (i)). -/
theorem iteratedDeriv_g (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (hφ : ∀ k, R.φ k ≠ 0)
    (hrel : ∀ x, R.Good x → R.Phi σ x = 0) (k : ι) {β : ℝ} (hψ : R.ψ k = β • R.φ k)
    (z0 : ℝ) (hz0 : z0 ≠ 0) :
    iteratedDeriv (2 * (R.vs k).length) (fun z => R.g σ k β z + R.γ0) z0 = 0 := by
  obtain ⟨e, he⟩ := exists_eq_one (hφ k)
  set n := (R.vs k).length with hn
  obtain ⟨x0, hx0k, hx0j⟩ := exists_generic R.φ R.c k (hφ k) (fun j hj => hpar j k hj) z0
  obtain ⟨η, hη, hηz, hbox⟩ :=
    exists_eta σ hpar hrel k (good_of_generic hz0 hx0k hx0j) e 0 n
  rw [hx0k] at hηz
  refine iteratedDeriv_eq_zero_of_Dl n _ z0 η hη (fun y hy => analyticAt_g hσ k β (by
    rintro rfl
    rw [zero_sub, abs_neg] at hy
    linarith)) ?_ z0 (by simpa using hη)
  intro hs hl hsm y hy
  have hA := hbox (y - z0) 0 hs hy (by simp; exact hη.le) hl hsm
  rw [zero_smul, add_zero, PV_term_comp hpar k hψ hs hl] at hA
  have hφx : R.φ k (x0 + (y - z0) • e) + R.c k = y := by
    simp only [map_add, map_smul, he, smul_eq_mul, mul_one]
    linarith [hx0k]
  rwa [hφx] at hA

/-- **`g_k` is a polynomial on each half-line.** -/
theorem polyOn_g (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (hφ : ∀ k, R.φ k ≠ 0)
    (hrel : ∀ x, R.Good x → R.Phi σ x = 0) (k : ι) {β : ℝ} (hψ : R.ψ k = β • R.φ k) :
    PolyOn (R.g σ k β) (Ioi 0) ∧ PolyOn (R.g σ k β) (Iio 0) := by
  have side : ∀ U : Set ℝ, IsOpen U → IsPreconnected U → (∀ y ∈ U, y ≠ 0) →
      PolyOn (R.g σ k β) U := by
    intro U hUo hUc hU0
    obtain ⟨p, hp⟩ := polyOn_of_iteratedDeriv hUo hUc _ _
      (fun y hy => analyticAt_g hσ k β (hU0 y hy))
      (fun y hy => iteratedDeriv_g hσ hpar hφ hrel k hψ y (hU0 y hy))
    exact ⟨p - C R.γ0, fun y hy => by rw [eval_sub, eval_C, ← hp y hy]; ring⟩
  exact ⟨side _ isOpen_Ioi (convex_Ioi 0).isPreconnected fun y hy => ne_of_gt hy,
    side _ isOpen_Iio (convex_Iio 0).isPreconnected fun y hy => ne_of_lt hy⟩

end Rel

end TwoLayer

end ConservationLaws
