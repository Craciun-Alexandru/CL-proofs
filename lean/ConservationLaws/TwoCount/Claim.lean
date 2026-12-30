/-
The claim `app-eq:two-claim` in the proof of Theorem `app-thm:two-count`
(sections/appendix/g-other.tex), on a real vector space `E`: if the relation `app-eq:two-rel`
`∑_k [ȧ_k s(v_k(x)) + a_k s'(v_k(x)) v̇_k(x)] + ḃ_0 = 0` holds off the hyperplanes `v_k = 0`, with
`s` of class (P) at `0` and not a polynomial, then `v̇_k = t_k v_k` and `ȧ_k = -r t_k a_k`.

The relation is `TwoLayer.Rel` with `σ = sP cp cm r`: `v_k = φ_k x + c_k`, `v̇_k = ψ_k x + γ_k`,
`ȧ_k = α_k`, `ḃ_0 = γ_0`.
-/
import ConservationLaws.TwoCount.OneDim
import ConservationLaws.TwoCount.Generic
import ConservationLaws.TwoLayer.Core

namespace ConservationLaws

namespace TwoCount

open Polynomial Filter Set TwoLayer
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {cp cm r : ℝ}

theorem analyticAt_deriv_sP {t : ℝ} (ht : t ≠ 0) : AnalyticAt ℝ (deriv (sP cp cm r)) t :=
  (analyticAt_sP ht).deriv

/-- Points near a point off the hyperplanes `H_j`, `j ≠ k`, are off them as well. -/
theorem eventually_off_line (R : TwoLayer.Rel E ι) (k : ι) {x : E}
    (hx : ∀ j, j ≠ k → R.φ j x + R.c j ≠ 0) (e : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, j ≠ k → R.φ j (x + t • e) + R.c j ≠ 0 := by
  rw [Filter.eventually_all]
  intro j
  by_cases hj : j ≠ k
  · have hc : Continuous fun t : ℝ => R.φ j (x + t • e) + R.c j := by
      simp only [map_add, map_smul, smul_eq_mul]; fun_prop
    have := hc.continuousAt (x := 0) |>.eventually_ne (by simpa using hx j hj)
    filter_upwards [this] with t ht _ using ht
  · exact Eventually.of_forall fun t h => absurd h hj

/-- **The step `P = 0`** in the proof of `app-thm:two-count`: at a point `x` of `H_k` on no
other `H_j`, and for `e` with `φ_k e = 1`, `a_k β = 0` with `β = v̇_k(x)`, and
`ȧ_k = -r ε a_k` with `ε = ψ_k e`. Here `a_k = 0` is allowed (then `ȧ_k = 0`). -/
theorem step_gen (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r) {R : TwoLayer.Rel E ι} {k : ι}
    (hrel : ∀ x, R.Good x → R.Phi (sP cp cm r) x = 0)
    {x : E} (hxk : R.φ k x + R.c k = 0) (hx : ∀ j, j ≠ k → R.φ j x + R.c j ≠ 0)
    {e : E} (he : R.φ k e = 1) :
    (R.a k = 0 ∨ R.ψ k x + R.γ k = 0) ∧ R.α k = -(r * R.ψ k e * R.a k) := by
  set s := sP cp cm r with hsdef
  set β := R.ψ k x + R.γ k with hβ
  set ε := R.ψ k e with hε
  set P : ℝ[X] := C (R.a k * r * β) + C (R.α k + R.a k * r * ε) * X with hP
  set g : ℝ → ℝ := fun t => -(∑ j ∈ Finset.univ.erase k, R.term s j (x + t • e) + R.γ0)
    with hgdef
  -- the terms `j ≠ k` are analytic near `t = 0`
  have hterm : ∀ j ∈ Finset.univ.erase k, AnalyticAt ℝ (fun t : ℝ => R.term s j (x + t • e)) 0 := by
    intro j hj
    have hjk := Finset.ne_of_mem_erase hj
    have eq : (fun t : ℝ => R.term s j (x + t • e)) = fun t =>
        R.α j * s (R.φ j x + t * R.φ j e + R.c j) +
          R.a j * deriv s (R.φ j x + t * R.φ j e + R.c j) * (R.ψ j x + t * R.ψ j e + R.γ j) := by
      funext t
      simp only [Rel.term, map_add, map_smul, smul_eq_mul]
    rw [eq]
    have hin : AnalyticAt ℝ (fun t : ℝ => R.φ j x + t * R.φ j e + R.c j) 0 := by fun_prop
    have hin2 : AnalyticAt ℝ (fun t : ℝ => R.ψ j x + t * R.ψ j e + R.γ j) 0 := by fun_prop
    have h0 : R.φ j x + 0 * R.φ j e + R.c j ≠ 0 := by simpa using hx j hjk
    have h1 : AnalyticAt ℝ (fun t : ℝ => s (R.φ j x + t * R.φ j e + R.c j)) 0 :=
      AnalyticAt.comp (g := s) (f := fun t : ℝ => R.φ j x + t * R.φ j e + R.c j)
        (analyticAt_sP h0) hin
    have h2 : AnalyticAt ℝ (fun t : ℝ => deriv s (R.φ j x + t * R.φ j e + R.c j)) 0 :=
      AnalyticAt.comp (g := deriv s) (f := fun t : ℝ => R.φ j x + t * R.φ j e + R.c j)
        (analyticAt_deriv_sP h0) hin
    exact (analyticAt_const.mul h1).add ((analyticAt_const.mul h2).mul hin2)
  have hg : AnalyticAt ℝ g 0 :=
    ((Finset.analyticAt_fun_sum _ hterm).add analyticAt_const).neg
  -- a neighbourhood of `0` on which the points `x + t e` are off the `H_j`, `j ≠ k`
  obtain ⟨η, hη, hηoff⟩ := Metric.eventually_nhds_iff.mp (eventually_off_line R k hx e)
  have hlk : ∀ t : ℝ, R.φ k (x + t • e) + R.c k = t := by
    intro t; simp only [map_add, map_smul, smul_eq_mul, he]; linarith
  have hkey : ∀ t, t ≠ 0 → |t| < η → R.term s k (x + t • e) = g t := by
    intro t ht0 htη
    have hgood : R.Good (x + t • e) := by
      intro j
      by_cases hj : j = k
      · subst hj; rw [hlk]; exact ht0
      · exact hηoff (by simpa using htη) j hj
    have h0 := hrel _ hgood
    simp only [Rel.Phi] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h0
    simp only [hgdef]
    linarith
  have hkt : ∀ t, R.term s k (x + t • e) = R.α k * s t + R.a k * deriv s t * (β + t * ε) := by
    intro t
    simp only [Rel.term]
    rw [hlk]
    simp only [hβ, hε, map_add, map_smul, smul_eq_mul]
    ring
  have hR : ∀ t ∈ Ioo 0 η, g t = cp * t ^ (r - 1) * P.eval t := by
    intro t ht
    rw [← hkey t ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2), hkt, hsdef, sP_pos ht.1,
      deriv_sP_pos ht.1]
    have : t ^ r = t ^ (r - 1) * t := by
      rw [← Real.rpow_add_one ht.1.ne']; ring_nf
    rw [this]
    simp only [hP, eval_add, eval_C, eval_mul, eval_X]
    ring
  have hL : ∀ t ∈ Ioo (-η) 0, g t = -(cm * (-t) ^ (r - 1) * P.eval t) := by
    intro t ht
    rw [← hkey t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1]), hkt, hsdef, sP_neg ht.2,
      deriv_sP_neg ht.2]
    have hp : 0 < -t := neg_pos.mpr ht.2
    have : (-t) ^ r = (-t) ^ (r - 1) * (-t) := by
      rw [← Real.rpow_add_one hp.ne']; ring_nf
    rw [this]
    simp only [hP, eval_add, eval_C, eval_mul, eval_X]
    ring
  have hP0 := poly_eq_zero_of_branch hr0 hcls hg hη hR hL
  have c0 := congrArg (fun Q : ℝ[X] => Q.coeff 0) hP0
  have c1 := congrArg (fun Q : ℝ[X] => Q.coeff 1) hP0
  simp [hP] at c0 c1
  refine ⟨?_, by linarith⟩
  rcases c0 with (h | h) | h
  · exact Or.inl h
  · exact absurd h hr0.ne'
  · exact Or.inr h

/-- **The step `P = 0`** in the proof of `app-thm:two-count`, with `a_k ≠ 0`. -/
theorem step (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r) {R : TwoLayer.Rel E ι} {k : ι}
    (ha : R.a k ≠ 0) (hrel : ∀ x, R.Good x → R.Phi (sP cp cm r) x = 0)
    {x : E} (hxk : R.φ k x + R.c k = 0) (hx : ∀ j, j ≠ k → R.φ j x + R.c j ≠ 0)
    {e : E} (he : R.φ k e = 1) :
    R.ψ k x + R.γ k = 0 ∧ R.α k = -(r * R.ψ k e * R.a k) := by
  obtain ⟨h1, h2⟩ := step_gen hr0 hcls hrel hxk hx he
  exact ⟨h1.resolve_left ha, h2⟩

/-- **The claim `app-eq:two-claim`** of Theorem `app-thm:two-count`, for one neuron `k` with
`a_k ≠ 0`: there is `t_k` with `v̇_k = t_k v_k` (that is `ψ_k = t_k φ_k` and `γ_k = t_k c_k`) and
`ȧ_k = -r t_k a_k`. -/
theorem claim_of_ne (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r) {R : TwoLayer.Rel E ι}
    (hφ : ∀ k, R.φ k ≠ 0)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k ∨ R.c j ≠ s * R.c k)
    (hrel : ∀ x, R.Good x → R.Phi (sP cp cm r) x = 0) {k : ι} (hak : R.a k ≠ 0) :
    ∃ t : ℝ, R.ψ k = t • R.φ k ∧ R.γ k = t * R.c k ∧ R.α k = -(r * t * R.a k) := by
  obtain ⟨x, hxk, hx⟩ := exists_generic_aff R.φ R.c k (hφ k) fun j hj => hpar j k hj
  obtain ⟨e, he⟩ := exists_eq_one (hφ k)
  have hs := step hr0 hcls hak hrel hxk hx he
  have hmul : ∃ t : ℝ, R.ψ k = t • R.φ k := by
    by_contra hne
    push Not at hne
    obtain ⟨u, hu0, hu1⟩ := exists_ker_one hne
    obtain ⟨τ, hτ, hτ0⟩ := ((eventually_off_line R k hx u).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
    have hk' : R.φ k (x + τ • u) + R.c k = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hu0, mul_zero, add_zero]; exact hxk
    have h' := (step hr0 hcls hak hrel hk' hτ he).1
    simp only [map_add, map_smul, smul_eq_mul, hu1, mul_one] at h'
    exact hτ0 (Set.mem_singleton_iff.mpr (by linarith [hs.1]))
  obtain ⟨t, ht⟩ := hmul
  have hψe : R.ψ k e = t := by rw [ht]; simp [he]
  have hψx : R.ψ k x = t * R.φ k x := by rw [ht]; simp
  refine ⟨t, ht, ?_, ?_⟩
  · have h1 := hs.1
    rw [hψx] at h1
    have : R.φ k x = -R.c k := by linarith
    rw [this] at h1
    linarith
  · rw [hs.2, hψe]

/-- **The claim `app-eq:two-claim`** of Theorem `app-thm:two-count` (all `a_k ≠ 0`). -/
theorem claim (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r) {R : TwoLayer.Rel E ι}
    (hφ : ∀ k, R.φ k ≠ 0) (ha : ∀ k, R.a k ≠ 0)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k ∨ R.c j ≠ s * R.c k)
    (hrel : ∀ x, R.Good x → R.Phi (sP cp cm r) x = 0) (k : ι) :
    ∃ t : ℝ, R.ψ k = t • R.φ k ∧ R.γ k = t * R.c k ∧ R.α k = -(r * t * R.a k) :=
  claim_of_ne hr0 hcls hφ hpar hrel (ha k)

/-- Some point lies on none of the hyperplanes `H_k`. -/
theorem exists_good {R : TwoLayer.Rel E ι} (hφ : ∀ k, R.φ k ≠ 0)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k ∨ R.c j ≠ s * R.c k) (k : ι) :
    ∃ x, R.Good x := by
  obtain ⟨x, hxk, hx⟩ := exists_generic_aff R.φ R.c k (hφ k) fun j hj => hpar j k hj
  obtain ⟨e, he⟩ := exists_eq_one (hφ k)
  obtain ⟨τ, hτ, hτ0⟩ := ((eventually_off_line R k hx e).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
  refine ⟨x + τ • e, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj
    have : R.φ j (x + τ • e) + R.c j = τ := by
      simp only [map_add, map_smul, smul_eq_mul, he]; linarith
    rw [this]; exact hτ0
  · exact hτ j hj

/-- With the claim for every `k`, each term of the relation vanishes off `H_k`
(`v s'(v) = r s(v)`), so `ḃ_0 = 0`. -/
theorem gamma0_eq_zero {R : TwoLayer.Rel E ι} (hφ : ∀ k, R.φ k ≠ 0)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k ∨ R.c j ≠ s * R.c k)
    (hrel : ∀ x, R.Good x → R.Phi (sP cp cm r) x = 0) (k0 : ι)
    (ht : ∀ k, ∃ t : ℝ, R.ψ k = t • R.φ k ∧ R.γ k = t * R.c k ∧ R.α k = -(r * t * R.a k)) :
    R.γ0 = 0 := by
  obtain ⟨x, hx⟩ := exists_good hφ hpar k0
  have h := hrel x hx
  simp only [Rel.Phi] at h
  rw [Finset.sum_eq_zero fun k _ => ?_, zero_add] at h
  · exact h
  obtain ⟨t, h1, h2, h3⟩ := ht k
  have he := euler_sP (cp := cp) (cm := cm) (r := r) (hx k)
  simp only [Rel.term, h1, h2, h3, LinearMap.smul_apply, smul_eq_mul]
  have : t * R.φ k x + t * R.c k = t * (R.φ k x + R.c k) := by ring
  rw [this]
  linear_combination (t * R.a k) * he

end TwoCount

end ConservationLaws
