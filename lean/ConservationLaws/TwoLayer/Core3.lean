/-
The analytic core of Theorem `app-s-thm:two` (i), end (sections/appendix/c-no-laws.tex): the
gluing `q_k^+ = q_k^-` near a point of `H_k` which lies on no other hyperplane, and the core
statement `Rel.core`: every `ψ_k` is a multiple `β_k φ_k` and `g_k` is one polynomial on
`ℝ \ {0}`.
-/
import ConservationLaws.TwoLayer.Core2

namespace ConservationLaws

namespace TwoLayer

open Polynomial Filter Set
open scoped Topology

namespace Rel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Rel E ι} {σ : ℝ → ℝ}

theorem term_eq_g {k : ι} {β : ℝ} (hψ : R.ψ k = β • R.φ k) (x : E) :
    R.term σ k x = R.g σ k β (R.φ k x + R.c k) := by
  simp only [term, g, hψ, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A polynomial vanishing on an interval `(a, b)`, `a < b`, is zero. -/
theorem eq_zero_of_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, p.eval t = 0) :
    p = 0 :=
  p.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite hab).mono fun t ht => h t ht)

/-- **The core of `app-s-thm:two` (i), with `ω_j^⊥ = 0` given.** If every `ψ_j` is a multiple
of `φ_j` (for instance because `a_j ≠ 0`, `psi_eq_smul_of_ne`, possibly for another output) and
the relation `app-s-eq:rel2` holds off the hyperplanes, then `g_k` is one polynomial on
`ℝ \ {0}`. No hypothesis `a_k ≠ 0` and no non-polynomiality of `σ` is used here. -/
theorem core_of_psi (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (hφ : ∀ k, R.φ k ≠ 0)
    (hψ : ∀ j, ∃ β : ℝ, R.ψ j = β • R.φ j) (hrel : ∀ x, R.Good x → R.Phi σ x = 0) (k : ι) :
    ∃ β : ℝ, R.ψ k = β • R.φ k ∧ ∃ q : ℝ[X], ∀ z, z ≠ 0 → R.g σ k β z = q.eval z := by
  choose β hβ using hψ
  have hpoly := fun j => polyOn_g hσ hpar hφ hrel j (hβ j)
  choose Pp hPp using fun j => (hpoly j).1
  choose Pm hPm using fun j => (hpoly j).2
  refine ⟨β k, hβ k, Pp k, ?_⟩
  -- the gluing at a point of `H_k` on no other hyperplane
  obtain ⟨e, he⟩ := exists_eq_one (hφ k)
  obtain ⟨x0, hx0k, hx0j⟩ := exists_generic R.φ R.c k (hφ k) (fun j hj => hpar j k hj) 0
  set s : ι → ℝ := fun j => R.φ j x0 + R.c j with hs
  have hev : ∀ j, ∀ᶠ η in 𝓝 (0 : ℝ), j ≠ k → η * |R.φ j e| < |s j| := fun j => by
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ h => absurd hj h
    · have hpos : 0 < |s j| := abs_pos.mpr (hx0j j hj)
      filter_upwards [((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
        (eventually_lt_nhds hpos)] with η hη _ using hη
  obtain ⟨η, hηj, hη⟩ := ((Filter.eventually_all.2 hev).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)) |>.exists
  have hη : (0 : ℝ) < η := hη
  let P : ι → ℝ[X] := fun j => if 0 < s j then Pp j else Pm j
  -- near `x0`, the other terms are polynomials in `t`
  have hside : ∀ j, j ≠ k → ∀ t, |t| < η →
      R.g σ j (β j) (s j + t * R.φ j e) = (P j).eval (s j + t * R.φ j e) := by
    intro j hj t ht
    have hb : |t * R.φ j e| < |s j| := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)) (hηj j hj)
    by_cases hpos : 0 < s j
    · simp only [P, if_pos hpos]
      refine hPp j _ (mem_Ioi.2 ?_)
      rw [abs_of_pos hpos] at hb
      linarith [(abs_lt.mp hb).1]
    · have hneg : s j < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hx0j j hj)
      simp only [P, if_neg hpos]
      refine hPm j _ (mem_Iio.2 ?_)
      rw [abs_of_neg hneg] at hb
      linarith [(abs_lt.mp hb).2]
  let Q : ℝ[X] := ∑ j ∈ Finset.univ.erase k, (P j).comp (C (s j) + C (R.φ j e) * X) + C R.γ0
  have hval : ∀ t, |t| < η → t ≠ 0 → R.g σ k (β k) t + Q.eval t = 0 := by
    intro t ht ht0
    have hgood : R.Good (x0 + t • e) := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp only [map_add, map_smul, he, smul_eq_mul, mul_one]
        rw [show R.φ j x0 + t + R.c j = R.φ j x0 + R.c j + t by ring, hx0k, zero_add]
        exact ht0
      · have hb : |t * R.φ j e| < |s j| := by
          rw [abs_mul]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)) (hηj j hj)
        simp only [map_add, map_smul, smul_eq_mul]
        intro h0
        have : s j = -(t * R.φ j e) := by simp only [hs]; linarith
        rw [this, abs_neg] at hb
        exact lt_irrefl _ hb
    have h := hrel _ hgood
    simp only [Phi] at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h
    have hk : R.term σ k (x0 + t • e) = R.g σ k (β k) t := by
      rw [term_eq_g (hβ k)]
      congr 1
      simp only [map_add, map_smul, he, smul_eq_mul, mul_one]
      linarith [hx0k]
    have hj : ∀ j ∈ Finset.univ.erase k, R.term σ j (x0 + t • e)
        = (P j).eval (s j + t * R.φ j e) := by
      intro j hjm
      rw [term_eq_g (hβ j), ← hside j (Finset.ne_of_mem_erase hjm) t ht]
      congr 1
      simp only [hs, map_add, map_smul, smul_eq_mul]
      ring
    rw [hk, Finset.sum_congr rfl hj] at h
    simp only [Q, eval_add, eval_finsetSum, eval_comp, eval_C, eval_mul, eval_X]
    rw [Finset.sum_congr rfl fun j _ => by rw [mul_comm (R.φ j e) t]]
    linarith
  have h1 : Pp k + Q = 0 := eq_zero_of_Ioo hη fun t ht => by
    have := hval t (by rw [abs_of_pos ht.1]; exact ht.2) (ne_of_gt ht.1)
    rw [hPp k t ht.1] at this
    rw [eval_add]; exact this
  have h2 : Pm k + Q = 0 := eq_zero_of_Ioo (neg_lt_zero.mpr hη) fun t ht => by
    have := hval t (by rw [abs_of_neg ht.2]; linarith [ht.1]) (ne_of_lt ht.2)
    rw [hPm k t ht.2] at this
    rw [eval_add]; exact this
  have hpm : Pp k = Pm k := by
    have := h1.trans h2.symm
    exact add_right_cancel this
  intro z hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · rw [hpm]; exact hPm k z hz
  · exact hPp k z hz

/-- **The core of `app-s-thm:two` (i).** Let `σ` be analytic on `ℝ \ {0}` and not a polynomial on
one of the half-lines, let the `φ_k` be pairwise non-parallel and nonzero and the `a_k`
nonzero. If the relation `app-s-eq:rel2` holds off the hyperplanes, then `ψ_k = β_k φ_k` and
`g_k(z) = α_k σ(z) + a_k σ'(z) (β_k (z - c_k) + γ_k)` is a polynomial on `ℝ \ {0}`. -/
theorem core (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hpar : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k) (hφ : ∀ k, R.φ k ≠ 0)
    (ha : ∀ k, R.a k ≠ 0) (hrel : ∀ x, R.Good x → R.Phi σ x = 0) (k : ι) :
    ∃ β : ℝ, R.ψ k = β • R.φ k ∧ ∃ q : ℝ[X], ∀ z, z ≠ 0 → R.g σ k β z = q.eval z :=
  core_of_psi hσ hpar hφ (fun j => psi_eq_smul hσ hnp hpar hφ ha hrel j) hrel k

end Rel

end TwoLayer

end ConservationLaws
