/-
One-dimensional facts for Theorem `app-thm:two-count` (sections/appendix/g-other.tex).

* `sP cp cm r = powerAbout cp cm 0 r`, the activation of class (P) shifted to `z₀ = 0`; its
  values and derivatives on both sides of `0`, analyticity off `0`, and `z s'(z) = r s(z)`.
* `ClassPNonPoly cp cm r`: "non-polynomial function of class (P)": `r` is not an integer and
  `(c₊, c₋) ≠ 0`, or `r = n ∈ ℕ` and `c₋ ≠ (-1)^n c₊`.
* `poly_eq_zero_of_branch`: if `κ(t) |t|^{r-1} P(t)` (with `κ = c₊` for `t > 0`, `κ = -c₋` for
  `t < 0`) coincides near `0` with a function analytic at `0`, then `P = 0`.
-/
import ConservationLaws.Branch
import ConservationLaws.ClassH
import Mathlib.Analysis.Analytic.Polynomial

namespace ConservationLaws

namespace TwoCount

open Polynomial Filter Set
open scoped Topology ContDiff

/-- The shifted activation of class (P), `s(v) = σ(z₀ + v)`. -/
noncomputable def sP (cp cm r : ℝ) : ℝ → ℝ := powerAbout cp cm 0 r

/-- A **non-polynomial function of class (P)** (Theorem `app-thm:two-count`). -/
def ClassPNonPoly (cp cm r : ℝ) : Prop :=
  ((∀ n : ℤ, r ≠ n) ∧ (cp ≠ 0 ∨ cm ≠ 0)) ∨ (∃ n : ℕ, r = n ∧ cm ≠ (-1) ^ n * cp)

variable {cp cm r : ℝ}

@[fun_prop]
theorem analyticAt_eval (P : ℝ[X]) {f : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun x => P.eval (f x)) z :=
  AnalyticAt.comp (g := fun y => P.eval y) (f := f)
    (_root_.AnalyticOnNhd.eval_polynomial P (f z) (Set.mem_univ _)) hf

@[fun_prop]
theorem meromorphicAt_eval (P : ℝ[X]) {f : ℝ → ℝ} {z : ℝ} (hf : AnalyticAt ℝ f z) :
    MeromorphicAt (fun x => P.eval (f x)) z :=
  (analyticAt_eval P hf).meromorphicAt

theorem sP_pos {t : ℝ} (ht : 0 < t) : sP cp cm r t = cp * t ^ r := by
  simp [sP, powerAbout_of_le ht.le]

theorem sP_neg {t : ℝ} (ht : t < 0) : sP cp cm r t = cm * (-t) ^ r := by
  simp [sP, powerAbout_of_lt ht]

theorem sP_eventually_pos {t : ℝ} (ht : 0 < t) :
    sP cp cm r =ᶠ[𝓝 t] fun y => cp * y ^ r := by
  filter_upwards [Ioi_mem_nhds ht] with y hy using sP_pos hy

theorem sP_eventually_neg {t : ℝ} (ht : t < 0) :
    sP cp cm r =ᶠ[𝓝 t] fun y => cm * (-y) ^ r := by
  filter_upwards [Iio_mem_nhds ht] with y hy using sP_neg hy

theorem analyticAt_sP {t : ℝ} (ht : t ≠ 0) : AnalyticAt ℝ (sP cp cm r) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have ha : AnalyticAt ℝ (fun y : ℝ => y ^ r) (-t) :=
      (Real.contDiffAt_rpow_const_of_ne (n := ω) (p := r) (by linarith)).analyticAt
    have : AnalyticAt ℝ (fun y => cm * (-y) ^ r) t :=
      analyticAt_const.mul (AnalyticAt.comp (g := fun y : ℝ => y ^ r) (f := fun y => -y) ha
        (by fun_prop))
    exact this.congr (sP_eventually_neg h).symm
  · have ha : AnalyticAt ℝ (fun y : ℝ => y ^ r) t :=
      (Real.contDiffAt_rpow_const_of_ne (n := ω) (p := r) ht).analyticAt
    exact (analyticAt_const.mul ha).congr (sP_eventually_pos h).symm

theorem deriv_sP_pos {t : ℝ} (ht : 0 < t) : deriv (sP cp cm r) t = cp * (r * t ^ (r - 1)) := by
  rw [(sP_eventually_pos ht).deriv_eq]
  exact ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul cp).deriv

theorem deriv_sP_neg {t : ℝ} (ht : t < 0) :
    deriv (sP cp cm r) t = -(cm * (r * (-t) ^ (r - 1))) := by
  rw [(sP_eventually_neg ht).deriv_eq]
  have h := ((Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr ht).ne')).comp t
    (hasDerivAt_neg t)).const_mul cm
  rw [show (fun y => cm * (-y) ^ r) = (fun y => cm * ((fun x => x ^ r) ∘ Neg.neg) y) from rfl,
    h.deriv]
  ring

/-- `v s'(v) = r s(v)` for `v ≠ 0`. -/
theorem euler_sP {v : ℝ} (hv : v ≠ 0) : v * deriv (sP cp cm r) v = r * sP cp cm r v := by
  rcases lt_or_gt_of_ne hv with h | h
  · rw [deriv_sP_neg h, sP_neg h]
    have hp : 0 < -v := neg_pos.mpr h
    have : (-v) ^ r = (-v) ^ (r - 1) * (-v) := by
      rw [← Real.rpow_add_one hp.ne']; ring_nf
    rw [this]; ring
  · rw [deriv_sP_pos h, sP_pos h]
    have : v ^ r = v ^ (r - 1) * v := by
      rw [← Real.rpow_add_one h.ne']; ring_nf
    rw [this]; ring

theorem poly_eq_zero_of_eventually {P : ℝ[X]} {a : ℝ} (h : ∀ᶠ t in 𝓝[>] a, P.eval t = 0) :
    P = 0 := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact P.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite (mem_Ioi.mp hb)).mono fun t ht => hsub ht)

theorem poly_eq_zero_of_eventually_lt {P : ℝ[X]} {a : ℝ} (h : ∀ᶠ t in 𝓝[<] a, P.eval t = 0) :
    P = 0 := by
  obtain ⟨b, hb, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  exact P.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite (mem_Iio.mp hb)).mono fun t ht => hsub ht)

/-- **The step `P = 0`** of the proof of `app-thm:two-count`. -/
theorem poly_eq_zero_of_branch (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r) {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g 0)
    {η : ℝ} (hη : 0 < η) {P : ℝ[X]}
    (hR : ∀ t ∈ Ioo 0 η, g t = cp * t ^ (r - 1) * P.eval t)
    (hL : ∀ t ∈ Ioo (-η) 0, g t = -(cm * (-t) ^ (r - 1) * P.eval t)) : P = 0 := by
  rcases hcls with ⟨hr, hc⟩ | ⟨n, rfl, hc⟩
  · have hr' : ∀ n : ℤ, r - 1 ≠ n := fun n h => hr (n + 1) (by push_cast; linarith)
    rcases hc with hc | hc
    · obtain ⟨h1, -⟩ := branch (τ := 0) hr' hη (M := fun t => cp * P.eval t) (G := g)
        (by fun_prop) hg.meromorphicAt (fun t ht => by
          rw [hR t (by simpa using ht)]; simp only [sub_zero]; ring)
      refine poly_eq_zero_of_eventually (a := 0) ?_
      filter_upwards [nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht) h1]
        with t ht
      exact (mul_eq_zero.mp ht).resolve_left hc
    · have hg' : AnalyticAt ℝ (fun u => g (-u)) 0 :=
        AnalyticAt.comp (g := g) (f := fun u : ℝ => -u) (by simpa using hg) (by fun_prop)
      obtain ⟨h1, -⟩ := branch (τ := 0) hr' hη (M := fun u => -(cm * P.eval (-u)))
        (G := fun u => g (-u)) (by fun_prop) hg'.meromorphicAt (fun u hu => by
          have hu' : -u ∈ Ioo (-η) 0 := ⟨by simp at hu; linarith [hu.2], by
            simp at hu; linarith [hu.1]⟩
          rw [hL (-u) hu', neg_neg]; simp only [sub_zero]; ring)
      have hQ : P.comp (-X) = 0 := by
        refine poly_eq_zero_of_eventually (a := 0) ?_
        filter_upwards [nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht) h1]
          with t ht
        simp only [eval_comp, eval_neg, eval_X]
        have := (mul_eq_zero.mp (neg_eq_zero.mp ht)).resolve_left hc
        exact this
      have := congrArg (fun Q => Q.comp (-X)) hQ
      simpa [comp_assoc] using this
  · -- integer exponent `n ≥ 1`: both sides are polynomials
    have hn : 1 ≤ n := by
      by_contra h0
      push Not at h0
      interval_cases n
      simp at hr0
    have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]; simp
    set Qp : ℝ[X] := C cp * X ^ (n - 1) * P
    set Qm : ℝ[X] := C ((-1) ^ n * cm) * X ^ (n - 1) * P
    have hRp : ∀ t ∈ Ioo 0 η, g t = Qp.eval t := by
      intro t ht
      rw [hR t ht, hcast, Real.rpow_natCast]
      simp [Qp]
    have hLm : ∀ t ∈ Ioo (-η) 0, g t = Qm.eval t := by
      intro t ht
      rw [hL t ht, hcast, Real.rpow_natCast]
      simp only [Qm, eval_mul, eval_C, eval_pow, eval_X, neg_pow t]
      have : ((-1 : ℝ) ^ n) = -(-1) ^ (n - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp [pow_succ]
      rw [this]; ring
    -- `g - Qp` vanishes near `0`
    have hf : AnalyticAt ℝ (fun t => g t - Qp.eval t) 0 := hg.sub (by fun_prop)
    have hz : (fun t => g t - Qp.eval t) =ᶠ[𝓝 0] 0 := by
      rcases hf.eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact h
      · exfalso
        have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t - Qp.eval t ≠ 0 :=
          nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht) h
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 η := Ioo_mem_nhdsGT hη
        obtain ⟨t, h1t, h2t⟩ := (h1.and h2).exists
        exact h1t (by rw [hRp t h2t]; ring)
    have hdiff : Qp - Qm = 0 := by
      refine poly_eq_zero_of_eventually_lt (a := 0) ?_
      have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo (-η) 0 := Ioo_mem_nhdsLT (by linarith)
      filter_upwards [nhdsWithin_le_nhds hz, h2] with t h1 h2
      simp only [Pi.zero_apply] at h1
      rw [eval_sub, ← hLm t h2]
      linarith
    have hfac : Qp - Qm = C (cp - (-1) ^ n * cm) * (X ^ (n - 1) * P) := by
      simp only [Qp, Qm, C_sub]; ring
    rw [hfac] at hdiff
    have hC : C (cp - (-1) ^ n * cm) ≠ 0 := by
      rw [Ne, C_eq_zero]
      intro h
      apply hc
      have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      calc cm = ((-1) ^ n * (-1) ^ n) * cm := by rw [hsq, one_mul]
        _ = (-1) ^ n * ((-1) ^ n * cm) := by ring
        _ = (-1) ^ n * cp := by rw [show (-1) ^ n * cm = cp by linarith]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd h hC
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ X_ne_zero)
      · exact h

end TwoCount

end ConservationLaws
