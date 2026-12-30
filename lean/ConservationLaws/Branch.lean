/-
Lemma `app-lem:branch` (`sections/appendix/g-other.tex`): a non-integer power times a meromorphic
function is not meromorphic.

Paper: "Let `τ ∈ ℝ`, let `r` be a real number which is not an integer, and let `M` and `G` be
functions which are meromorphic in a neighbourhood of `τ`. If `(t - τ)^r M(t) = G(t)` for all
`t ∈ (τ, τ + ε)`, then `M = 0` and `G = 0`."

`M = 0` is read as "`M` vanishes on a punctured neighbourhood of `τ`" (a meromorphic function is
determined near `τ` by its values off `τ`). The proof is the paper's: if `M ≠ 0` then
`M(t) = (t - τ)^n g(t)` with `g(τ) ≠ 0`, the same for `G` (which cannot vanish), and
`(t - τ)^{r + n - n'} = g'(t) / g(t)` tends to a nonzero limit as `t → τ⁺`, impossible for an
exponent `r + n - n' ≠ 0`.
-/
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace ConservationLaws

open scoped Topology
open Filter Set

/-- `(t - τ)^s` with `s > 0` does not tend to a nonzero limit as `t → τ⁺`. -/
theorem not_tendsto_rpow_sub_of_pos {τ s c : ℝ} (hs : 0 < s) (hc : c ≠ 0) :
    ¬ Tendsto (fun t => (t - τ) ^ s) (𝓝[>] τ) (𝓝 c) := by
  intro h
  have h0 : Tendsto (fun t => (t - τ) ^ s) (𝓝[>] τ) (𝓝 0) := by
    have hct : ContinuousAt (fun t => (t - τ) ^ s) τ :=
      (Real.continuousAt_rpow_const _ _ (Or.inr hs.le)).comp
        (continuousAt_id.sub continuousAt_const)
    have := hct.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi τ))
    simpa [Real.zero_rpow hs.ne'] using this
  exact hc (tendsto_nhds_unique h h0)

/-- The key step: `(t - τ)^s · g(t) = g'(t)` near `τ⁺` with `g, g'` continuous at `τ`,
`g(τ) ≠ 0`, `g'(τ) ≠ 0` forces `s = 0`. -/
theorem eq_zero_of_rpow_mul_eq {τ s : ℝ} {g g' : ℝ → ℝ} (hg : ContinuousAt g τ)
    (hg' : ContinuousAt g' τ) (hg0 : g τ ≠ 0) (hg0' : g' τ ≠ 0)
    (h : ∀ᶠ t in 𝓝[>] τ, (t - τ) ^ s * g t = g' t) : s = 0 := by
  have key : ∀ {s : ℝ} {g g' : ℝ → ℝ}, ContinuousAt g τ → ContinuousAt g' τ → g τ ≠ 0 →
      g' τ ≠ 0 → (∀ᶠ t in 𝓝[>] τ, (t - τ) ^ s * g t = g' t) → ¬ 0 < s := by
    intro s g g' hg hg' hg0 hg0' h hs
    have hq : Tendsto (fun t => g' t / g t) (𝓝[>] τ) (𝓝 (g' τ / g τ)) :=
      ((hg'.div hg hg0).tendsto).mono_left nhdsWithin_le_nhds
    have hne : ∀ᶠ t in 𝓝[>] τ, g t ≠ 0 :=
      nhdsWithin_le_nhds (hg.eventually_ne hg0)
    refine not_tendsto_rpow_sub_of_pos hs (div_ne_zero hg0' hg0) (hq.congr' ?_)
    filter_upwards [h, hne] with t ht hgt
    rw [← ht, mul_div_cancel_right₀ _ hgt]
  rcases lt_trichotomy s 0 with hn | h0 | hp
  · -- swap the roles of `g` and `g'`
    exfalso
    refine key (s := -s) hg' hg hg0' hg0 ?_ (neg_pos.mpr hn)
    have hpos : ∀ᶠ t in 𝓝[>] τ, 0 < t - τ :=
      eventually_nhdsWithin_of_forall fun t ht => sub_pos.mpr ht
    filter_upwards [h, hpos] with t ht htp
    rw [← ht, ← mul_assoc, ← Real.rpow_add htp, neg_add_cancel, Real.rpow_zero, one_mul]
  · exact h0
  · exact absurd hp (key hg hg' hg0 hg0' h)

/-- **Lemma `app-lem:branch`.** Let `r` be a real number which is not an integer and let `M`,
`G` be meromorphic at `τ`. If `(t - τ)^r M(t) = G(t)` for all `t ∈ (τ, τ + ε)`, then `M` and `G`
vanish on a punctured neighbourhood of `τ`. -/
theorem branch {τ r ε : ℝ} (hr : ∀ n : ℤ, r ≠ n) (hε : 0 < ε) {M G : ℝ → ℝ}
    (hM : MeromorphicAt M τ) (hG : MeromorphicAt G τ)
    (h : ∀ t ∈ Ioo τ (τ + ε), (t - τ) ^ r * M t = G t) :
    (∀ᶠ t in 𝓝[≠] τ, M t = 0) ∧ (∀ᶠ t in 𝓝[≠] τ, G t = 0) := by
  have hI : ∀ᶠ t in 𝓝[>] τ, (t - τ) ^ r * M t = G t := by
    have : Ioo τ (τ + ε) ∈ 𝓝[>] τ := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [this] with t ht using h t ht
  have hpos : ∀ᶠ t in 𝓝[>] τ, 0 < t - τ :=
    eventually_nhdsWithin_of_forall fun t ht => sub_pos.mpr ht
  have hGT : ∀ {f : ℝ → ℝ}, (∀ᶠ t in 𝓝[≠] τ, f t = 0) → ∀ᶠ t in 𝓝[>] τ, f t = 0 :=
    fun hf => nhdsWithin_mono _ (fun t ht => ne_of_gt ht) hf
  by_cases hMz : ∀ᶠ t in 𝓝[≠] τ, M t = 0
  · refine ⟨hMz, ?_⟩
    -- `G` vanishes to the right of `τ`, hence its order is `⊤`
    by_contra hGz
    rw [← meromorphicOrderAt_eq_top_iff] at hGz
    obtain ⟨g', hg'a, hg'0, hg'eq⟩ := (meromorphicOrderAt_ne_top_iff hG).mp hGz
    have hne : ∀ᶠ t in 𝓝[>] τ, g' t ≠ 0 :=
      nhdsWithin_le_nhds (hg'a.continuousAt.eventually_ne hg'0)
    have hg'eq' : ∀ᶠ t in 𝓝[>] τ, G t = (t - τ) ^ (meromorphicOrderAt G τ).untop₀ • g' t :=
      nhdsWithin_mono _ (fun t ht => ne_of_gt ht) hg'eq
    have : ∀ᶠ t in 𝓝[>] τ, False := by
      filter_upwards [hI, hGT hMz, hg'eq', hne, hpos] with t h1 h2 h3 h4 h5
      rw [h2, mul_zero, h3, smul_eq_mul] at h1
      exact mul_ne_zero (zpow_ne_zero _ h5.ne') h4 h1.symm
    exact (this.exists (f := 𝓝[>] τ)).elim fun _ h => h
  · exfalso
    have hMo : meromorphicOrderAt M τ ≠ ⊤ := by rwa [Ne, meromorphicOrderAt_eq_top_iff]
    obtain ⟨g, hga, hg0, hgeq⟩ := (meromorphicOrderAt_ne_top_iff hM).mp hMo
    have hgeq' : ∀ᶠ t in 𝓝[>] τ, M t = (t - τ) ^ (meromorphicOrderAt M τ).untop₀ • g t :=
      nhdsWithin_mono _ (fun t ht => ne_of_gt ht) hgeq
    have hne : ∀ᶠ t in 𝓝[>] τ, g t ≠ 0 :=
      nhdsWithin_le_nhds (hga.continuousAt.eventually_ne hg0)
    by_cases hGz : ∀ᶠ t in 𝓝[≠] τ, G t = 0
    · have : ∀ᶠ t in 𝓝[>] τ, False := by
        filter_upwards [hI, hGT hGz, hgeq', hne, hpos] with t h1 h2 h3 h4 h5
        rw [h2, h3, smul_eq_mul] at h1
        exact mul_ne_zero (Real.rpow_pos_of_pos h5 r).ne'
          (mul_ne_zero (zpow_ne_zero _ h5.ne') h4) h1
      exact (this.exists (f := 𝓝[>] τ)).elim fun _ h => h
    · have hGo : meromorphicOrderAt G τ ≠ ⊤ := by rwa [Ne, meromorphicOrderAt_eq_top_iff]
      obtain ⟨g', hg'a, hg'0, hg'eq⟩ := (meromorphicOrderAt_ne_top_iff hG).mp hGo
      have hg'eq' : ∀ᶠ t in 𝓝[>] τ, G t = (t - τ) ^ (meromorphicOrderAt G τ).untop₀ • g' t :=
        nhdsWithin_mono _ (fun t ht => ne_of_gt ht) hg'eq
      set n := (meromorphicOrderAt M τ).untop₀
      set n' := (meromorphicOrderAt G τ).untop₀
      have hs := eq_zero_of_rpow_mul_eq (s := r + n - n') hga.continuousAt hg'a.continuousAt
        hg0 hg'0 (by
          filter_upwards [hI, hgeq', hg'eq', hpos] with t h1 h2 h3 h5
          rw [h2, h3, smul_eq_mul, smul_eq_mul, ← Real.rpow_intCast, ← Real.rpow_intCast,
            ← mul_assoc, ← Real.rpow_add h5] at h1
          rw [Real.rpow_sub h5, div_mul_eq_mul_div, h1,
            mul_div_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos h5 _).ne'])
      exact hr (n' - n) (by push_cast; linarith)

end ConservationLaws
