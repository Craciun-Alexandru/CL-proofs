/-
Linear independence of real powers on an open subset of `(0, ∞)`.

If `∑ i ∈ s, c i * t ^ e i = 0` for all `t` in a nonempty open set `U ⊆ (0, ∞)` and the
exponents `e i` (`i ∈ s`) are distinct real numbers, then all `c i` vanish.

Used in Section `an-rad` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
proof of the chain lemma, auxiliary assertion: "the derivatives of `t^{-p}` are independent"
(see blueprint `paths`, Part B4, Step 1). The statement is general and independent of
the project.

Proof: divide by `t ^ e i₀`, differentiate (the derivative of a function vanishing on an open
set vanishes there), and use induction on `s`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Filter Topology

namespace Real

/-- **Distinct real powers are linearly independent on a nonempty open subset of `(0, ∞)`.** -/
theorem eq_zero_of_sum_mul_rpow_eq_zero {ι : Type*} (s : Finset ι) (e c : ι → ℝ)
    (he : Set.InjOn e s) {U : Set ℝ} (hU : IsOpen U) (hU0 : U ⊆ Ioi 0) (hne : U.Nonempty)
    (h : ∀ t ∈ U, ∑ i ∈ s, c i * t ^ e i = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing e c with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have heS : Set.InjOn e s := he.mono (by simp)
    -- the divided function and its derivative
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => ∑ i ∈ s, c i * t ^ (e i - e i₀) + c i₀ :=
      ⟨_, rfl⟩
    have hg0 : ∀ t ∈ U, g t = 0 := by
      intro t ht
      have htp : 0 < t := hU0 ht
      have hpos : 0 < t ^ e i₀ := rpow_pos_of_pos htp _
      have := h t ht
      rw [Finset.sum_insert hi₀] at this
      have e1 : g t * t ^ e i₀ = c i₀ * t ^ e i₀ + ∑ i ∈ s, c i * t ^ e i := by
        subst hg
        show (∑ i ∈ s, c i * t ^ (e i - e i₀) + c i₀) * t ^ e i₀ = _
        rw [add_mul, Finset.sum_mul, add_comm]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
        rw [mul_assoc, ← rpow_add htp, sub_add_cancel]
      have : g t * t ^ e i₀ = 0 := by rw [e1, this]
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd h1 hpos.ne'
    have hderiv : ∀ t ∈ U,
        ∑ i ∈ s, (c i * (e i - e i₀)) * t ^ (e i - e i₀ - 1) = 0 := by
      intro t ht
      have htp : 0 < t := hU0 ht
      have hd : HasDerivAt g (∑ i ∈ s, c i * ((e i - e i₀) * t ^ (e i - e i₀ - 1))) t := by
        have : HasDerivAt (fun t => ∑ i ∈ s, c i * t ^ (e i - e i₀))
            (∑ i ∈ s, c i * ((e i - e i₀) * t ^ (e i - e i₀ - 1))) t := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          exact (hasDerivAt_rpow_const (Or.inl htp.ne')).const_mul (c i)
        rw [hg]
        exact this.add_const (c i₀)
      have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds ht) fun y hy => hg0 y hy
      have h0 : HasDerivAt g 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      have := hd.unique h0
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hinj' : Set.InjOn (fun i => e i - e i₀ - 1) s := by
      intro i hi j hj hij
      exact heS hi hj (by simpa using hij)
    have hs := ih (fun i => e i - e i₀ - 1) (fun i => c i * (e i - e i₀)) hinj' hderiv
    have hcs : ∀ i ∈ s, c i = 0 := by
      intro i hi
      have hne' : e i ≠ e i₀ := by
        intro heq
        have : i = i₀ := he (by simp [hi]) (by simp) heq
        exact hi₀ (this ▸ hi)
      have := hs i hi
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne')
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · obtain ⟨t, ht⟩ := hne
      have := h t ht
      rw [Finset.sum_insert hi₀, Finset.sum_eq_zero (fun j hj => by rw [hcs j hj, zero_mul]),
        add_zero] at this
      exact (mul_eq_zero.mp this).resolve_right (rpow_pos_of_pos (hU0 ht) _).ne'
    · exact hcs i hi

end Real
