/-
The activations covered by Theorem `app-thm:two-count`.
Paper: the sentence after Theorem `app-thm:two-count` (sections/appendix/g-other.tex): "This
covers ReLU, leaky ReLU, the absolute value, the rectified powers `max(0, z)^n`, and the
non-integer powers."

Each of these is a power about `0` (`Appendix.ExamplesH`) and non-polynomial in the sense of the
theorem (`TwoCount.ClassPNonPoly`); for leaky ReLU this needs the slope `α ≠ 1` (for `α = 1` it is
the identity). Theorem `app-thm:two-count` is written out for ReLU (`two_count_relu`).
-/
import ConservationLaws.Appendix.ExamplesH
import ConservationLaws.TwoCount.MultiMain

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace TwoCountInstances

open scoped Classical Gradient Topology
open Set ConservationLaws.TwoCount ConservationLaws.Appendix.ExamplesH

/-- ReLU: `c₊ = 1`, `c₋ = 0`, `r = 1`. -/
theorem classPNonPoly_relu : ClassPNonPoly 1 0 1 :=
  Or.inr ⟨1, by norm_num, by norm_num⟩

/-- Leaky ReLU with slope `α ≠ 1`: `c₊ = 1`, `c₋ = -α`, `r = 1`. -/
theorem classPNonPoly_leakyRelu {α : ℝ} (hα : α ≠ 1) : ClassPNonPoly 1 (-α) 1 :=
  Or.inr ⟨1, by norm_num, by intro h; exact hα (by linarith)⟩

/-- The absolute value: `c₊ = c₋ = 1`, `r = 1`. -/
theorem classPNonPoly_abs : ClassPNonPoly 1 1 1 :=
  Or.inr ⟨1, by norm_num, by norm_num⟩

/-- The rectified power `max(0, z)^n`: `c₊ = 1`, `c₋ = 0`, `r = n`. -/
theorem classPNonPoly_rectPow (n : ℕ) : ClassPNonPoly 1 0 n :=
  Or.inr ⟨n, rfl, by rw [mul_one]; exact (pow_ne_zero n (by norm_num)).symm⟩

/-- A power about a point of non-integer degree, `(c₊, c₋) ≠ (0, 0)`; in particular `|z|^r`
(`c₊ = c₋ = 1`) and `sign(z) |z|^r` (`c₊ = 1`, `c₋ = -1`). -/
theorem classPNonPoly_nonInteger {cp cm r : ℝ} (hr : ∀ n : ℤ, r ≠ n) (hc : cp ≠ 0 ∨ cm ≠ 0) :
    ClassPNonPoly cp cm r :=
  Or.inl ⟨hr, hc⟩

/-- **The activations named after Theorem `app-thm:two-count`** are non-polynomial functions
of class (P): each is `powerAbout c₊ c₋ 0 r` with `r > 0` and `ClassPNonPoly c₊ c₋ r`.
ReLU, leaky ReLU with slope `α ≠ 1`, `|z|`, `max(0, z)^n` with `n ≥ 1`, and `|z|^r`,
`sign(z) |z|^r` with `r > 0` not an integer. -/
theorem two_count_covers :
    (relu = powerAbout 1 0 0 1 ∧ ClassPNonPoly 1 0 1) ∧
    (∀ α : ℝ, α ≠ 1 → leakyRelu α = powerAbout 1 (-α) 0 1 ∧ ClassPNonPoly 1 (-α) 1) ∧
    ((fun z : ℝ => |z|) = powerAbout 1 1 0 1 ∧ ClassPNonPoly 1 1 1) ∧
    (∀ n : ℕ, n ≠ 0 → rectPow n = powerAbout 1 0 0 n ∧ ClassPNonPoly 1 0 n) ∧
    (∀ r : ℝ, 0 < r → (∀ n : ℤ, r ≠ n) →
      (absPow r = powerAbout 1 1 0 r ∧ ClassPNonPoly 1 1 r) ∧
      (signPow r = powerAbout 1 (-1) 0 r ∧ ClassPNonPoly 1 (-1) r)) :=
  ⟨⟨relu_eq, classPNonPoly_relu⟩, fun α hα => ⟨leakyRelu_eq α, classPNonPoly_leakyRelu hα⟩,
    ⟨abs_eq_powerAbout, classPNonPoly_abs⟩,
    fun n hn => ⟨rectPow_eq hn, classPNonPoly_rectPow n⟩,
    fun r hr hi => ⟨⟨absPow_eq r, classPNonPoly_nonInteger hi (Or.inl one_ne_zero)⟩,
      ⟨signPow_eq hr, classPNonPoly_nonInteger hi (Or.inl one_ne_zero)⟩⟩⟩

variable {d : Fin 3 → ℕ} {wb : Prop}

/-- **Theorem `app-thm:two-count` for ReLU.** Two-layer ReLU network `(d_0, m, d_2)` (the kink
of ReLU is `0`), with biases and any `d_0 ≥ 1`, or without biases and `d_0 ≥ 2`. Let `U` be
the set of parameters with all `a_k ≠ 0`, all `w_k ≠ 0` and the affine functions
`⟨w_k, x⟩ + b_k` pairwise non-proportional. Then `U` is open and dense,
`N(θ) = span {ζ_1(θ), …, ζ_m(θ)}` on `U`, the `m` functions `Λ_k = ½(‖w_k‖² + b_k²) - ½‖a_k‖²`
are conservation laws on `ℝ^D` with linearly independent gradients at every point of `U`, and
every conservation law on an open subset of `U` is locally a `C¹` function of
`Λ_1, …, Λ_m`. -/
theorem two_count_relu (hd : ∀ ℓ, 0 < d ℓ) (hcase : wb ∨ 2 ≤ d 0) :
    let U := {θ : (layered d wb).Param | TwoCountGoodMulti 0 θ}
    IsOpen U ∧ Dense U ∧
      (∀ θ ∈ U, ((layered d wb).family relu {0}).kernel θ = layered.zetaSpan 1 0 1 θ) ∧
      (∀ v : (layered d wb).Hidden,
        ((layered d wb).family relu {0}).IsLaw Set.univ (Graph.Lambda 1 0 1 v.1)) ∧
      (∀ θ ∈ U, LinearIndependent ℝ
        fun v : (layered d wb).Hidden => ∇ (Graph.Lambda 1 0 1 v.1) θ) ∧
      ∀ U' ⊆ U, ∀ H : (layered d wb).Param → ℝ,
        ((layered d wb).family relu {0}).IsLaw U' H →
        ∀ θ₀ ∈ U', ∃ N ∈ 𝓝 θ₀, ∃ W : Set ((layered d wb).Hidden → ℝ), IsOpen W ∧
          ∃ Ψ : ((layered d wb).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
            ∀ θ ∈ N, (fun v : (layered d wb).Hidden => Graph.Lambda 1 0 1 v.1 θ) ∈ W ∧
              H θ = Ψ fun v : (layered d wb).Hidden => Graph.Lambda 1 0 1 v.1 θ := by
  have h := two_count_multi (cp := 1) (cm := 0) (z0 := 0) hd one_pos classPNonPoly_relu
    (hcase.imp id fun h => ⟨rfl, h⟩)
  rw [← relu_eq, neg_zero] at h
  exact h

end TwoCountInstances

end Appendix

end ConservationLaws
