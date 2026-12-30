/-
**ELU and the resonance condition** (Corollary `app-s-cor:twolist`, sections/appendix/c-no-laws.tex).

ELU with parameter `α`: `elu α z = z` for `z ≥ 0` and `α (e^z − 1)` for `z < 0` (the paper takes
`α = 1`). It belongs to the class `𝒜` of `app-s-thm:two`: analytic off `0` (`analyticAt_elu`);
for `α ≠ 0` it is not a polynomial on `(−∞, 0)` (`not_polyOn_Iio_elu`) and it is not resonant
with biases, in the form `NotResonantFor True` used by `TwoLayer.kernel_eq_bot`
(`notResonantFor_elu`). For `α = 0` ELU is ReLU, which is resonant (`z σ' = σ`), so `α ≠ 0` is
needed.

The proof is the paper's: on the negative half-line `A σ + (B z + Γ) σ' = q` reads
`e^z α (A + Γ + B z) = q(z) + α A`, so `B = 0`, `Γ = −A`, `q = −α A`
(`Polynomial.eq_zero_of_exp_mul_eval_eq_eval`); on the positive half-line it reads
`A z − A = −α A`, so `A = 0`.

Also `Real.exp` is not resonant (`notResonantFor_exp`), by the same lemma.
-/
import ConservationLaws.TwoLayer.Kernel
import ConservationLaws.ForMathlib.ExpPolyHalfLine

namespace ConservationLaws

namespace TwoLayer

open scoped Topology
open Polynomial Set Filter

/-- **ELU** with parameter `α`: `z` for `z ≥ 0`, `α (e^z − 1)` for `z < 0`. -/
noncomputable def elu (α : ℝ) (z : ℝ) : ℝ := if 0 ≤ z then z else α * (Real.exp z - 1)

theorem elu_eventuallyEq_pos (α : ℝ) {z : ℝ} (hz : 0 < z) : elu α =ᶠ[𝓝 z] id := by
  filter_upwards [Ioi_mem_nhds hz] with y hy
  simp [elu, (mem_Ioi.mp hy).le]

theorem elu_eventuallyEq_neg (α : ℝ) {z : ℝ} (hz : z < 0) :
    elu α =ᶠ[𝓝 z] fun y => α * (Real.exp y - 1) := by
  filter_upwards [Iio_mem_nhds hz] with y hy
  simp [elu, not_le.mpr (mem_Iio.mp hy)]

theorem elu_of_neg (α : ℝ) {z : ℝ} (hz : z < 0) : elu α z = α * (Real.exp z - 1) := by
  simp [elu, not_le.mpr hz]

theorem elu_of_pos (α : ℝ) {z : ℝ} (hz : 0 < z) : elu α z = z := by
  simp [elu, hz.le]

theorem continuous_elu (α : ℝ) : Continuous (elu α) := by
  refine Continuous.if_le continuous_id (by fun_prop) continuous_const continuous_id ?_
  intro z hz
  simp [← hz]

/-- ELU is real-analytic off `0`. -/
theorem analyticAt_elu (α : ℝ) {z : ℝ} (hz : z ≠ 0) : AnalyticAt ℝ (elu α) z := by
  rcases hz.lt_or_gt with h | h
  · have ha : AnalyticAt ℝ (fun y => α * (Real.exp y - 1)) z := by fun_prop
    exact ha.congr (elu_eventuallyEq_neg α h).symm
  · exact analyticAt_id.congr (elu_eventuallyEq_pos α h).symm

theorem deriv_elu_of_neg (α : ℝ) {z : ℝ} (hz : z < 0) :
    deriv (elu α) z = α * Real.exp z := by
  rw [(elu_eventuallyEq_neg α hz).deriv_eq]
  have : HasDerivAt (fun y => α * (Real.exp y - 1)) (α * Real.exp z) z := by
    simpa using ((Real.hasDerivAt_exp z).sub_const 1).const_mul α
  exact this.deriv

theorem deriv_elu_of_pos (α : ℝ) {z : ℝ} (hz : 0 < z) : deriv (elu α) z = 1 := by
  rw [(elu_eventuallyEq_pos α hz).deriv_eq, deriv_id]

/-- For `α ≠ 0`, ELU is not a polynomial on `(−∞, 0)`. -/
theorem not_polyOn_Iio_elu {α : ℝ} (hα : α ≠ 0) : ¬ PolyOn (elu α) (Iio 0) := by
  rintro ⟨p, hp⟩
  have h := (Polynomial.eq_zero_of_exp_mul_eval_eq_eval (L := C α) (Q := p + C α) (a := 0)
    fun z hz => by
      rw [eval_C, eval_add, eval_C, ← hp z hz, elu_of_neg α hz]
      ring).1
  exact hα (C_eq_zero.mp h)

/-- **Corollary `app-s-cor:twolist`, ELU** (the resonance computation of the paper's proof): for
`α ≠ 0`, ELU is not resonant with biases (hence not resonant). -/
theorem notResonantFor_elu {α : ℝ} (hα : α ≠ 0) (wb : Prop) : NotResonantFor wb (elu α) := by
  intro A B Γ q _ hq
  -- negative half-line
  obtain ⟨hL, hQ⟩ := Polynomial.eq_zero_of_exp_mul_eval_eq_eval
    (L := C (α * (A + Γ)) + C (α * B) * X) (Q := q + C (α * A)) (a := 0) fun z hz => by
      have h := hq z hz.ne
      rw [elu_of_neg α hz, deriv_elu_of_neg α hz] at h
      simp only [eval_add, eval_C, eval_mul, eval_X, ← h]
      ring
  have h0 := congrArg (eval 0) hL
  have h1 := congrArg (eval 1) hL
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_zero] at h0 h1
  have hAΓ : A + Γ = 0 := (mul_eq_zero.mp (by linarith : α * (A + Γ) = 0)).resolve_left hα
  have hB : B = 0 := (mul_eq_zero.mp (by linarith : α * B = 0)).resolve_left hα
  have hq' : ∀ z, q.eval z = -(α * A) := fun z => by
    have := congrArg (eval z) hQ
    simp only [eval_add, eval_C, eval_zero] at this
    linarith
  -- positive half-line
  have e1 := hq 1 one_ne_zero
  have e2 := hq 2 two_ne_zero
  rw [elu_of_pos α one_pos, deriv_elu_of_pos α one_pos, hq'] at e1
  rw [elu_of_pos α two_pos, deriv_elu_of_pos α two_pos, hq'] at e2
  have hA : A = 0 := by linarith
  refine ⟨hA, hB, by linarith⟩

/-- `e^z` is not resonant (without biases): `A e^z + B z e^z = q(z)` forces `A = B = 0`. -/
theorem notResonantFor_exp : NotResonantFor False Real.exp := by
  intro A B Γ q hΓ hq
  have hΓ : Γ = 0 := hΓ.resolve_left id
  subst hΓ
  obtain ⟨hL, -⟩ := Polynomial.eq_zero_of_exp_mul_eval_eq_eval
    (L := C A + C B * X) (Q := q) (a := 0) fun z hz => by
      have h := hq z hz.ne
      rw [Real.deriv_exp] at h
      simp only [eval_add, eval_C, eval_mul, eval_X, ← h]
      ring
  have h0 := congrArg (eval 0) hL
  have h1 := congrArg (eval 1) hL
  simp only [eval_add, eval_C, eval_mul, eval_X, eval_zero] at h0 h1
  exact ⟨by linarith, by linarith, rfl⟩

theorem not_polyOn_Iio_exp : ¬ PolyOn Real.exp (Iio 0) := by
  rintro ⟨p, hp⟩
  have h := (Polynomial.eq_zero_of_exp_mul_eval_eq_eval (L := 1) (Q := p) (a := 0)
    fun z hz => by rw [eval_one, mul_one, hp z hz]).1
  exact one_ne_zero h

end TwoLayer

end ConservationLaws
