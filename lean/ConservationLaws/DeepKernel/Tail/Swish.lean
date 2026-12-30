/-
**Swish and SiLU have a regular tail** (Corollary `app-s-cor:list`, proof, "SiLU:
`z/(1+e^{-z}) = z + ∑_{n≥1} (-1)^n z e^{-nz}`, and similarly Swish with `κ = β` if `β > 0`. For
`β < 0` apply the theorem to `z ↦ σ(-z)` with `A = -1` and `κ = |β|`").

With `E = e^{-βz}` and `β > 0`, the finite geometric sum gives the exact identity
`z/(1+E) = z + ∑_{n=1}^N (-1)^n z E^n + E^{N+1} · z (-1)^{N+1}/(1+E)`, which is of the form of
`polyExp_expansions` (`h₀ = 0`, `h₁(e) = (-1)^{N+1}/(1+e)`). The data: `A = 1` (resp. `A = -1`
for the reflected Swish with `β < 0`), `B = 0`, `κ = |β|`, `p = 1`, `a_n = (-1)^n z`,
`b_n = (-1)^n (1 - nκ z)` (as `expTailDeriv`); (T3) from `a_1 = -z ≠ 0 ≠ a_2 = z`.

For `β < 0`, Swish itself has no regular tail at `+∞` (it tends to `0` there, `A = 0`); the
statement is `HasRegularTail (fun z => swish β (-z))`, which is the alternative "`σ(-·)` has a
regular tail" allowed by Theorem `app-s-thm:deep`.
-/
import ConservationLaws.DeepKernel.Tail.PolyExp
import ConservationLaws.Dilation.KnownActivations

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Asymptotics Set Polynomial Finset
open ConservationLaws.Dilation (swish silu swish_eq analyticOnNhd_swish)

/-- `∑_{n=1}^N f(n) = ∑_{i<N} f(i+1)`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- The geometric expansion `1/(1+E) = ∑_{n=0}^N (-E)^n + (-E)^{N+1}/(1+E)`, written as
`1 + ∑_{n=1}^N (-1)^n E^n + E^{N+1} (-1)^{N+1}/(1+E)`. -/
theorem inv_one_add_eq_geom {E : ℝ} (hE : 0 ≤ E) (N : ℕ) :
    1 / (1 + E) = 1 + ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n * E ^ n +
      E ^ (N + 1) * ((-1) ^ (N + 1) / (1 + E)) := by
  have h1 : (1 + E) ≠ 0 := by positivity
  have hg := geom_sum_mul (-E) (N + 1)
  rw [sum_range_succ'] at hg
  rw [sum_Icc_one_eq_sum_range]
  simp only [pow_zero] at hg
  have e : ∑ i ∈ range N, (-E) ^ (i + 1) = ∑ i ∈ range N, (-1 : ℝ) ^ (i + 1) * E ^ (i + 1) :=
    sum_congr rfl fun i _ => neg_pow E (i + 1)
  rw [e, neg_pow] at hg
  field_simp
  linear_combination hg

/-- The coefficients `a_n = s (-1)^n z` of `s · Swish`. -/
noncomputable def swishCoeff (s : ℝ) (n : ℕ) : ℝ[X] := Polynomial.C (s * (-1) ^ n) * X

theorem swishCoeff_ne_zero {s : ℝ} (hs : s ≠ 0) (n : ℕ) : swishCoeff s n ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hs (pow_ne_zero _ (by norm_num)))) X_ne_zero

/-- The exact identity for `s · swish β` with `κ = β`. -/
theorem swish_rep (β s : ℝ) (N : ℕ) (z : ℝ) :
    s * swish β z = s * z + 0 +
      ∑ n ∈ Icc 1 N, (swishCoeff s n).eval z * Real.exp (-β * z) ^ n +
      Real.exp (-β * z) ^ (N + 1) * ((fun _ : ℝ => (0 : ℝ)) (Real.exp (-β * z)) +
        z * (fun e : ℝ => s * (-1) ^ (N + 1) / (1 + e)) (Real.exp (-β * z))) := by
  have hE := (Real.exp_pos (-β * z)).le
  have hg := inv_one_add_eq_geom hE N
  rw [swish_eq, show -(β * z) = -β * z by ring, div_eq_mul_one_div z, hg]
  simp only [swishCoeff, eval_mul, eval_C, eval_X]
  have : ∑ n ∈ Icc 1 N, s * (-1 : ℝ) ^ n * z * Real.exp (-β * z) ^ n =
      s * z * ∑ n ∈ Icc 1 N, (-1 : ℝ) ^ n * Real.exp (-β * z) ^ n := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun n _ => by ring
  rw [this]
  ring

/-- **`s · Swish` with `β > 0` has a regular tail**: `A = s`, `B = 0`, `κ = β`, `p = 1`,
`a_n = s (-1)^n z`, `b_n = s (-1)^n (1 - nβ z)`. -/
theorem tailHyp_swish {β s : ℝ} (hβ : 0 < β) (hs : s ≠ 0) :
    TailHyp (fun z => s * swish β z) s 0 β 1 (fun n z => (swishCoeff s n).eval z)
      (fun n z => (expTailDeriv β (swishCoeff s) n).eval z) := by
  have hexp := fun N => polyExp_expansions (σ := fun z => s * swish β z) (A := s) (B := 0) hβ
    (swishCoeff s) N (h₀ := fun _ => 0) (h₁ := fun e : ℝ => s * (-1) ^ (N + 1) / (1 + e))
    analyticAt_const (by fun_prop (disch := norm_num)) 0 fun z _ => swish_rep β s N z
  refine tailHyp_of_polyExp (swishCoeff s) ?_ hs hβ (fun N => ⟨1, (hexp N).1⟩)
    (fun N => ⟨1, (hexp N).2⟩) ⟨1, 2, le_rfl, by norm_num, by norm_num,
      swishCoeff_ne_zero hs 1, swishCoeff_ne_zero hs 2⟩
  exact contDiff_const.mul (analyticOnNhd_swish β).contDiff

/-- **Swish with `β > 0` has a regular tail** (Corollary `app-s-cor:list`). -/
theorem hasRegularTail_swish {β : ℝ} (hβ : 0 < β) : HasRegularTail (swish β) := by
  have h := tailHyp_swish hβ one_ne_zero
  simp only [one_mul] at h
  exact ⟨_, _, _, _, _, _, h⟩

/-- **SiLU has a regular tail** (Corollary `app-s-cor:list`). -/
theorem hasRegularTail_silu : HasRegularTail silu :=
  hasRegularTail_swish one_pos

/-- **Swish with `β < 0`, reflected, has a regular tail** (Corollary `app-s-cor:list`, "for
`β < 0` apply the theorem to `z ↦ σ(-z)` with `A = -1` and `κ = |β|`"):
`swish β (-z) = -swish (-β) z`. -/
theorem hasRegularTail_swish_neg {β : ℝ} (hβ : β < 0) :
    HasRegularTail fun z => swish β (-z) := by
  have h := tailHyp_swish (neg_pos.mpr hβ) (s := -1) (by norm_num)
  have e : (fun z => (-1) * swish (-β) z) = fun z => swish β (-z) := by
    funext z
    simp only [swish]
    rw [show β * -z = -β * z by ring]
    ring
  rw [e] at h
  exact ⟨_, _, _, _, _, _, h⟩

/-- **Swish with `β ≠ 0`** (Corollary `app-s-cor:list`): Swish or its reflection has a regular
tail, the hypothesis of Theorem `app-s-thm:deep`. -/
theorem hasRegularTail_swish_or {β : ℝ} (hβ : β ≠ 0) :
    HasRegularTail (swish β) ∨ HasRegularTail fun z => swish β (-z) := by
  rcases hβ.lt_or_gt with h | h
  · exact Or.inr (hasRegularTail_swish_neg h)
  · exact Or.inl (hasRegularTail_swish h)

end DeepKernel

end ConservationLaws
