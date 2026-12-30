/-
**Step 1 of the auxiliary assertion** of the chain lemma (Section `an-rad`, lemma "Each scalar
chain for this `M` has full generic Lie rank", proof, paragraph "For the auxiliary assertion":
"Repeated commutation with `∂_t + S₀` shows `c₊ = 0`"; blueprint `paths`,
B4, Step 1), in logarithmic coordinates.

Let `φ` be `C²` near a point of `ℝ^{N+1}` and let the chain fields `G₀ = chainField (N+1) 0`
(the `∂_Y`-component, which carries the factor `λ = exp(m s₀)`) and `G₁` act on `φ` by
constants: `dφ(G₀) = C₀`, `dφ(G₁) = C₁` near the point. Then `C₀ = 0` (`stepOne`).

Proof. With `G₀ = λ · liftF S₀`, `G₁ = H0f + liftF S₁` (`Paths/TailField.lean`) and
`A_j = ad(S₁)^j S₀` (`adS`): `dφ(liftF A_j) = C₀ fall_j(-m) e^{(-m-2j) s₀}` (`stepOne_values`,
by `[G₁, liftF A] = liftF [S₁, A]` and `dφ([X, Y]) = X(dφ Y) - Y(dφ X)`). At a fixed tail point
the `N + 1` vectors `A_j(q)` in `ℝ^N` are linearly dependent, which gives a vanishing nontrivial
combination of the exponentials `e^{(-m-2j)s₀}`; these are independent
(`Real.eq_zero_of_sum_mul_rpow_eq_zero`) and `fall_j(-m) ≠ 0` for `m ≥ 1`.
-/
import ConservationLaws.Paths.TailField
import ConservationLaws.Paths.Diagonal
import ConservationLaws.ForMathlib.RpowIndep

namespace ConservationLaws

namespace Paths

open Mobius VectorField Filter Topology Module
open scoped ContDiff

variable {m : ℕ} {a b c d : ℝ}

variable (m a b c d) in
/-- The fields `A_j = ad(S₁)^j S₀` on the tail. -/
noncomputable def adS (N j : ℕ) : (Fin N → ℝ) → (Fin N → ℝ) :=
  (lieBracket ℝ (Sf m a b c d N 1))^[j] (Sf m a b c d N 0)

theorem contDiff_adS (N j : ℕ) : ContDiff ℝ ∞ (adS m a b c d N j) := by
  induction j with
  | zero => exact contDiff_Sf N 0
  | succ j ih =>
    rw [adS, Function.iterate_succ_apply']
    exact (contDiff_Sf N 1).lieBracket_vectorField ih (by simp)

theorem adS_succ (N j : ℕ) :
    adS m a b c d N (j + 1) = lieBracket ℝ (Sf m a b c d N 1) (adS m a b c d N j) := by
  rw [adS, Function.iterate_succ_apply']; rfl

theorem fall_succ (j : ℕ) (ν : ℝ) : fall (j + 1) ν = fall j ν * (ν - 2 * j) := by
  simp [fall, Finset.prod_range_succ]

theorem fall_neg_ne_zero (hm : 1 ≤ m) (j : ℕ) : fall j (-(m : ℝ)) ≠ 0 := by
  rw [fall, Finset.prod_ne_zero_iff]
  intro l _
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : (0 : ℝ) ≤ l := by positivity
  linarith

/-- The derivative of `s ↦ C e^{ν s₀}`. -/
theorem hasFDerivAt_exp_coord_zero {N : ℕ} (C ν : ℝ) (x : Fin (N + 1) → ℝ) :
    HasFDerivAt (fun y : Fin (N + 1) → ℝ => C * Real.exp (ν * y 0))
      (C • (Real.exp (ν * x 0) • (ν • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (N + 1) => ℝ) 0))) x :=
  (((hasFDerivAt_apply 0 x).const_smul ν).exp).const_mul C

/-- **The values of `dφ` on the lifted words `A_j`.** -/
theorem stepOne_values {N : ℕ} {φ : (Fin (N + 1) → ℝ) → ℝ}
    {x₀ : Fin (N + 1) → ℝ} {C0 C1 : ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 φ x
      ∧ fderiv ℝ φ x (chainField m a b c d (N + 1) 0 x) = C0
      ∧ fderiv ℝ φ x (chainField m a b c d (N + 1) 1 x) = C1) (j : ℕ) :
    ∀ᶠ x in 𝓝 x₀, fderiv ℝ φ x (liftF (adS m a b c d N j) x)
      = C0 * fall j (-(m : ℝ)) * Real.exp ((-(m : ℝ) - 2 * j) * x 0) := by
  induction j with
  | zero =>
    filter_upwards [h] with x hx
    have e := hx.2.1
    rw [chainField_succ_zero, map_smul, smul_eq_mul] at e
    have hpos : Real.exp (m * x 0) ≠ 0 := (Real.exp_pos _).ne'
    simp only [adS, Function.iterate_zero, id, fall, Finset.range_zero, Finset.prod_empty,
      mul_one, CharP.cast_eq_zero, mul_zero, sub_zero]
    rw [show -(m : ℝ) * x 0 = -(m * x 0) by ring, Real.exp_neg, ← e]
    field_simp
  | succ j ih =>
    filter_upwards [h.eventually_nhds, ih.eventually_nhds, h] with x hx ihx hx0
    have hS1 : Differentiable ℝ (Sf m a b c d N 1) :=
      (contDiff_Sf N 1).differentiable (by simp)
    have hA : Differentiable ℝ (adS m a b c d N j) :=
      (contDiff_adS N j).differentiable (by simp)
    have hbr : liftF (adS m a b c d N (j + 1))
        = lieBracket ℝ (chainField m a b c d (N + 1) 1) (liftF (adS m a b c d N j)) := by
      rw [chainField_succ_one, lieBracket_G1_liftF hS1 hA, adS_succ]
    have hV : DifferentiableAt ℝ (chainField m a b c d (N + 1) 1) x :=
      (contDiff_chainField (N + 1) 1).differentiable (by simp) x
    have hW : DifferentiableAt ℝ (liftF (adS m a b c d N j)) x :=
      ((contDiff_liftF (contDiff_adS N j)).differentiable (by simp)) x
    rw [hbr, fderiv_apply_lieBracket hx0.1 (by simp) hV hW]
    set ν : ℝ := -(m : ℝ) - 2 * j with hν
    have e1 : (fun y => fderiv ℝ φ y (liftF (adS m a b c d N j) y))
        =ᶠ[𝓝 x] fun y => (C0 * fall j (-(m : ℝ))) * Real.exp (ν * y 0) := ihx
    have e2 : (fun y => fderiv ℝ φ y (chainField m a b c d (N + 1) 1 y))
        =ᶠ[𝓝 x] fun _ => C1 := by
      filter_upwards [hx] with y hy
      exact hy.2.2
    rw [e1.fderiv_eq, e2.fderiv_eq, (hasFDerivAt_exp_coord_zero _ ν x).fderiv]
    have h0 : chainField m a b c d (N + 1) 1 x 0 = Real.exp (-2 * x 0) := by
      simp [chainField, H]
    simp [h0, fall_succ]
    have e3 : Real.exp (ν * x 0) * Real.exp (-2 * x 0)
        = Real.exp ((-(m : ℝ) - 2 * ((j : ℝ) + 1)) * x 0) := by
      rw [← Real.exp_add]; congr 1; rw [hν]; ring
    rw [show -(2 * x 0) = -2 * x 0 by ring, show Real.exp (ν * x 0) * (ν * Real.exp (-2 * x 0))
      = ν * (Real.exp (ν * x 0) * Real.exp (-2 * x 0)) by ring, e3, hν]
    ring

/-- **Step 1**: if `dφ(G₀) = C₀` and `dφ(G₁) = C₁` near a point, then `C₀ = 0`. -/
theorem stepOne (hm : 1 ≤ m) {N : ℕ} {φ : (Fin (N + 1) → ℝ) → ℝ} {x₀ : Fin (N + 1) → ℝ}
    {C0 C1 : ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 φ x
      ∧ fderiv ℝ φ x (chainField m a b c d (N + 1) 0 x) = C0
      ∧ fderiv ℝ φ x (chainField m a b c d (N + 1) 1 x) = C1) :
    C0 = 0 := by
  classical
  set q₀ := Fin.tail x₀ with hq₀
  -- `N + 1` vectors in `ℝ^N` are dependent
  have hdep : ¬ LinearIndependent ℝ fun j : Fin (N + 1) => adS m a b c d N j q₀ := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  -- all value identities near `x₀`
  have hall : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin (N + 1),
      fderiv ℝ φ x (liftF (adS m a b c d N j) x)
        = C0 * fall j (-(m : ℝ)) * Real.exp ((-(m : ℝ) - 2 * (j : ℕ)) * x 0) :=
    eventually_all.mpr fun j => stepOne_values h j
  -- along the line `t ↦ (t, q₀)`
  have hcurve : Continuous fun t : ℝ => (Fin.cons t q₀ : Fin (N + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_id
    · simpa using continuous_const
  have hx₀ : (Fin.cons (x₀ 0) q₀ : Fin (N + 1) → ℝ) = x₀ := Fin.cons_self_tail x₀
  have hline : ∀ᶠ t in 𝓝 (x₀ 0), ∀ j : Fin (N + 1),
      fderiv ℝ φ (Fin.cons t q₀) (liftF (adS m a b c d N j) (Fin.cons t q₀))
        = C0 * fall j (-(m : ℝ)) * Real.exp ((-(m : ℝ) - 2 * (j : ℕ)) * t) := by
    have := hcurve.continuousAt (x := x₀ 0)
    rw [ContinuousAt, hx₀] at this
    filter_upwards [this.eventually hall] with t ht j
    simpa using ht j
  have hsum : ∀ᶠ t in 𝓝 (x₀ 0), ∑ j : Fin (N + 1),
      (g j * C0 * fall j (-(m : ℝ))) * Real.exp ((-(m : ℝ) - 2 * (j : ℕ)) * t) = 0 := by
    filter_upwards [hline] with t ht
    have e0 : ∑ j : Fin (N + 1), g j • liftF (adS m a b c d N j) (Fin.cons t q₀)
        = consZero N (∑ j : Fin (N + 1), g j • adS m a b c d N j q₀) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, liftF_apply, Fin.tail_cons]
    have e1 := congrArg (fderiv ℝ φ (Fin.cons t q₀)) e0
    rw [hg, map_zero, map_zero, map_sum] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ht j, smul_eq_mul]
    ring
  -- independence of the exponentials
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hsum
  set t₀ := x₀ 0
  have hcoef := Real.eq_zero_of_sum_mul_rpow_eq_zero (Finset.univ : Finset (Fin (N + 1)))
    (fun j => -(m : ℝ) - 2 * (j : ℕ)) (fun j => g j * C0 * fall j (-(m : ℝ)))
    (by
      intro i _ j _ hij
      simp only at hij
      exact Fin.ext (by exact_mod_cast (show ((i : ℕ) : ℝ) = (j : ℕ) by linarith)))
    (U := Set.Ioo (Real.exp (t₀ - ε)) (Real.exp (t₀ + ε))) isOpen_Ioo
    (fun u hu => lt_trans (Real.exp_pos _) hu.1)
    ⟨Real.exp t₀, Real.exp_lt_exp.mpr (by linarith), Real.exp_lt_exp.mpr (by linarith)⟩
    (by
      intro u hu
      have hu0 : 0 < u := lt_trans (Real.exp_pos _) hu.1
      have hlog : dist (Real.log u) t₀ < ε := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · have := Real.log_lt_log (Real.exp_pos _) hu.1
          rw [Real.log_exp] at this; linarith
        · have := Real.log_lt_log hu0 hu.2
          rw [Real.log_exp] at this; linarith
      have := hball hlog
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.rpow_def_of_pos hu0, mul_comm (Real.log u)])
    j₀ (Finset.mem_univ _)
  have h1 : g j₀ * fall j₀ (-(m : ℝ)) ≠ 0 := mul_ne_zero hj₀ (fall_neg_ne_zero hm _)
  have : (g j₀ * fall j₀ (-(m : ℝ))) * C0 = 0 := by rw [← hcoef]; ring
  exact (mul_eq_zero.mp this).resolve_left h1

end Paths

end ConservationLaws
