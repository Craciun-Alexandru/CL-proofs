/-
**The moving-pole step on a line of rows: the pigeonhole** (Section `an-rad`, paragraph
"Paths", the "two-predecessor moving-pole argument"; blueprint `paths`,
Part C, item C2 (ii)).

Let `u, a` be real-analytic with `a ≢ 0`, `u_τ = u + τ a`, and `V` a finite-dimensional space
of functions. If for infinitely many `τ` there are `q₀ ≠ 0`, `q₂` and `v ∈ V` with
`u_τ^{m-1} v = q₀ + q₂ u_τ^{2m}` on `[0, 1]` (`m ≥ 2`), then `u = κ a` for a constant `κ`
(`Paths.prop_of_infinite_line`). Proof: `g_τ = (v - q₂ u_τ^{m+1}) / q₀` lies in the fixed
finite-dimensional space `V + span{a^k u^{m+1-k}}` and `u_τ^{m-1} g_τ = 1`; a linear dependence
among `dim + 1` of the `g_τ`, multiplied by `∏ u_τ^{m-1}`, is a nonzero homogeneous polynomial
relation `F(u, a) = 0`, so `u / a` takes finitely many values, hence is constant.
-/
import ConservationLaws.Paths.NetMulti

namespace ConservationLaws

namespace Paths

open Finset Set Polynomial
open scoped Classical

/-- The polynomial `∑_{t ∈ S} λ_t ∏_{l ∈ S \ {t}} (X + l)^{m-1}` is not zero. -/
theorem linePoly_ne_zero {S : Finset ℝ} {Λ : ℝ → ℝ} {m : ℕ} (hm : 2 ≤ m) {t0 : ℝ}
    (ht0 : t0 ∈ S) (hΛ : Λ t0 ≠ 0) :
    (∑ t ∈ S, C (Λ t) * ∏ l ∈ S.erase t, (X + C l) ^ (m - 1)) ≠ 0 := by
  intro h0
  have e := congrArg (eval (-t0)) h0
  rw [eval_finsetSum, eval_zero, Finset.sum_eq_single t0] at e
  · simp only [eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X] at e
    refine mul_ne_zero hΛ (Finset.prod_ne_zero_iff.mpr fun l hl => pow_ne_zero _ ?_) e
    have := Finset.ne_of_mem_erase hl
    intro h
    exact this (by linarith)
  · intro t ht htt
    simp only [eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X]
    rw [Finset.prod_eq_zero (i := t0) (Finset.mem_erase.mpr ⟨fun h => htt h.symm, ht0⟩)
      (by rw [neg_add_cancel]; exact zero_pow (by omega)), mul_zero]
  · intro h
    exact absurd ht0 h

/-- Dehomogenization: `∑_t λ_t ∏_{l ≠ t} (U + l A)^{m-1} = 0` with `A ≠ 0` gives a root
`U / A` of the line polynomial. -/
theorem linePoly_eval_of_rel {S : Finset ℝ} {Λ : ℝ → ℝ} {m : ℕ} {U A : ℝ} (hA : A ≠ 0)
    (h : ∑ t ∈ S, Λ t * ∏ l ∈ S.erase t, (U + l * A) ^ (m - 1) = 0) :
    (∑ t ∈ S, C (Λ t) * ∏ l ∈ S.erase t, (X + C l) ^ (m - 1)).eval (U / A) = 0 := by
  have e : ∀ t ∈ S, Λ t * ∏ l ∈ S.erase t, (U + l * A) ^ (m - 1)
      = (A ^ (m - 1)) ^ (S.card - 1) * (Λ t * ∏ l ∈ S.erase t, (U / A + l) ^ (m - 1)) := by
    intro t ht
    have h1 : ∀ l, (U + l * A) ^ (m - 1) = A ^ (m - 1) * (U / A + l) ^ (m - 1) := fun l => by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [Finset.prod_congr rfl fun l _ => h1 l, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem ht]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum] at h
  have h2 := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (pow_ne_zero _ hA))
  rw [eval_finsetSum]
  rw [← h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X]

/-- A continuous function on an interval with values among the roots of a nonzero polynomial
is constant. -/
theorem const_of_roots {p : ℝ[X]} (hp : p ≠ 0) {r : ℝ → ℝ} {α β : ℝ}
    (hr : ContinuousOn r (Icc α β)) (hroot : ∀ x ∈ Icc α β, p.eval (r x) = 0) {x : ℝ}
    (hx : x ∈ Icc α β) (hα : α ≤ β) : r x = r α := by
  by_contra hne
  have hα' : α ∈ Icc α β := ⟨le_rfl, hα⟩
  have hsub : uIcc α x ⊆ Icc α β := Set.uIcc_subset_Icc hα' hx
  have hivt := intermediate_value_uIcc (hr.mono hsub)
  have hfin : {y | p.IsRoot y}.Finite := Polynomial.finite_setOfPred_isRoot hp
  have hinf : (uIcc (r α) (r x)).Infinite := by
    rw [Set.uIcc]
    exact Set.Icc_infinite (min_lt_max.mpr (Ne.symm hne))
  apply hinf (hfin.subset fun y hy => ?_)
  obtain ⟨z, hz, rfl⟩ := hivt hy
  exact hroot z (hsub hz)

/-- **The pigeonhole on a line of rows** (Case `q₀ ≠ 0` of the moving-pole argument). -/
theorem prop_of_infinite_line {u a : ℝ → ℝ} (hu : AnalyticOnNhd ℝ u univ)
    (ha : AnalyticOnNhd ℝ a univ) (ha0 : ∃ x0, a x0 ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V]
    (hinf : {τ : ℝ | ∃ q0 q2 : ℝ, q0 ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Icc (0 : ℝ) 1,
      (u x + τ * a x) ^ (m - 1) * v x = q0 + q2 * ((u x + τ * a x) ^ m) ^ 2}.Infinite) :
    ∃ κ : ℝ, ∀ x, u x = κ * a x := by
  set B := {τ : ℝ | ∃ q0 q2 : ℝ, q0 ≠ 0 ∧ ∃ v ∈ V, ∀ x ∈ Icc (0 : ℝ) 1,
      (u x + τ * a x) ^ (m - 1) * v x = q0 + q2 * ((u x + τ * a x) ^ m) ^ 2} with hB
  -- the fixed space
  let f : Fin (m + 2) → ℝ → ℝ := fun k x => a x ^ (k : ℕ) * u x ^ (m + 1 - k)
  let W : Submodule ℝ (ℝ → ℝ) := V ⊔ Submodule.span ℝ (Set.range f)
  have : Module.Finite ℝ (Submodule.span ℝ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have : Module.Finite ℝ W := by
    show Module.Finite ℝ (V ⊔ Submodule.span ℝ (Set.range f) : Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hpowW : ∀ τ : ℝ, (fun x => (u x + τ * a x) ^ (m + 1)) ∈ W := by
    intro τ
    have e : (fun x => (u x + τ * a x) ^ (m + 1))
        = ∑ k ∈ Finset.range (m + 2), (τ ^ k * ((m + 1).choose k : ℝ)) •
            (fun x => a x ^ k * u x ^ (m + 1 - k)) := by
      funext x
      rw [add_comm, add_pow, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.mem_sup_right ?_)
    exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
  have hmem : ∀ τ ∈ B, ∃ g ∈ W, ∀ x ∈ Icc (0 : ℝ) 1, (u x + τ * a x) ^ (m - 1) * g x = 1 := by
    rintro τ ⟨q0, q2, hq0, v, hv, hrel⟩
    refine ⟨(1 / q0) • (v - q2 • fun x => (u x + τ * a x) ^ (m + 1)),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hv)
        (Submodule.smul_mem _ _ (hpowW τ))), fun x hx => ?_⟩
    have e1 := hrel x hx
    have hp : (u x + τ * a x) ^ (m - 1) * (u x + τ * a x) ^ (m + 1)
        = ((u x + τ * a x) ^ m) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    linear_combination e1 - q2 * hp
  choose! g hgW hg1 using hmem
  -- `dim W + 1` points of `B`, none of them `0`
  obtain ⟨S, hSB, hScard⟩ := hinf.exists_subset_card_eq (Module.finrank ℝ W + 1)
  have hnli : ¬ LinearIndependent ℝ (fun t : S => (⟨g t.1, hgW t.1 (hSB t.2)⟩ : W)) := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hScard] at this
    omega
  obtain ⟨lam, hlam, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  let Λ : ℝ → ℝ := fun τ => if h : τ ∈ S then lam ⟨τ, h⟩ else 0
  have hsum : ∀ x, ∑ τ ∈ S, Λ τ * g τ x = 0 := by
    intro x
    have h1 := congrArg (fun w : W => (w : ℝ → ℝ) x) hlam
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h1
    rw [← h1, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Λ, t.2]
  -- the homogeneous relation
  let F : ℝ → ℝ := fun x => ∑ τ ∈ S, Λ τ * ∏ l ∈ S.erase τ, (u x + l * a x) ^ (m - 1)
  have hF01 : ∀ x ∈ Icc (0 : ℝ) 1, F x = 0 := by
    intro x hx
    calc F x = ∑ τ ∈ S, Λ τ * g τ x * ∏ l ∈ S, (u x + l * a x) ^ (m - 1) := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [← Finset.mul_prod_erase S (fun l => (u x + l * a x) ^ (m - 1)) hτ]
          have := hg1 τ (hSB hτ) x hx
          linear_combination (-(Λ τ) * ∏ l ∈ S.erase τ, (u x + l * a x) ^ (m - 1)) * this
      _ = (∑ τ ∈ S, Λ τ * g τ x) * ∏ l ∈ S, (u x + l * a x) ^ (m - 1) :=
          (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hsum x, zero_mul]
  have hFan : AnalyticOnNhd ℝ F univ := by
    intro x _
    refine Finset.analyticAt_fun_sum _ fun τ _ => analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_prod _ fun l _ => ?_
    exact ((hu x (mem_univ _)).add (analyticAt_const.mul (ha x (mem_univ _)))).pow _
  have hF : ∀ x, F x = 0 := fun x =>
    eq_of_const_on_uIcc hFan zero_ne_one (fun z hz => hF01 z (by
      rwa [Set.uIcc_of_le zero_le_one] at hz)) x
  -- the polynomial
  have hp0 := linePoly_ne_zero hm i.2 (show Λ i.1 ≠ 0 by simpa [Λ, i.2] using hi)
  obtain ⟨x0, hx0⟩ := ha0
  have hopen : IsOpen {x | a x ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.mp ha.continuousOn) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x0 hx0
  have hJ : ∀ x ∈ Icc (x0 - ε / 2) (x0 + ε / 2), a x ≠ 0 := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hαβ : x0 - ε / 2 ≤ x0 + ε / 2 := by linarith
  have hroot : ∀ x ∈ Icc (x0 - ε / 2) (x0 + ε / 2),
      (∑ t ∈ S, C (Λ t) * ∏ l ∈ S.erase t, (X + C l) ^ (m - 1)).eval (u x / a x) = 0 :=
    fun x hx => linePoly_eval_of_rel (hJ x hx) (hF x)
  have hrc : ContinuousOn (fun x => u x / a x) (Icc (x0 - ε / 2) (x0 + ε / 2)) :=
    (hu.continuousOn.mono (subset_univ _)).div (ha.continuousOn.mono (subset_univ _)) hJ
  set κ := u (x0 - ε / 2) / a (x0 - ε / 2)
  have hκ : ∀ x ∈ Icc (x0 - ε / 2) (x0 + ε / 2), u x - κ * a x = 0 := by
    intro x hx
    have hx' : u x / a x = κ := const_of_roots hp0 hrc hroot hx hαβ
    rw [div_eq_iff (hJ x hx)] at hx'
    linarith
  refine ⟨κ, fun x => ?_⟩
  have hGan : AnalyticOnNhd ℝ (fun x => u x - κ * a x) univ := fun x _ =>
    (hu x (mem_univ _)).sub (analyticAt_const.mul (ha x (mem_univ _)))
  have := eq_of_const_on_uIcc hGan (show x0 - ε / 2 ≠ x0 + ε / 2 by linarith)
    (fun z hz => hκ z (by rwa [Set.uIcc_of_le hαβ] at hz)) x
  linarith

end Paths

end ConservationLaws
