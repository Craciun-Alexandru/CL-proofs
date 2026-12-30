/-
Facts on the Riemann sphere for the proof of Theorem `app-thm:kernel` (d) by poles
(sections/appendix/c-no-laws.tex, "Proof of Theorem `app-thm:kernel` (d)").

* `Poles.first_layer`: the first layer. `u = w x + b` with `w ≠ 0` has its only pole at `∞`, of
  order one, and every variation `ẇ x + ḃ` satisfies the invariant `v = O(u²)` at the poles of
  `u`, `v` regular elsewhere ("This holds for `u̇_i = ẇ_i x + ḃ_i` in the first layer"). The
  point `x = ∞` is treated as every other point of the sphere.
* `Poles.exists_pos_place_sub`: a nonconstant rational function takes every value.
* `Poles.exists_pole_comp`: if `u` is not constant and `σ` has a finite pole, then `σ(u)` has a
  pole. Together with the absence of cancellation in `Σ_k W_k σ(u_k) + b`, every pre-activation of
  a hidden layer has a pole, which is the hypothesis of `Poles.layer_step`.
-/
import ConservationLaws.Kernel.PolesOrders

namespace ConservationLaws

namespace Poles

open Polynomial

noncomputable section

theorem place_some_polynomial_nonneg (a : ℂ) (r : ℂ[X]) :
    0 ≤ place (some a) (algebraMap ℂ[X] (RatFunc ℂ) r) := by
  by_cases hr : r = 0
  · simp [hr]
  have e : algebraMap ℂ[X] (RatFunc ℂ) r =
      algebraMap ℂ[X] (RatFunc ℂ) r / algebraMap ℂ[X] (RatFunc ℂ) 1 := by
    rw [map_one, div_one]
  have h1 : rootMultiplicity a (1 : ℂ[X]) = 0 := by rw [← C_1, rootMultiplicity_C]
  simp only [place, ordAt_apply]
  rw [e, ordAtFun_div a hr one_ne_zero, h1]
  exact WithTop.coe_le_coe.mpr (by omega)

theorem place_none_polynomial {r : ℂ[X]} (hr : r ≠ 0) :
    place none (algebraMap ℂ[X] (RatFunc ℂ) r) = ((-(r.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  simp only [place, ordInf_apply, ordInfFun, RatFunc.algebraMap_ne_zero hr, ite_false,
    RatFunc.intDegree_polynomial]

/-- **The first layer.** -/
theorem first_layer {w : ℂ} (hw : w ≠ 0) (b dw db : ℂ) :
    place none (algebraMap ℂ[X] (RatFunc ℂ) (C w * X + C b)) < 0 ∧
      ∀ x, min 0 (place x (algebraMap ℂ[X] (RatFunc ℂ) (C w * X + C b) ^ 2)) ≤
        place x (algebraMap ℂ[X] (RatFunc ℂ) (C dw * X + C db)) := by
  have hdeg : (C w * X + C b).natDegree = 1 := natDegree_linear hw
  have hne : C w * X + C b ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact zero_ne_one hdeg
  refine ⟨?_, fun x => ?_⟩
  · rw [place_none_polynomial hne, hdeg]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  cases x with
  | some a => exact le_trans (min_le_left _ _) (place_some_polynomial_nonneg a _)
  | none =>
    refine le_trans (min_le_right _ _) ?_
    rw [(place none).map_pow, place_none_polynomial hne, hdeg]
    by_cases hv : C dw * X + C db = 0
    · rw [hv, map_zero, (place none).map_zero]
      exact le_top
    rw [place_none_polynomial hv]
    have : (C dw * X + C db).natDegree ≤ 1 := natDegree_linear_le
    rw [← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul]
    push_cast
    omega

/-- A nonconstant rational function takes every value on the Riemann sphere. -/
theorem exists_pos_place_sub {u : RatFunc ℂ} (hu : ∀ c : ℂ, u ≠ algebraMap ℂ (RatFunc ℂ) c)
    (ζ : ℂ) : ∃ x, 0 < place x (u - algebraMap ℂ (RatFunc ℂ) ζ) := by
  set f := u - algebraMap ℂ (RatFunc ℂ) ζ with hf
  have hf0 : f ≠ 0 := by
    intro h
    exact hu ζ (sub_eq_zero.mp h)
  by_cases hroot : ∃ a, f.num.IsRoot a
  · obtain ⟨a, ha⟩ := hroot
    refine ⟨some a, ?_⟩
    have hden : ¬ f.denom.IsRoot a := by
      intro hd
      obtain ⟨A, B, hAB⟩ := RatFunc.isCoprime_num_denom f
      have := congrArg (eval a) hAB
      simp only [eval_add, eval_mul, eval_one, ha.eq_zero, hd.eq_zero, mul_zero,
        add_zero] at this
      exact zero_ne_one this
    have hpos := (rootMultiplicity_pos (RatFunc.num_ne_zero hf0)).mpr ha
    simp only [place, ordAt_apply, ordAtFun_of_ne_zero a hf0, rootMultiplicity_eq_zero hden]
    exact WithTop.coe_lt_coe.mpr (by omega)
  · push Not at hroot
    have hn : f.num.natDegree = 0 := by
      by_contra h
      obtain ⟨a, ha⟩ :=
        IsAlgClosed.exists_root f.num (fun h0 => h (natDegree_eq_of_degree_eq_some h0))
      exact hroot a ha
    have hd : f.denom.natDegree ≠ 0 := by
      intro hd
      have h1 : f.denom = 1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom f) hd
      apply hu (ζ + f.num.coeff 0)
      have e : f = algebraMap ℂ (RatFunc ℂ) (f.num.coeff 0) := by
        conv_lhs => rw [eq_div_num_denom f, h1, eq_C_of_natDegree_eq_zero hn]
        rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      rw [map_add, ← e, hf]
      ring
    refine ⟨none, ?_⟩
    simp only [place, ordInf_apply, ordInfFun, hf0, ite_false, RatFunc.intDegree, hn]
    exact WithTop.coe_lt_coe.mpr (by omega)

/-- If `u` is not constant and takes at `x` the value of the pole `ζ` of `σ = p / q`, then
`σ(u)` has a pole at `x`. -/
theorem place_comp_neg {u : RatFunc ℂ} (hu : ∀ c : ℂ, u ≠ algebraMap ℂ (RatFunc ℂ) c)
    {p q : ℂ[X]} (hq : q ≠ 0) {ζ : ℂ} (hζ : q.IsRoot ζ) (hp : p.eval ζ ≠ 0) {x : Option ℂ}
    (hx : 0 < place x (u - algebraMap ℂ (RatFunc ℂ) ζ)) : place x (comp p q u) < 0 := by
  set ν := place x
  have hν : ∀ c : ℂ, c ≠ 0 → ν (algebraMap ℂ (RatFunc ℂ) c) = 0 := fun c hc => place_const x hc
  have hpv : ν (aeval u p) = 0 := val_aeval_of_eval_ne_zero ν hν hx hp
  have hu0 := val_nonneg_of_sub ν hν hx.le
  have hqe : aeval u q = (u - algebraMap ℂ (RatFunc ℂ) ζ) * aeval u (q /ₘ (X - C ζ)) := by
    conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr hζ]
    rw [map_mul, map_sub, aeval_X, aeval_C]
  have hqv : 0 < ν (aeval u q) := by
    rw [hqe, ν.map_mul]
    exact lt_of_lt_of_le hx (le_add_of_nonneg_right (val_aeval_nonneg ν hν hu0 _))
  have hq0 : aeval u q ≠ 0 := by
    have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := q))
    rw [← hsplit, map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    refine mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hq)) ?_
    refine Multiset.prod_ne_zero (fun h0 => ?_)
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h0
    simp only [Function.comp_apply, map_sub, aeval_X, aeval_C] at ha
    exact hu a (sub_eq_zero.mp ha)
  have e : comp p q u * aeval u q = aeval u p := by
    unfold comp
    field_simp
  have h := congrArg ν e
  rw [ν.map_mul, hpv] at h
  by_contra hge
  push Not at hge
  have := add_le_add_left hge (ν (aeval u q))
  rw [zero_add, h] at this
  exact absurd hqv (not_lt.mpr this)

/-- If `u` is not constant and `σ = p / q` has the finite pole `ζ`, then `σ(u)` has a pole. -/
theorem exists_pole_comp {u : RatFunc ℂ} (hu : ∀ c : ℂ, u ≠ algebraMap ℂ (RatFunc ℂ) c)
    {p q : ℂ[X]} (hq : q ≠ 0) {ζ : ℂ} (hζ : q.IsRoot ζ) (hp : p.eval ζ ≠ 0) :
    ∃ x, place x (comp p q u) < 0 := by
  obtain ⟨x, hx⟩ := exists_pos_place_sub hu ζ
  exact ⟨x, place_comp_neg hu hq hζ hp hx⟩

end

end Poles

end ConservationLaws
