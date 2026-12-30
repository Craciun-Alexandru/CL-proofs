/-
The case "`R ∉ 𝒯` with biases" of the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, proof of the theorem): the step "`R` solves a linear
differential equation with constant coefficients, and since it is rational it is a polynomial".

The paper obtains `R^{(j)}(u) ∈ V_k` for all `j` by differentiation in the bias `b`. Here the
same information is used in the form before differentiation: with `u ↦ u + β` for the bias
shifted by `β`, the function `x ↦ R(u(x) + β)` lies in a fixed finite-dimensional space for all
`β` in an infinite set, with the denominator cleared. Membership in a finite-dimensional space is
a linear relation between values (`exists_lagrange`), so the translates `R(· + c)`, `c` in the
range of `u`, satisfy one relation with finitely many fixed translates. If `R = N / D` in lowest
terms, the denominator `D(· + c)` then divides a fixed nonzero polynomial for infinitely many `c`,
which is impossible unless `D` is constant: a complex root `α` of `D` would give infinitely many
roots `α - c` of that polynomial.

* `dvd_of_shift_mem`: if `x ↦ P₂(g(x) + β) / P₁(g(x) + β)` (cleared: `P₁(g + β) y = P₂(g + β)`)
  lies in a finite-dimensional space `W` for infinitely many `β`, and `g` takes infinitely many
  values, then `P₁ ∣ P₂`.
-/
import ConservationLaws.NonPoly.Remark
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ConservationLaws

namespace NonPoly

open Set Module Polynomial

/-- The translate `P(X + c)`. -/
theorem eval_comp_X_add_C (P : ℝ[X]) (c β : ℝ) : (P.comp (X + C c)).eval β = P.eval (β + c) := by
  simp [eval_comp]

/-- A translate of a nonzero polynomial is nonzero. -/
theorem comp_X_add_C_ne_zero {P : ℝ[X]} (hP : P ≠ 0) (c : ℝ) : P.comp (X + C c) ≠ 0 := by
  intro h0
  apply hP
  have e : (P.comp (X + C c)).comp (X - C c) = P := by
    rw [comp_assoc]
    simp
  rw [← e, h0, zero_comp]

/-- **A translate relation.** If `P₁(g + β) y_β = P₂(g + β)` with `y_β ∈ W` for all `β ∈ S`,
`S` infinite, then for every `x` the translate of `P₁` by `g(x)` divides the translate of `P₂` by
`g(x)` times a fixed product of translates of `P₁`. -/
theorem shift_dvd {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {P₁ P₂ : ℝ[X]} {g : ℝ → ℝ}
    {S : Set ℝ} (hS : S.Infinite)
    (hmem : ∀ β ∈ S, ∃ y ∈ W, ∀ x, P₁.eval (g x + β) * y x = P₂.eval (g x + β)) :
    ∃ (N : ℕ) (c : Fin N → ℝ), ∀ x,
      P₁.comp (X + C (g x)) ∣ P₂.comp (X + C (g x)) * ∏ j, P₁.comp (X + C (c j)) := by
  classical
  obtain ⟨N, pts, ℓ, -, -, hiff⟩ := exists_lagrange W univ
  have hlag : ∀ y ∈ W, ∀ x, y x = ∑ j, y (pts j) * ℓ j x := fun y hy x =>
    (hiff y).mp ⟨y, hy, fun _ _ => rfl⟩ x (mem_univ x)
  refine ⟨N, fun j => g (pts j), fun x => ⟨∑ j, C (ℓ j x) * P₂.comp (X + C (g (pts j)))
    * ∏ i ∈ Finset.univ.erase j, P₁.comp (X + C (g (pts i))), ?_⟩⟩
  refine eq_of_infinite_eval_eq _ _ (hS.mono fun β hβ => ?_)
  obtain ⟨y, hy, hyx⟩ := hmem β hβ
  simp only [mem_ofPred_eq, eval_mul, eval_prod, eval_finsetSum, eval_C, eval_comp_X_add_C]
  have h2 : ∀ j, P₂.eval (β + g (pts j)) = P₁.eval (β + g (pts j)) * y (pts j) := fun j => by
    rw [add_comm, ← hyx]
  simp only [h2]
  have e : ∀ j, ℓ j x * (P₁.eval (β + g (pts j)) * y (pts j))
      * ∏ i ∈ Finset.univ.erase j, P₁.eval (β + g (pts i))
      = ℓ j x * y (pts j) * ∏ i, P₁.eval (β + g (pts i)) := fun j => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => P₁.eval (β + g (pts i)))
      (Finset.mem_univ j)]
    ring
  simp only [e, ← Finset.sum_mul]
  rw [add_comm β, ← hyx, add_comm (g x)]
  have := hlag y hy x
  rw [this]
  simp only [mul_comm (y (pts _))]
  ring

/-- **A rational function whose translates along `g` lie in a finite-dimensional space is a
polynomial.** If `P₁(g(x) + β) y_β(x) = P₂(g(x) + β)` for all `x` with `y_β ∈ W`, for all `β` in
an infinite set, `W` finite-dimensional, `g` with infinite range and `P₁ ≠ 0`, then `P₁ ∣ P₂`. -/
theorem dvd_of_shift_mem {W : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ W] {P₁ P₂ : ℝ[X]}
    (hP₁ : P₁ ≠ 0) {g : ℝ → ℝ} (hg : (range g).Infinite) {S : Set ℝ} (hS : S.Infinite)
    (hmem : ∀ β ∈ S, ∃ y ∈ W, ∀ x, P₁.eval (g x + β) * y x = P₂.eval (g x + β)) : P₁ ∣ P₂ := by
  classical
  obtain ⟨N, c, hdvd⟩ := shift_dvd hS hmem
  set Pi : ℝ[X] := ∏ j, P₁.comp (X + C (c j)) with hPi
  have hPi0 : Pi ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => comp_X_add_C_ne_zero hP₁ _
  -- lowest terms
  set G := gcd P₂ P₁ with hGdef
  have hG0 : G ≠ 0 := fun h0 => hP₁ ((gcd_eq_zero_iff _ _).mp h0).2
  set D := P₁ / G
  set Nn := P₂ / G
  have hD : P₁ = G * D := (EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_right _ _)).symm
  have hN : P₂ = G * Nn := (EuclideanDomain.mul_div_cancel' hG0 (gcd_dvd_left _ _)).symm
  have hcop : IsCoprime Nn D := isCoprime_div_gcd_div_gcd hP₁
  -- the translates of `D` divide `Pi`
  have hDc : ∀ x, D.comp (X + C (g x)) ∣ Pi := by
    intro x
    have h1 := hdvd x
    rw [hD, hN, mul_comp, mul_comp, mul_assoc] at h1
    have h2 := (mul_dvd_mul_iff_left (comp_X_add_C_ne_zero hG0 (g x))).mp h1
    have hc := hcop.map (compRingHom (X + C (g x)))
    exact hc.symm.dvd_of_dvd_mul_left h2
  by_cases hdeg : 0 < D.degree
  · exfalso
    obtain ⟨α, hα⟩ := Complex.exists_root (f := D.map (algebraMap ℝ ℂ))
      (by rwa [degree_map])
    have hPi0' : Pi.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hPi0
    have hroot : ∀ x, (Pi.map (algebraMap ℝ ℂ)).IsRoot (α - (g x : ℂ)) := by
      intro x
      refine eval_eq_zero_of_dvd_of_eval_eq_zero (map_dvd _ (hDc x)) ?_
      rw [map_comp, eval_comp]
      simp only [Polynomial.map_add, map_X, map_C, eval_add, eval_X, eval_C]
      simpa using hα
    apply hg
    have hfin := finite_setOfPred_isRoot hPi0'
    have hinj : Function.Injective fun z : ℝ => α - (z : ℂ) := fun a b hab => by
      simpa using hab
    refine Finite.of_finite_image (f := fun z : ℝ => α - (z : ℂ)) (hfin.subset ?_)
      hinj.injOn
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hroot x
  · push Not at hdeg
    obtain ⟨a, hDa⟩ : ∃ a, D = C a := ⟨_, eq_C_of_degree_le_zero hdeg⟩
    have ha : a ≠ 0 := fun h0 => hP₁ (by rw [hD, hDa, h0, C_0, mul_zero])
    refine ⟨C a⁻¹ * Nn, ?_⟩
    rw [hN, hD, hDa, show G * C a * (C a⁻¹ * Nn) = G * (C a * C a⁻¹) * Nn by ring, ← C_mul,
      mul_inv_cancel₀ ha, C_1, mul_one]

end NonPoly

end ConservationLaws
