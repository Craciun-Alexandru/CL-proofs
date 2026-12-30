/-
Rational activations (Section `an-retained` of `c2-analytic.tex`, "Nonpolynomial rational `σ`
without real poles"): the neurons of a layer are separated at the parameter `θ0` with the
scales `Λ^k`.
-/
import ConservationLaws.Dilation.RationalPoly
import ConservationLaws.Dilation.DescentGen
import ConservationLaws.FrobeniusHyp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter

theorem aeval_algMap (P : ℝ[X]) (r : ℝ) : aeval (algebraMap ℝ ℂ r) P = algebraMap ℝ ℂ (P.eval r) :=
  aeval_algebraMap_apply_eq_algebraMap_eval r P

theorem eval_cx (P : ℝ[X]) (y : ℂ) : (P.map (algebraMap ℝ ℂ)).eval y = aeval y P := by
  rw [eval_map, aeval_def]

theorem cont_aeval_comp (F : ℝ[X]) {f : ℂ → ℂ} {x0 : ℂ} (hf : ContinuousAt f x0) :
    ContinuousAt (fun y => aeval (f y) F) x0 :=
  (Polynomial.continuous_aeval F).continuousAt.comp hf

theorem cont_eval_comp (F : ℂ[X]) {f : ℂ → ℂ} {x0 : ℂ} (hf : ContinuousAt f x0) :
    ContinuousAt (fun y => F.eval (f y)) x0 :=
  F.continuous.continuousAt.comp hf

/-- A rational activation `A/B` in lowest terms, without real poles and not a polynomial, with
a pole `ζ` of order `κ' + 1` and a number `Λ` larger than every real ratio of two poles. -/
structure RatData (σ : ℝ → ℝ) where
  A : ℝ[X]
  B : ℝ[X]
  hB : ∀ z : ℝ, B.eval z ≠ 0
  hσ : ∀ z, σ z = A.eval z / B.eval z
  hnc : ∀ z : ℂ, aeval z A ≠ 0 ∨ aeval z B ≠ 0
  hdeg : B.natDegree ≠ 0
  ζ : ℂ
  κ' : ℕ
  B₂ : ℂ[X]
  hfac : B.map (algebraMap ℝ ℂ) = (X - C ζ) ^ (κ' + 1) * B₂
  hB₂ : B₂.eval ζ ≠ 0
  Λ : ℝ
  hΛ : 1 < Λ
  hG2 : ∀ ρ ρ' : ℂ, aeval ρ B = 0 → aeval ρ' B = 0 → ∀ lam : ℝ, Λ ≤ lam →
    ρ' ≠ algebraMap ℝ ℂ lam * ρ

namespace RatData

variable {σ : ℝ → ℝ} (D : RatData σ)

/-- The numerator of `σ'`. -/
noncomputable def N : ℝ[X] := derivative D.A * D.B - D.A * derivative D.B

theorem cont (D : RatData σ) : Continuous σ := by
  have e : σ = fun z => D.A.eval z / D.B.eval z := funext D.hσ
  rw [e]
  exact D.A.continuous.div D.B.continuous D.hB

theorem hasDeriv (z : ℝ) : HasDerivAt σ (D.N.eval z / D.B.eval z ^ 2) z := by
  have h := (D.A.hasDerivAt z).div (D.B.hasDerivAt z) (D.hB z)
  have e : ((fun x => eval x D.A) / fun x => eval x D.B) = σ := by
    funext y
    simp [D.hσ]
  rw [e] at h
  convert h using 1
  simp [N]

theorem analytic (D : RatData σ) : AnalyticOnNhd ℝ σ Set.univ := by
  have e : σ = fun z => D.A.eval z / D.B.eval z := funext D.hσ
  rw [e]
  have hA : AnalyticOnNhd ℝ (fun z : ℝ => D.A.eval z) Set.univ :=
    AnalyticStatement.IsPoly.analyticOnNhd ⟨D.A, rfl⟩
  have hB : AnalyticOnNhd ℝ (fun z : ℝ => D.B.eval z) Set.univ :=
    AnalyticStatement.IsPoly.analyticOnNhd ⟨D.B, rfl⟩
  exact fun z hz => (hA z hz).div (hB z hz) (D.hB z)

theorem hζB : aeval D.ζ D.B = 0 := by
  rw [← eval_cx, D.hfac]
  simp

theorem hζA : aeval D.ζ D.A ≠ 0 := (D.hnc D.ζ).resolve_right (not_not.mpr D.hζB)

theorem hζim : D.ζ.im ≠ 0 := by
  intro h
  have e : D.ζ = algebraMap ℝ ℂ D.ζ.re := by
    apply Complex.ext <;> simp [h]
  have h1 := D.hζB
  rw [e, aeval_algMap] at h1
  exact D.hB _ (by simpa using h1)

/-- The numerator of `σ'` with the factor `(z - ζ)^κ'` taken out. -/
noncomputable def Nz : ℂ[X] :=
  derivative (D.A.map (algebraMap ℝ ℂ)) * (X - C D.ζ) * D.B₂
    - C ((D.κ' : ℂ) + 1) * D.A.map (algebraMap ℝ ℂ) * D.B₂
    - D.A.map (algebraMap ℝ ℂ) * (X - C D.ζ) * derivative D.B₂

noncomputable def N₂ : ℂ[X] :=
  derivative (D.A.map (algebraMap ℝ ℂ)) * D.B₂ - D.A.map (algebraMap ℝ ℂ) * derivative D.B₂

theorem N_map : D.N.map (algebraMap ℝ ℂ) = (X - C D.ζ) ^ D.κ' * D.Nz := by
  rw [N, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map,
    ← derivative_map, D.hfac, derivative_mul, derivative_X_sub_C_pow, Nz]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem Nz_add : D.Nz + C ((D.κ' : ℂ) + 1) * D.A.map (algebraMap ℝ ℂ) * D.B₂
    = (X - C D.ζ) * D.N₂ := by
  rw [Nz, N₂]
  ring

theorem Nz_ζ : D.Nz.eval D.ζ ≠ 0 := by
  have h : D.Nz.eval D.ζ = -(((D.κ' : ℂ) + 1) * aeval D.ζ D.A * D.B₂.eval D.ζ) := by
    simp [Nz]
  rw [h]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero _) D.hζA) D.hB₂)

/-- The scales of every layer. -/
noncomputable def sc : ℕ → ℝ := fun k => D.Λ ^ k

theorem sc_pos (k : ℕ) : 0 < D.sc k := pow_pos (zero_lt_one.trans D.hΛ) k

theorem g2 {j k : ℕ} (hjk : j ≠ k) (w : ℂ)
    (h1 : aeval (algebraMap ℝ ℂ (D.sc j) * w) D.B = 0)
    (h2 : aeval (algebraMap ℝ ℂ (D.sc k) * w) D.B = 0) : False := by
  have aux : ∀ j k : ℕ, j < k → aeval (algebraMap ℝ ℂ (D.sc j) * w) D.B = 0 →
      aeval (algebraMap ℝ ℂ (D.sc k) * w) D.B = 0 → False := by
    intro j k hlt h1 h2
    refine D.hG2 _ _ h1 h2 (D.Λ ^ (k - j)) (le_self_pow₀ D.hΛ.le (by omega)) ?_
    rw [← mul_assoc, ← map_mul, sc, sc, ← pow_add]
    congr 3
    omega
  rcases lt_or_gt_of_ne hjk with h | h
  · exact aux j k h h1 h2
  · exact aux k j h h2 h1

/-! ### The polynomials of the next layer -/

noncomputable def Ak (P Q : ℝ[X]) (k : ℕ) : ℝ[X] :=
  hom D.A D.A.natDegree (C (D.sc k) * P) Q

noncomputable def Bk (P Q : ℝ[X]) (k : ℕ) : ℝ[X] :=
  hom D.B D.B.natDegree (C (D.sc k) * P) Q

noncomputable def Nk (P Q : ℝ[X]) (k : ℕ) : ℝ[X] :=
  hom D.N (2 * max D.A.natDegree D.B.natDegree - 2) (C (D.sc k) * P) Q

/-- The denominator of the next layer. -/
noncomputable def Qn (P Q : ℝ[X]) (m : ℕ) : ℝ[X] :=
  Q ^ (D.A.natDegree - D.B.natDegree) * ∏ k ∈ range m, D.Bk P Q k

/-- The numerator of `σ(t_k g)` over the denominator `Qn`. -/
noncomputable def Pk (P Q : ℝ[X]) (m k : ℕ) : ℝ[X] :=
  D.Ak P Q k * Q ^ (D.B.natDegree - D.A.natDegree) * ∏ j ∈ (range m).erase k, D.Bk P Q j

/-- The numerator of `σ'(t_k g) W/Q²` over the denominator `Qn²`. -/
noncomputable def Wk (P Q : ℝ[X]) (m k : ℕ) (W : ℝ[X]) : ℝ[X] :=
  D.Nk P Q k * W * ∏ j ∈ (range m).erase k, D.Bk P Q j ^ 2

section field

variable {K : Type*} [Field K] [Algebra ℝ K]

theorem key_field (P Q : ℝ[X]) (m : ℕ) (y : K) (hq : aeval y Q ≠ 0)
    (hBz : ∀ k < m, aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.B ≠ 0) :
    aeval y (D.Qn P Q m) ≠ 0 ∧
    (∀ k < m, aeval y (D.Pk P Q m k) / aeval y (D.Qn P Q m)
      = aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.A
        / aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.B) ∧
    (∀ k < m, ∀ W : ℝ[X], aeval y (D.Wk P Q m k W) / aeval y (D.Qn P Q m) ^ 2
      = aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.N
        / aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.B ^ 2
        * (aeval y W / aeval y Q ^ 2)) := by
  have hA : ∀ k, aeval y (D.Ak P Q k) = aeval y Q ^ D.A.natDegree
      * aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.A := fun k => by
    rw [Ak, aeval_hom _ le_rfl _ _ _ hq]
    simp only [map_mul, aeval_C]
  have hBk : ∀ k, aeval y (D.Bk P Q k) = aeval y Q ^ D.B.natDegree
      * aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.B := fun k => by
    rw [Bk, aeval_hom _ le_rfl _ _ _ hq]
    simp only [map_mul, aeval_C]
  have hNk : ∀ k, aeval y (D.Nk P Q k)
      = aeval y Q ^ (2 * max D.A.natDegree D.B.natDegree - 2)
      * aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.N := fun k => by
    rw [Nk, aeval_hom _ (show D.N.natDegree ≤ _ from natDegree_N_le D.A D.B D.hdeg) _ _ _ hq]
    simp only [map_mul, aeval_C]
  have hBne : ∀ k < m, aeval y (D.Bk P Q k) ≠ 0 := fun k hk => by
    rw [hBk]
    exact mul_ne_zero (pow_ne_zero _ hq) (hBz k hk)
  have hPe : ∀ k, ∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j) ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.mpr fun j hj => hBne j (mem_range.mp (mem_of_mem_erase hj))
  have hprod : ∀ k < m, aeval y (D.Qn P Q m) = aeval y Q ^ (D.A.natDegree - D.B.natDegree)
      * (aeval y (D.Bk P Q k) * ∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j)) := fun k hk => by
    rw [Qn, map_mul, map_pow, map_prod,
      ← Finset.mul_prod_erase (range m) (fun j => aeval y (D.Bk P Q j)) (mem_range.mpr hk)]
  have h1 : aeval y Q ^ D.A.natDegree * aeval y Q ^ (D.B.natDegree - D.A.natDegree)
      = aeval y Q ^ (D.A.natDegree - D.B.natDegree) * aeval y Q ^ D.B.natDegree := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h2 : aeval y Q ^ (2 * max D.A.natDegree D.B.natDegree - 2) * aeval y Q ^ 2
      = (aeval y Q ^ (D.A.natDegree - D.B.natDegree)) ^ 2 * (aeval y Q ^ D.B.natDegree) ^ 2 := by
    rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have := Nat.pos_of_ne_zero D.hdeg
    omega
  refine ⟨?_, fun k hk => ?_, fun k hk W => ?_⟩
  · rw [Qn, map_mul, map_pow, map_prod]
    exact mul_ne_zero (pow_ne_zero _ hq)
      (Finset.prod_ne_zero_iff.mpr fun j hj => hBne j (mem_range.mp hj))
  · have hPk : aeval y (D.Pk P Q m k) = aeval y (D.Ak P Q k)
        * aeval y Q ^ (D.B.natDegree - D.A.natDegree)
        * ∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j) := by
      rw [Pk, map_mul, map_mul, map_pow, map_prod]
    rw [hprod k hk, hPk, hA, hBk, div_eq_div_iff
      (mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hBz k hk))
        (hPe k))) (hBz k hk)]
    linear_combination (aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.A
      * aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.B
      * ∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j)) * h1
  · have hWk : aeval y (D.Wk P Q m k W) = aeval y (D.Nk P Q k) * aeval y W
        * (∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j)) ^ 2 := by
      rw [Wk, map_mul, map_mul, map_prod, ← Finset.prod_pow]
      simp only [map_pow]
    rw [hprod k hk, hWk, hNk, hBk, div_mul_div_comm, div_eq_div_iff
      (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hq) (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ hq) (hBz k hk)) (hPe k))))
      (mul_ne_zero (pow_ne_zero 2 (hBz k hk)) (pow_ne_zero 2 hq))]
    linear_combination (aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.N
      * aeval y W * (∏ j ∈ (range m).erase k, aeval y (D.Bk P Q j)) ^ 2
      * aeval (algebraMap ℝ K (D.sc k) * aeval y P / aeval y Q) D.B ^ 2) * h2

end field

end RatData

/-! ### The invariant -/

/-- The coordinate `y = 1/(x + 1)`, in which the point at infinity of `x` is `y = 0`. -/
noncomputable def yco (x : ℝ) : ℝ := 1 / (x + 1)

theorem yco_injOn : Set.InjOn yco (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb h
  unfold yco at h
  have ha' : a + 1 ≠ 0 := ne_of_gt (by linarith [ha.1])
  have hb' : b + 1 ≠ 0 := ne_of_gt (by linarith [hb.1])
  field_simp at h
  linarith

/-- The functions `W/Q²` in the coordinate `y`, bounded for `y → ∞`. -/
def ratSpace (Q : ℝ[X]) : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | ∃ W : ℝ[X], (∃ M : ℝ, ∀ᶠ y in atTop, |W.eval y / Q.eval y ^ 2| ≤ M) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, v x = W.eval (yco x) / Q.eval (yco x) ^ 2}
  add_mem' := by
    rintro v1 v2 ⟨W1, ⟨M1, h1⟩, e1⟩ ⟨W2, ⟨M2, h2⟩, e2⟩
    refine ⟨W1 + W2, ⟨M1 + M2, ?_⟩, fun x hx => ?_⟩
    · filter_upwards [h1, h2] with y a1 a2
      rw [eval_add, add_div]
      exact (abs_add_le _ _).trans (add_le_add a1 a2)
    · rw [Pi.add_apply, e1 x hx, e2 x hx, eval_add, add_div]
  zero_mem' := ⟨0, ⟨0, by simp⟩, fun x _ => by simp⟩
  smul_mem' := by
    rintro c v ⟨W, ⟨M, h⟩, e⟩
    refine ⟨C c * W, ⟨|c| * M, ?_⟩, fun x hx => ?_⟩
    · filter_upwards [h] with y a
      rw [eval_mul, eval_C, mul_div_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_left a (abs_nonneg c)
    · rw [Pi.smul_apply, e x hx, eval_mul, eval_C, smul_eq_mul, mul_div_assoc]

/-- The invariant of a layer: `g = P/Q` in lowest terms in the coordinate `y`, bounded for
`y → ∞`, and every variation is `W/Q²`, bounded for `y → ∞`. -/
def RInv (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) : Prop :=
  ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧ (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) ∧
    ∃ P Q : ℝ[X], (∀ y : ℂ, aeval y P ≠ 0 ∨ aeval y Q ≠ 0) ∧
      (∃ M : ℝ, ∀ᶠ y in atTop, |P.eval y / Q.eval y| ≤ M) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Q.eval (yco x) ≠ 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, g x = P.eval (yco x) / Q.eval (yco x)) ∧ V ≤ ratSpace Q

attribute [irreducible] RatData.N RatData.Nz RatData.N₂ RatData.Ak RatData.Bk RatData.Nk
  RatData.Qn RatData.Pk RatData.Wk

end Dilation

end ConservationLaws
