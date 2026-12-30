/-
Relations between the forms of (11) and (12) for the column model `M_h(m, d)`.

Blueprint `polynomial-heavy`, §5.2 ("How the forms relate", Lemma
(12-forms)); the model and the statements are in `Heavy/Model.lean`.

* `R11loc_of_R11rat`: `FR` and `(11-rat)[ℝ]` give `(11-loc)` (Lemma RAT).
* `not_closed_Mvec`: under `(11-rat)[ℝ]`, `c ≠ 0`, `d ≠ 0`, no closed rational form takes the
  values `μ T_t(M)`, `μ ≠ 0` (the `U`-coefficient `4cμ/d` of the forcing is not zero).
* **Lemma (12-forms) (a)** (`R12loc_of_R12rat`): `FR`, `(11-rat)[ℝ]` and `(12-rat)[ℝ]` give
  `(12-loc)`. By AFF-RAT either `φ` is rational on an open subset, and `(12-rat)` gives `l = 0`,
  or there is a closed form with values `−T_t(M)`, excluded by (11). Then a point with `φ ≠ 0`
  gives, by LOG (`log |φ|`) and RAT, a closed form with values `−T_t(M)`, excluded again.
-/
import ConservationLaws.Heavy.Model
import ConservationLaws.ForMathlib.Cramer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial

theorem mapField_real {σ : Type*} (Q : σ → MvPolynomial σ ℝ) : mapField ℝ Q = Q := by
  funext i
  simp [mapField, Algebra.algebraMap_self, map_id]

namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (M : ColModel m d₂ Y)

local notation "Ix" => Idx m d₂ (Fin d₂ ⊕ Y)
local notation "𝔽" => FractionRing (MvPolynomial (Idx m d₂ (Fin d₂ ⊕ Y)) ℝ)

/-- The fields of the model have full rank over `ℝ`, as rational fields. -/
theorem fieldFullRank_real (hFR : M.core.FR) :
    FieldFullRank (fun j : ℕ => polyField (M.core.field j)) := by
  have := hFR.fieldFullRank ℝ
  simpa only [mapField_real] using this

omit [Fintype Y] [DecidableEq Y] in
theorem Mvec_real (e : Fin d₂ → ℝ) : M.Mvec ℝ e = lin ℝ e (4 * M.c / M.d) := by
  funext a
  simp [Mvec, lin, add_comm]

omit [DecidableEq Y] in
/-- Under `(11-rat)[ℝ]` (`c ≠ 0`, `d ≠ 0`), no closed rational form `β` has
`β(X_t) = μ T_t(M)` with `μ ≠ 0`. -/
theorem not_closed_Mvec (h11 : M.R11rat ℝ) (hc : M.c ≠ 0) (hd : M.d ≠ 0) (e : Fin d₂ → ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (β : Ix → 𝔽) (hβ : IsClosedForm β)
    (hval : ∀ j, β ⬝ᵥ polyField (M.core.field j) =
      algebraMap _ 𝔽 (C μ * M.core.Tcoef ℝ (M.Mvec ℝ e) j)) : False := by
  have hlin : ∀ (L : Fin d₂ → MvPolynomial Ix ℝ) (j : ℕ),
      C μ * M.core.Tcoef ℝ L j = M.core.Tcoef ℝ (fun a => C μ * L a) j := by
    intro L j
    have hT : Polynomial.C (C μ) * M.core.Tt ℝ L = M.core.Tt ℝ (fun a => C μ * L a) := by
      unfold Core.Tt
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.C_mul]
      ring
    rw [Core.Tcoef, Core.Tcoef, ← hT, Polynomial.coeff_C_mul]
  have e1 : (fun a => C μ * M.Mvec ℝ e a) = lin ℝ (μ • e) (μ * (4 * M.c / M.d)) := by
    funext a
    simp only [Mvec, lin, Algebra.algebraMap_self, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
      C_mul]
    ring
  obtain ⟨-, h2⟩ := h11 β (μ • e) (μ * (4 * M.c / M.d)) hβ (fun j => by
    rw [mapField_real, hval j, hlin, e1])
  have : 4 * M.c / M.d ≠ 0 := div_ne_zero (mul_ne_zero four_ne_zero hc) hd
  exact mul_ne_zero hμ this h2

/-- `(11-rat)[ℝ] ⇒ (11-loc)`, by RAT and FR. -/
theorem R11loc_of_R11rat (hFR : M.core.FR) (h : M.R11rat ℝ) : M.R11loc := by
  intro O hO hne Φ hΦ l α hval
  obtain ⟨Δ, N, -, hcl, hv, -⟩ := exists_closedForm_of_fderiv (M.fieldFullRank_real hFR)
    (fun j => M.core.Tcoef ℝ (lin ℝ l α) j) hO hne hΦ hval
  exact h _ l α hcl fun j => by rw [mapField_real]; exact hv j

/-- LOG + RAT: if `dφ(X_t) = −T_t(M) φ` on an open set where `φ` is `C²`, then `φ` vanishes
there (under `(11-rat)[ℝ]`). -/
theorem eq_zero_of_log (hFR : M.core.FR) (h11 : M.R11rat ℝ) (hc : M.c ≠ 0) (hd : M.d ≠ 0)
    (e : Fin d₂ → ℝ) {O : Set (Ix → ℝ)} (hO : IsOpen O) {φ : (Ix → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ O)
    (hval : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (M.core.field j) x) =
      -(eval x (M.core.Tcoef ℝ (M.Mvec ℝ e) j)) * φ x) :
    ∀ x ∈ O, φ x = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x₀, hx₀, hφx₀⟩ := hne
  set O₀ := O ∩ φ ⁻¹' {y | y ≠ 0}
  have hO₀ : IsOpen O₀ :=
    hφ.continuousOn.isOpen_inter_preimage hO isOpen_ne
  have hφ₀ : ContDiffOn ℝ 2 φ O₀ := hφ.mono Set.inter_subset_left
  have hlog : ContDiffOn ℝ 2 (fun y => Real.log (φ y)) O₀ :=
    hφ₀.log fun y hy => hy.2
  have hlogval : ∀ j, ∀ x ∈ O₀, fderiv ℝ (fun y => Real.log (φ y)) x
      (polyEval (M.core.field j) x) = eval x (C (-1) * M.core.Tcoef ℝ (M.Mvec ℝ e) j) := by
    intro j x hx
    have hdx : DifferentiableAt ℝ φ x :=
      (hφ₀.differentiableOn (by norm_num)).differentiableAt (hO₀.mem_nhds hx)
    rw [(hdx.hasFDerivAt.log hx.2).fderiv]
    change (φ x)⁻¹ • (fderiv ℝ φ x) _ = _
    rw [smul_eq_mul, hval j x hx.1, eval_mul, eval_C]
    have hx2 : φ x ≠ 0 := hx.2
    field_simp
  obtain ⟨Δ, N, -, hcl, hv, -⟩ := exists_closedForm_of_fderiv (M.fieldFullRank_real hFR)
    (fun j => C (-1) * M.core.Tcoef ℝ (M.Mvec ℝ e) j) hO₀ ⟨x₀, hx₀, hφx₀⟩ hlog hlogval
  exact M.not_closed_Mvec h11 hc hd e (by norm_num) _ hcl hv

/-- **Lemma (12-forms) (a)**: `FR`, `(11-rat)[ℝ]` and `(12-rat)[ℝ]` give `(12-loc)`
(`c ≠ 0`, `d ≠ 0`). -/
theorem R12loc_of_R12rat (hFR : M.core.FR) (h11 : M.R11rat ℝ) (h12 : M.R12rat ℝ)
    (hc : M.c ≠ 0) (hd : M.d ≠ 0) : M.R12loc := by
  intro O hO hne φ hφ e l hval
  have hX := M.fieldFullRank_real hFR
  set A : ℕ → MvPolynomial Ix ℝ := fun j => M.core.Tcoef ℝ (fun a => C (l a)) j
  set B : ℕ → MvPolynomial Ix ℝ := fun j => -M.core.Tcoef ℝ (M.Mvec ℝ e) j
  have hgen : ∀ j, ∀ x ∈ O, fderiv ℝ φ x (polyEval (M.core.field j) x) =
      eval x (A j) + eval x (B j) * φ x := by
    intro j x hx
    have := hval j x hx
    simp only [A, B, eval_neg]
    linarith
  have hl : l = 0 := by
    rcases aff_rat hX A B hO hne hφ hgen with ⟨U, hUO, hUo, hUne, p, q, hpq⟩ | ⟨β, hβ, hβv⟩
    · -- `φ = p/q` on `U`: the rational function `p/q` satisfies the hypothesis of `(12-rat)`
      obtain ⟨x₁, hx₁⟩ := hUne
      have hq : q ≠ 0 := fun h0 => (hpq x₁ hx₁).1 (by rw [h0, map_zero])
      have hιq : algebraMap _ 𝔽 q ≠ 0 := by
        rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      have hpoly : ∀ j, polyDeriv (M.core.field j) p * q - p * polyDeriv (M.core.field j) q +
          M.core.Tcoef ℝ (M.Mvec ℝ e) j * p * q - A j * q * q = 0 := by
        intro j
        refine eq_zero_of_eval_eq_zero_on_open hUo ⟨x₁, hx₁⟩ fun x hx => ?_
        obtain ⟨hqx, hφx⟩ := hpq x hx
        have hpe : (fun y => eval y p) =ᶠ[nhds x] fun y => φ y * eval y q := by
          filter_upwards [hUo.mem_nhds hx] with y hy
          obtain ⟨hqy, hφy⟩ := hpq y hy
          rw [hφy, div_mul_cancel₀ _ hqy]
        have hdφ : DifferentiableAt ℝ φ x :=
          (hφ.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds (hUO hx))
        have hprod : HasFDerivAt (fun y => φ y * eval y q)
            (φ x • evalFDeriv q x + eval x q • fderiv ℝ φ x) x :=
          hdφ.hasFDerivAt.mul (hasFDerivAt_eval q x)
        have hDp : eval x (polyDeriv (M.core.field j) p) =
            φ x * eval x (polyDeriv (M.core.field j) q) +
              eval x q * fderiv ℝ φ x (polyEval (M.core.field j) x) := by
          rw [← evalFDeriv_polyEval, ← fderiv_eval, (hpe.fderiv_eq (𝕜 := ℝ)), hprod.fderiv,
            ← evalFDeriv_polyEval]
          simp
        have hv := hval j x (hUO hx)
        have hpx : eval x p = φ x * eval x q := by rw [hφx, div_mul_cancel₀ _ hqx]
        simp only [map_sub, map_add, map_mul, A]
        rw [hDp, hpx]
        linear_combination (eval x q) ^ 2 * hv
      obtain ⟨ψ, hψdef⟩ : ∃ ψ : 𝔽, ψ = algebraMap _ 𝔽 p / algebraMap _ 𝔽 q := ⟨_, rfl⟩
      have hψq : ψ * algebraMap _ 𝔽 q = algebraMap _ 𝔽 p := by
        rw [hψdef]; exact div_mul_cancel₀ _ hιq
      obtain ⟨hl0, -⟩ := h12 ψ e l fun j => by
        have hD := congrArg (fieldDeriv (polyField (M.core.field j))) hψq
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, fieldDeriv_polyField_algebraMap,
          fieldDeriv_polyField_algebraMap] at hD
        have hP := congrArg (algebraMap (MvPolynomial Ix ℝ) 𝔽) (hpoly j)
        simp only [map_sub, map_add, map_mul, map_zero] at hP
        rw [← hψq] at hP
        rw [mapField_real]
        have hsq : algebraMap _ 𝔽 q * algebraMap _ 𝔽 q ≠ 0 := mul_ne_zero hιq hιq
        apply mul_left_cancel₀ hsq
        simp only [A] at hP
        linear_combination hP + algebraMap _ 𝔽 q * hD
      simpa using hl0
    · exfalso
      exact M.not_closed_Mvec h11 hc hd e (μ := -1) (by norm_num) β hβ fun j => by
        rw [hβv j]
        simp [B]
  refine ⟨hl, M.eq_zero_of_log hFR h11 hc hd e hO hφ fun j x hx => ?_⟩
  have := hval j x hx
  have hA : eval x (M.core.Tcoef ℝ (fun a => C (l a)) j) = 0 := by
    simp only [hl, Pi.zero_apply, map_zero]
    simp [Core.Tcoef, Core.Tt]
  rw [hA] at this
  linarith

end ColModel

end Model

end Heavy

end ConservationLaws
