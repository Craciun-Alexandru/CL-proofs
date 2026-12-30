/-
Lemma (12-forms) (b) of the blueprint, the direction used by the width induction: the lift
system `Σ_e` of (12) has full rank.

Blueprint `polynomial-heavy`, §5.2, Lemma (12-forms) (b); consumed in
§6.5 (`n = 2`). Model and statements: `Heavy/Model.lean`.

* *The `w`-part* (`exists_base_full`): the base `X_t + (w/2) T_t(M) ∂_w` is the gauged lift (GL,
  `g(w) = w/2`) of the translation lift `X_t + T_t(M) ∂_τ`; if the latter were deficient, TL
  would give a local primitive `Φ` with `dΦ(X_t) = μ T_t(M)`, `μ ≠ 0`, excluded by `(11-loc)`.
* *The `z`-part* (`R12lift_of`): if `Σ_e` were deficient, TL over the base gives `Ψ` with
  `dΨ(X_t + (w/2)T_t(M)∂_w) = w² T_t(l)`, `l ≠ 0`; RAT makes it a closed rational form `η` on
  `ℝ(θ, w)`. Instead of the blueprint's Euler-field argument, the Laurent coefficient of `w²`
  (Lemma LAU-1, `laurent_coeff_two`) gives directly `X_tφ + T_t(M)φ = T_t(l)` with
  `φ = ρ₁/2 ∈ ℝ(θ)` (`ρ = η_w`), and `(12-rat)[ℝ]` gives `l = 0`.

So the statement proved is `FR ∧ (11-loc) ∧ (12-rat)[ℝ] ⇒ (12-lift)[e]` (with `c ≠ 0`, `d ≠ 0`);
by Lemma (12-forms) (a) (`Heavy/Forms.lean`) `(12-rat)[ℝ]` is the form produced by the
induction. The converse `(12-lift) ⇒ (12-loc)` is not formalized (it is not used).

Also `R11lift_of`: `FR ∧ (11-loc) ⇒ (11-lift)` (TL; the converse is not formalized).
-/
import ConservationLaws.Heavy.Forms
import ConservationLaws.Lift.TL
import ConservationLaws.ForMathlib.LaurentOption

namespace ConservationLaws

namespace Heavy

namespace Model

open MvPolynomial Module
open scoped ContDiff

/-! ### `T_t` is linear in `L` -/

namespace Core

variable {m d₂ : ℕ} {Q : Type} (M : Core m d₂ Q) (k : Type) [Field k] [Algebra ℝ k]

theorem Tt_single (a : Fin d₂) :
    M.Tt k (Pi.single a 1) = Polynomial.X * Polynomial.map (MvPolynomial.map (algebraMap ℝ k))
      (M.subst (pderiv (Sum.inl a) M.F)) := by
  unfold Tt
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem Tcoef_eq_sum (L : Fin d₂ → MvPolynomial (Idx m d₂ Q) k) (j : ℕ) :
    M.Tcoef k L j = ∑ a, M.Tcoef k (Pi.single a 1) j * L a := by
  have h : M.Tt k L = ∑ a, M.Tt k (Pi.single a 1) * Polynomial.C (L a) := by
    simp only [Tt_single]
    unfold Tt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Tcoef, h, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_C, Tcoef]

end Core

/-! ### The Laurent coefficient of `w²` -/

section Laurent

variable {σ : Type} [Fintype σ]

local notation "𝔽" => FractionRing (MvPolynomial σ ℝ)
local notation "𝔽o" => FractionRing (MvPolynomial (Option σ) ℝ)

omit [Fintype σ] in
theorem optionLaurent_rename_some (p : MvPolynomial σ ℝ) :
    optionLaurent σ ℝ (algebraMap _ 𝔽o (rename some p)) = HahnSeries.C (algebraMap _ 𝔽 p) := by
  rw [← optionIncl_algebraMap, optionLaurent_optionIncl]

/-- **The coefficient of `w²`.** Let `η` be a closed form over `ℝ(θ, w)` (`w = none`) with
`η(Ŷ) = w² G` for the field `Ŷ = A + (w/2) B ∂_w`, where `A` and `B, G` do not involve `w`. Then
`φ := ρ₁/2`, `ρ = η_w`, satisfies `Aφ + Bφ = G` over `ℝ(θ)`. -/
theorem laurent_coeff_two {η : Option σ → 𝔽o} (hη : IsClosedForm η) (A : σ → MvPolynomial σ ℝ)
    (B G : MvPolynomial σ ℝ)
    (h : η none * algebraMap _ 𝔽o (C (1 / 2) * X none * rename some B) +
        ∑ i, η (some i) * algebraMap _ 𝔽o (rename some (A i)) =
      algebraMap _ 𝔽o (X none ^ 2 * rename some G)) :
    fieldDeriv (polyField A) ((optionLaurent σ ℝ (η none)).coeff 1 / 2) +
        algebraMap _ 𝔽 B * ((optionLaurent σ ℝ (η none)).coeff 1 / 2) = algebraMap _ 𝔽 G := by
  have h2 := congrArg (fun f => (optionLaurent σ ℝ f).coeff 2) h
  simp only [map_add, map_mul, map_sum, map_pow, optionLaurent_rename_some] at h2
  have hX : optionLaurent σ ℝ (algebraMap _ 𝔽o (X none : MvPolynomial (Option σ) ℝ)) =
      HahnSeries.single 1 1 := optionLaurent_X_none
  have hC : optionLaurent σ ℝ (algebraMap _ 𝔽o (C (1 / 2 : ℝ) : MvPolynomial (Option σ) ℝ)) =
      HahnSeries.C (algebraMap ℝ 𝔽 (1 / 2)) := by
    rw [optionLaurent_algebraMap, optionToLaurentPoly_C]
  rw [hX, hC] at h2
  have e1 : HahnSeries.C (algebraMap ℝ 𝔽 (1 / 2)) * HahnSeries.single (1 : ℤ) (1 : 𝔽) *
      HahnSeries.C (algebraMap _ 𝔽 B) =
      HahnSeries.single 1 (algebraMap ℝ 𝔽 (1 / 2) * algebraMap _ 𝔽 B) := by
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single]
  have e2 : HahnSeries.single (1 : ℤ) (1 : 𝔽) ^ 2 * HahnSeries.C (algebraMap _ 𝔽 G) =
      HahnSeries.single 2 (algebraMap _ 𝔽 G) := by
    simp [HahnSeries.C_apply, HahnSeries.single_mul_single, pow_two]
  rw [e1, e2, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_same] at h2
  have e3 : (optionLaurent σ ℝ (η none) * HahnSeries.single 1 (algebraMap ℝ 𝔽 (1 / 2) * algebraMap _ 𝔽 B)).coeff 2
      = (optionLaurent σ ℝ (η none)).coeff 1 * (algebraMap ℝ 𝔽 (1 / 2) * algebraMap _ 𝔽 B) := by
    rw [show (2 : ℤ) = 1 + 1 by norm_num, HahnSeries.coeff_mul_single_add]
  have e4 : ∀ i, (optionLaurent σ ℝ (η (some i)) * HahnSeries.C (algebraMap _ 𝔽 (A i))).coeff 2 =
      (optionLaurent σ ℝ (η (some i))).coeff 2 * algebraMap _ 𝔽 (A i) := by
    intro i
    rw [HahnSeries.C_apply, show (2 : ℤ) = 2 + 0 by norm_num, HahnSeries.coeff_mul_single_add,
      add_zero]
  rw [e3, Finset.sum_congr rfl fun i _ => e4 i] at h2
  have hgrad := hη.laurent_coeff_eq_grad (j := 2) (by norm_num)
  have hg : ∀ i, (optionLaurent σ ℝ (η (some i))).coeff 2 = fracPderiv ℝ i ((optionLaurent σ ℝ (η none)).coeff 1 / 2) := by
    intro i
    have := congrFun hgrad i
    simp only [fracGrad] at this
    rw [this]
    norm_num
  simp only [hg] at h2
  rw [fieldDeriv_apply]
  simp only [polyField_apply]
  have h12 : algebraMap ℝ 𝔽 (1 / 2) = 1 / 2 := by simp [map_ofNat]
  rw [h12] at h2
  rw [Finset.sum_congr rfl fun i _ => mul_comm (algebraMap _ 𝔽 (A i)) _]
  linear_combination h2

end Laurent


/-! ### The `w`-part and the `z`-part -/

/-- The splitting `ℝ^{Option σ} ≃ ℝ^σ × ℝ` (`w = none`). -/
noncomputable def optEquiv (σ : Type) [Fintype σ] : (Option σ → ℝ) ≃L[ℝ] (σ → ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (fun i => x (some i), x none)
      invFun := fun p o => Option.elim o p.2 p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by funext o; cases o <;> rfl
      right_inv := fun _ => rfl }


namespace ColModel

variable {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (M : ColModel m d₂ Y)

local notation "Ix" => Idx m d₂ (Fin d₂ ⊕ Y)

/-- **The `w`-part of Lemma (12-forms) (b)**: under `FR` and `(11-loc)` (`c ≠ 0`, `d ≠ 0`),
the base `X_t + (w/2) T_t(M) ∂_w` has full rank at a point with `w ≠ 0`. -/
theorem exists_base_full (hFR : M.core.FR) (h11 : M.R11loc) (hc : M.c ≠ 0) (hd : M.d ≠ 0)
    (e : Fin d₂ → ℝ) :
    ∃ x₁ : Option Ix → ℝ, x₁ none ≠ 0 ∧
      lieDim (fun j : ℕ => polyEval (M.baseField e j)) x₁ = Fintype.card (Option Ix) := by
  set Xs : ℕ → (Ix → ℝ) → (Ix → ℝ) := fun j => polyEval (M.core.field j)
  set φ : ℕ → (Ix → ℝ) → ℝ := fun j b => eval b (M.core.Tcoef ℝ (M.Mvec ℝ e) j)
  have hX : ∀ j, ContDiff ℝ ∞ (Xs j) := fun j => contDiff_polyEval _
  have hφ : ∀ j, ContDiff ℝ ∞ (φ j) := fun j => contDiff_eval _
  obtain ⟨x₀, hx₀⟩ := hFR
  obtain ⟨Z, -, hZk, hdet⟩ := exists_frame_of_lieDim_eq hx₀
  set O := {b : Ix → ℝ | eval b (Matrix.of Z).det ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hfull : ∀ b ∈ O, lieDim Xs b = finrank ℝ (Ix → ℝ) := by
    intro b hb
    rw [Module.finrank_fintype_fun_eq_card]
    exact lieDim_eq_of_frame Z (fun a => by simpa only [mapField_real] using hZk ℝ a) hb
  have hT : ∃ b ∈ O, lieDim (LiftTL.transLift Xs φ) (b, 0) = Fintype.card Ix + 1 := by
    by_contra hno
    push Not at hno
    have hdef : ∀ b ∈ O, lieDim (LiftTL.transLift Xs φ) (b, 0) <
        finrank ℝ (Ix → ℝ) + finrank ℝ ℝ := by
      intro b hb
      have hle : lieDim (LiftTL.transLift Xs φ) (b, 0) ≤ finrank ℝ ((Ix → ℝ) × ℝ) :=
        Submodule.finrank_le _
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hle
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_self]
      exact lt_of_le_of_ne hle (hno b hb)
    obtain ⟨O', -, hne', hO', l, hl, Φ, hΦ, hΦv⟩ :=
      LiftTL.exists_primitive_gen hX hφ hO ⟨x₀, hdet⟩ hfull hdef
    have hl1 : l 1 ≠ 0 := fun h0 => hl (ContinuousLinearMap.ext_ring h0)
    have hlr : ∀ r : ℝ, l r = r * l 1 := fun r => by
      rw [← smul_eq_mul, ← l.map_smul, smul_eq_mul, mul_one]
    obtain ⟨-, h2⟩ := h11 O' hO' hne' (fun b => (l 1)⁻¹ * Φ b)
      ((contDiffOn_const.mul hΦ).of_le (by norm_num)) e (4 * M.c / M.d) fun j x hx => by
        have hdx : DifferentiableAt ℝ Φ x :=
          (hΦ.differentiableOn (by norm_num)).differentiableAt (hO'.mem_nhds hx)
        rw [fderiv_const_mul hdx]
        change (l 1)⁻¹ • fderiv ℝ Φ x (Xs j x) = _
        rw [hΦv j x hx, hlr (φ j x), smul_eq_mul, ← Mvec_real]
        field_simp
        rfl
    exact div_ne_zero (mul_ne_zero four_ne_zero hc) hd h2
  obtain ⟨b, -, hbT⟩ := hT
  refine ⟨(optEquiv Ix).symm (b, 1), one_ne_zero, ?_⟩
  set g : ℝ → ℝ := fun τ => 1 / 2 * τ
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul contDiff_id
  have hG : ∀ j, ContDiff ℝ ∞ (LiftTL.gaugeLift Xs φ g j) := fun j =>
    ((hX j).comp contDiff_fst).prodMk ((hg.comp contDiff_snd).mul ((hφ j).comp contDiff_fst))
  have hY : ∀ j, ContDiff ℝ ∞ (polyEval (M.baseField e j)) := fun j => contDiff_polyEval _
  have hrel : ∀ j x, optEquiv Ix (polyEval (M.baseField e j) x) =
      LiftTL.gaugeLift Xs φ g j (optEquiv Ix x + 0) := by
    intro j x
    rw [add_zero]
    refine Prod.ext (funext fun i => ?_) ?_
    · change eval x (rename some (M.core.field j i)) = eval (fun i => x (some i)) (M.core.field j i)
      rw [eval_rename]
      rfl
    · change eval x (C (1 / 2) * X none * rename some (M.core.Tcoef ℝ (M.Mvec ℝ e) j)) =
        1 / 2 * x none * eval (fun i => x (some i)) (M.core.Tcoef ℝ (M.Mvec ℝ e) j)
      rw [eval_mul, eval_mul, eval_C, eval_X, eval_rename]
      rfl
  have e1 := lieDim_eq_of_equiv (optEquiv Ix) 0 hY hG hrel ((optEquiv Ix).symm (b, 1))
  rw [ContinuousLinearEquiv.apply_symm_apply, add_zero] at e1
  rw [← e1, LiftTL.lieDim_gaugeLift_eq hX hφ hg (show g 1 ≠ 0 by norm_num [g])]
  have hTd : ∀ j, ContDiff ℝ ∞ (LiftTL.transLift Xs φ j) := LiftTL.contDiff_transLift hX hφ
  have e2 := lieDim_eq_of_equiv (ContinuousLinearEquiv.refl ℝ ((Ix → ℝ) × ℝ))
    ((0 : Ix → ℝ), (1 : ℝ)) hTd hTd (fun k p => by simp [LiftTL.transLift]) (b, 0)
  simp only [ContinuousLinearEquiv.refl_apply, Prod.mk_add_mk, add_zero, zero_add] at e2
  rw [e2, hbT, Fintype.card_option]


/-- **Lemma (12-forms) (b)**, the direction used in §6.5: under `FR`, `(11-loc)` and
`(12-rat)[ℝ]` (`c ≠ 0`, `d ≠ 0`), the lift system `Σ_e` of (12) has full rank `N + 1 + d₂` at a
point with `w ≠ 0`. -/
theorem R12lift_of (hFR : M.core.FR) (h11 : M.R11loc) (h12 : M.R12rat ℝ) (hc : M.c ≠ 0)
    (hd : M.d ≠ 0) (e : Fin d₂ → ℝ) : M.R12lift e := by
  obtain ⟨x₁, hx₁w, hx₁⟩ := M.exists_base_full hFR h11 hc hd e
  set Yb : ℕ → (Option Ix → ℝ) → (Option Ix → ℝ) := fun j => polyEval (M.baseField e j)
  have hY : ∀ j, ContDiff ℝ ∞ (Yb j) := fun j => contDiff_polyEval _
  have hψ : ∀ j, ContDiff ℝ ∞ (M.sigmaVert j) := fun j =>
    contDiff_pi.2 fun a => contDiff_eval _
  obtain ⟨Z, -, hZk, hdet⟩ := exists_frame_of_lieDim_eq hx₁
  set O := {x : Option Ix → ℝ | x none ≠ 0 ∧ eval x (Matrix.of Z).det ≠ 0}
  have hO : IsOpen O := (isOpen_ne_fun (continuous_apply none) continuous_const).inter
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hfull : ∀ x ∈ O, lieDim Yb x = finrank ℝ (Option Ix → ℝ) := by
    intro x hx
    rw [Module.finrank_fintype_fun_eq_card]
    exact lieDim_eq_of_frame Z (fun a => by simpa only [mapField_real] using hZk ℝ a) hx.2
  by_contra hno
  have hdef : ∀ x ∈ O, lieDim (LiftTL.transLift Yb M.sigmaVert) (x, 0) <
      finrank ℝ (Option Ix → ℝ) + finrank ℝ (Fin d₂ → ℝ) := by
    intro x hx
    have hle : lieDim (LiftTL.transLift Yb M.sigmaVert) (x, 0) ≤
        finrank ℝ ((Option Ix → ℝ) × (Fin d₂ → ℝ)) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hle
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    refine lt_of_le_of_ne hle fun heq => hno ⟨x, 0, hx.1, ?_⟩
    rw [heq, Fintype.card_option, Fintype.card_fin]
  obtain ⟨O', -, hne', hO', l, hl, Φ, hΦ, hΦv⟩ :=
    LiftTL.exists_primitive_gen hY hψ hO ⟨x₁, hx₁w, hdet⟩ hfull hdef
  set lv : Fin d₂ → ℝ := fun a => l (Pi.single a 1)
  have hlv : ∀ v : Fin d₂ → ℝ, l v = ∑ a, v a * lv a := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hval : ∀ j, ∀ x ∈ O', fderiv ℝ Φ x (polyEval (M.baseField e j) x) =
      eval x (X none ^ 2 * rename some (M.core.Tcoef ℝ (fun a => C (lv a)) j)) := by
    intro j x hx
    rw [hΦv j x hx, hlv, M.core.Tcoef_eq_sum ℝ (fun a => C (lv a)) j, map_sum (rename some),
      Finset.mul_sum, map_sum (eval x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sigmaVert, map_mul, map_pow, rename_C, eval_C, eval_X]
    ring
  have hYfull : FieldFullRank (fun j : ℕ => polyField (M.baseField e j)) := by
    simpa only [mapField_real] using fieldFullRank_of_lieDim_eq hx₁ ℝ
  obtain ⟨Δ, N, -, hcl, hv, -⟩ := exists_closedForm_of_fderiv hYfull _ hO' hne'
    (hΦ.of_le (by norm_num)) hval
  have hlap := fun j => laurent_coeff_two hcl (fun i => M.core.field j i)
    (M.core.Tcoef ℝ (M.Mvec ℝ e) j) (M.core.Tcoef ℝ (fun a => C (lv a)) j) (by
      have := hv j
      simp only [dotProduct, Fintype.sum_option, polyField_apply] at this
      exact this)
  obtain ⟨hlv0, -⟩ := h12 _ e lv fun j => by
    rw [mapField_real]
    exact hlap j
  apply hl
  ext v
  rw [hlv, hlv0]
  simp


/-- **`(11-loc) ⇒ (11-lift)`** (by TL and FR): the lift system of (11) has full rank. -/
theorem R11lift_of (hFR : M.core.FR) (h11 : M.R11loc) : M.R11lift := by
  set Xs : ℕ → (Ix → ℝ) → (Ix → ℝ) := fun j => polyEval (M.core.field j)
  have hX : ∀ j, ContDiff ℝ ∞ (Xs j) := fun j => contDiff_polyEval _
  have hψ : ∀ j, ContDiff ℝ ∞ (M.lift11Vert j) := fun j =>
    contDiff_pi.2 fun o => by cases o <;> exact contDiff_eval _
  obtain ⟨x₀, hx₀⟩ := hFR
  obtain ⟨Z, -, hZk, hdet⟩ := exists_frame_of_lieDim_eq hx₀
  set O := {b : Ix → ℝ | eval b (Matrix.of Z).det ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hfull : ∀ b ∈ O, lieDim Xs b = finrank ℝ (Ix → ℝ) := by
    intro b hb
    rw [Module.finrank_fintype_fun_eq_card]
    exact lieDim_eq_of_frame Z (fun a => by simpa only [mapField_real] using hZk ℝ a) hb
  by_contra hno
  have hdef : ∀ b ∈ O, lieDim (LiftTL.transLift Xs M.lift11Vert) (b, 0) <
      finrank ℝ (Ix → ℝ) + finrank ℝ (Option (Fin d₂) → ℝ) := by
    intro b hb
    have hle : lieDim (LiftTL.transLift Xs M.lift11Vert) (b, 0) ≤
        finrank ℝ ((Ix → ℝ) × (Option (Fin d₂) → ℝ)) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hle
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    refine lt_of_le_of_ne hle fun heq => hno ⟨(b, 0), ?_⟩
    rw [heq, Fintype.card_option, Fintype.card_fin]
    ring
  obtain ⟨O', -, hne', hO', l, hl, Φ, hΦ, hΦv⟩ :=
    LiftTL.exists_primitive_gen hX hψ hO ⟨x₀, hdet⟩ hfull hdef
  set lv : Fin d₂ → ℝ := fun a => l (Pi.single (some a) 1)
  set l0 : ℝ := l (Pi.single none 1)
  have hlv : ∀ v : Option (Fin d₂) → ℝ, l v = v none * l0 + ∑ a, v (some a) * lv a := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum, Fintype.sum_option]
    have e : ∀ o, l ((v o) • fun j => if o = j then (1 : ℝ) else 0) = v o * l (Pi.single o 1) := by
      intro o
      rw [map_smul, smul_eq_mul]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [e none]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => e (some a))
  obtain ⟨hlv0, hl00⟩ := h11 O' hO' hne' Φ (hΦ.of_le (by norm_num)) lv l0 fun j x hx => by
    rw [hΦv j x hx, hlv]
    simp only [lift11Vert]
    rw [M.core.Tcoef_eq_sum ℝ (lin ℝ lv l0) j, M.core.Tcoef_eq_sum ℝ (Uvec ℝ) j,
      map_sum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [lin, Uvec, map_mul, map_add, eval_C]
    ring
  apply hl
  ext v
  rw [hlv, hl00, hlv0]
  simp

end ColModel

end Model

end Heavy

end ConservationLaws
