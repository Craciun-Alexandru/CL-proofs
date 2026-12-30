/-
**(12-rat)[k] at `m = 1`, `n = 2`** (blueprint `polynomial-heavy` §6.4), for every field `k ⊇ ℝ`.

The hypothesis `X_tφ + T_t(M)φ = T_t(l)` is the identity `dφ(X_t) = T_t(l) − T_t(M)φ`; the
substitution `t = (s − c) r^n` (`laurent_identity12`) and the coefficient of `r^j`
(`oneCoeff12`) give the equation `Eq12` for the Laurent coefficients `Φ_j` of `φ`, and
`oneNeuron12_steps` gives `l = 0`. Step 4: if `φ ≠ 0`, LOG gives a closed form with values
`−T_t(M) = T_t(−e − (4c/d)U)`, and (11-rat) (`r11rat`) gives `c = 0`, a contradiction.

Hypotheses on the rest, over `k`: FAST, NZ in the form `J ≠ 0` and `l·J ≠ 0` for `l ≠ 0`
(linear independence of the `J_m`, blueprint `polynomial-heavy` §3.4), and the full rank of `Y_s`.
-/
import ConservationLaws.Heavy.OneNeuron11
import ConservationLaws.Heavy.OneNeuron12Steps

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset AnVar Model

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {k : Type} [Field k] [Algebra ℝ k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)
local notation "𝔽" => FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar (Fin d₂) Y) k) (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k))

variable (M : ColModel 1 d₂ Y) (hd : algebraMap ℝ k M.d ≠ 0)

/-- `T_t(L)` at `t = (s − c) r^n`, for `L` whose expansion is constant in `r`. -/
theorem eval_Tt (L : Fin d₂ → MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k)
    (L' : Fin d₂ → MvPolynomial (AnVar (Fin d₂) Y) k)
    (hL : ∀ a, oneι hd (algebraMap _ 𝔽 (L a)) = HahnSeries.C (ι₀ (L' a))) (s : k) :
    Polynomial.eval₂ (oneι hd) (oneTau M s) (Polynomial.map (algebraMap _ 𝔽) (M.core.Tt k L)) =
      HahnSeries.single (M.n : ℤ) (ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) L' s)) := by
  rw [Polynomial.eval₂_map, Core.Tt, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
  have hψ : ∀ p, Polynomial.eval₂ (((oneι hd).comp (algebraMap _ _)).comp
      (MvPolynomial.map (algebraMap ℝ k))) (oneTau M s) p = onePsi M hd s p := fun p => rfl
  simp only [hψ, onePsi_subst, map_pderiv_core_inl, RingHom.coe_comp, Function.comp_apply, hL]
  simp only [← map_mul (HahnSeries.C (R := 𝕃) (Γ := ℤ))]
  rw [← map_sum (HahnSeries.C (R := 𝕃) (Γ := ℤ)), oneTau,
    show ∀ z : 𝕃, HahnSeries.C z = HahnSeries.single (0 : ℤ) z from fun _ => rfl,
    HahnSeries.single_mul_single, add_zero, pForce_eq]
  congr 1
  simp only [map_mul, map_sum, algebraMap_C_frac, map_sub]

/-- The coefficient of `r^j` of `Σ_i ι(ω_i) ι(X_t)_i`: `w_j(Y_s) + n u_{j−1} P_s(B)`. -/
theorem oneCoeff_lhs (hn : 1 ≤ M.n)
    (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
    (j : ℤ) (s : k) :
    (∑ i, oneι hd (ω i) * onePsi M hd s (coeffPderiv i (M.core.subst M.core.F))).coeff j =
      (fun v => (oneW M hd ω (some v)).coeff j) ⬝ᵥ
        polyField (anField (Fk M) 1 (algebraMap ℝ k M.d ^ 2) s) +
      (M.n : 𝕃) * (oneW M hd ω none).coeff (j - 1) *
        ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) (fun m => X (B m)) s) := by
  rw [sum_idx]
  simp only [oneι_eq_oneForm hd, onePsi_field_iv M hd hn, onePsi_field_iW, onePsi_field_iU,
    onePsi_field_iy, HahnSeries.coeff_add, HahnSeries.coeff_sum, coeff_C_mul_mul_C,
    coeff_C_mul_mul_single, oneEquiv_iv, oneEquiv_iW, oneEquiv_iU, oneEquiv_iy]
  have s1 : oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (iv 0) = 1 := rfl
  have s2 : ∀ a, oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (iW 0 a) = 1 := fun _ => rfl
  have s3 : ∀ a : Fin d₂, oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (ColModel.iU a) =
    (algebraMap ℝ k M.d)⁻¹ := fun _ => rfl
  have s4 : ∀ l : Y, oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d)
    (ColModel.iy (m := 1) (d₂ := d₂) l) = 1 := fun _ => rfl
  simp only [s1, s2, s3, s4, inv_one, inv_inv, map_one, one_mul]
  rw [dotProduct, sum_anVar, pForce_eq]
  simp only [polyField, anField, Sum.elim_inl, Sum.elim_inr, map_mul, map_sum, algebraMap_C_frac,
    one_mul, oneW, mul_sum, map_pow, map_sub, map_natCast]
  simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  ring

/-- The multiplier `M = (4c/d) U + e` after `U = D/d`. -/
def mvec' (e : Fin d₂ → k) : Fin d₂ → MvPolynomial (AnVar (Fin d₂) Y) k :=
  fun a => C (algebraMap ℝ k (4 * M.c / M.d) * (algebraMap ℝ k M.d)⁻¹) * X (D a) + C (e a)

theorem oneι_Mvec (e : Fin d₂ → k) (a : Fin d₂) :
    oneι hd (algebraMap _ 𝔽 (M.Mvec k e a)) = HahnSeries.C (ι₀ (mvec' M e a)) := by
  simp only [ColModel.Mvec, mvec', map_add, map_mul, oneι_C, oneι_X_iU, algebraMap_C_frac]
  simp only [mul_assoc]

theorem oneι_Cl (l : Fin d₂ → k) (a : Fin d₂) :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (C (l a))) =
      HahnSeries.C (ι₀ (C (l a))) := by
  rw [oneι_C, algebraMap_C_frac]

/-- **The Laurent identity of (12)**. -/
theorem laurent_identity12 (φ : 𝔽) (e l : Fin d₂ → k)
    (hid : ∀ j, fieldDeriv (polyField (mapField k (M.core.field j))) φ +
        algebraMap _ 𝔽 (M.core.Tcoef k (M.Mvec k e) j) * φ =
      algebraMap _ 𝔽 (M.core.Tcoef k (fun a => C (l a)) j)) (s : k) :
    ∑ i, oneι hd (fracGrad φ i) * onePsi M hd s (coeffPderiv i (M.core.subst M.core.F)) +
        oneι hd φ * HahnSeries.single (M.n : ℤ)
          (ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) (mvec' M e) s)) =
      HahnSeries.single (M.n : ℤ)
        (ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) (fun a => C (l a)) s)) := by
  have hpoly : ∑ i, Polynomial.C (fracGrad φ i) *
      Polynomial.map (ιF (k := k)) (coeffPderiv i (M.core.subst M.core.F)) +
      Polynomial.C φ * Polynomial.map (algebraMap _ 𝔽) (M.core.Tt k (M.Mvec k e)) =
      Polynomial.map (algebraMap _ 𝔽) (M.core.Tt k (fun a => C (l a))) := by
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun j => ?_
    have h := hid j
    rw [← fracGrad_dotProduct] at h
    simp only [dotProduct, polyField, mapField, Core.field, Core.fCoef, Core.Tcoef] at h
    simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, coeff_coeffPderiv, RingHom.coe_comp, Function.comp_apply]
    rw [← h, mul_comm φ]
  have e1 := congrArg (Polynomial.eval₂ (oneι hd) (oneTau M s)) hpoly
  rw [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, eval_Tt M hd _ _ (oneι_Mvec M hd e),
    eval_Tt M hd _ _ (oneι_Cl M hd l)] at e1
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map] at e1
  exact e1

theorem coeff_mul_single_n (W : LaurentSeries 𝕃) (n : ℤ) (x : 𝕃) (j : ℤ) :
    (W * HahnSeries.single n x).coeff j = W.coeff (j - n) * x := by
  rw [mul_comm, show j = (j - n) + n by ring, HahnSeries.coeff_single_mul_add,
    show j - n + n - n = j - n by ring, mul_comm]

/-- The transported form of `dφ` is `d(φ̃)`. -/
theorem oneForm_fracGrad (φ : 𝔽) :
    oneForm hd (fracGrad φ) = fracGrad (diagFrac oneEquiv (oneScale_ne_zero (Y := Y) hd) φ) := by
  funext o
  rw [oneForm, fracGrad_apply, fracGrad_apply]
  conv_rhs => rw [← oneEquiv.apply_symm_apply o]
  rw [fracPderiv_diagFrac]

theorem oneW_fracGrad_some (φ : 𝔽) (v : AnVar (Fin d₂) Y) (j : ℤ) :
    (oneW M hd (fracGrad φ) (some v)).coeff j = fracPderiv k v ((oneι hd φ).coeff j) := by
  rw [oneW, oneForm_fracGrad, fracGrad_apply, coeff_optionInf_fracPderiv_some]
  rfl

theorem oneW_fracGrad_none (φ : 𝔽) (j : ℤ) :
    (oneW M hd (fracGrad φ) none).coeff j = -((j - 1) • (oneι hd φ).coeff (j - 1)) := by
  rw [oneW, oneForm_fracGrad, fracGrad_apply, coeff_optionInf_fracPderiv_none]
  rfl

variable [CharZero k]

/-- The coefficient equation `Eq12` for the Laurent coefficients of `φ`. -/
theorem oneEq12 (hn : M.n = 2) (φ : 𝔽) (e l : Fin d₂ → k)
    (hid : ∀ j, fieldDeriv (polyField (mapField k (M.core.field j))) φ +
        algebraMap _ 𝔽 (M.core.Tcoef k (M.Mvec k e) j) * φ =
      algebraMap _ 𝔽 (M.core.Tcoef k (fun a => C (l a)) j)) :
    Eq12 (Fk M) (algebraMap ℝ k M.c) (algebraMap ℝ k M.d ^ 2) (fun j => (oneι hd φ).coeff j)
      l e := by
  intro j s
  have h := congrArg (fun f : LaurentSeries 𝕃 => f.coeff j) (laurent_identity12 M hd φ e l hid s)
  simp only [HahnSeries.coeff_add, coeff_mul_single_n] at h
  rw [oneCoeff_lhs M hd (by omega), oneW_fracGrad_none, hn] at h
  have hdot : fracGrad ((oneι hd φ).coeff j) =
      fun v => (oneW M hd (fracGrad φ) (some v)).coeff j := by
    funext v; rw [oneW_fracGrad_some]; rfl
  rw [hdot]
  have hM : mvec' M e = fun a => C (4 * (algebraMap ℝ k M.c / algebraMap ℝ k M.d ^ 2)) *
      X (D a) + C (e a) := by
    funext a
    simp only [mvec']
    congr 3
    rw [map_div₀, map_mul, map_ofNat]
    field_simp
  rw [hM] at h
  rw [HahnSeries.coeff_single] at h
  simp only [Nat.cast_ofNat, show j - 1 - 1 = j - 2 by ring, zsmul_eq_mul] at h
  set M'' : Fin d₂ → MvPolynomial (AnVar (Fin d₂) Y) k := fun m =>
    C (4 * (algebraMap ℝ k M.c / algebraMap ℝ k M.d ^ 2)) * X (D m) + C (e m) with hM''
  have hL : pForce (Fk M) (algebraMap ℝ k M.c) (fun m => C (2 * ((j : k) - 2)) * X (B m) - M'' m) s
      = C (2 * ((j : k) - 2)) * pForce (Fk M) (algebraMap ℝ k M.c) (fun m => X (B m)) s -
        pForce (Fk M) (algebraMap ℝ k M.c) M'' s := by
    simp only [pForce_eq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun m _ => by ring
  change _ = ι₀ (pForce (Fk M) (algebraMap ℝ k M.c)
    (fun m => C (2 * ((j : k) - 2)) * X (B m) - M'' m) s) * _ + _
  rw [hL, map_sub, map_mul, algebraMap_C_frac]
  have hcast : (algebraMap k 𝕃) (2 * ((j : k) - 2)) = 2 * ((j : 𝕃) - 2) := by
    simp only [map_mul, map_sub, map_intCast, map_ofNat]
  rw [hcast]
  push_cast at h
  split_ifs at h ⊢ <;> linear_combination h
omit [CharZero k] in
theorem Tcoef_zero (j : ℕ) : M.core.Tcoef k (fun _ => 0) j = 0 := by
  simp only [Core.Tcoef, Core.Tt, map_zero, mul_zero, sum_const_zero, Polynomial.coeff_zero]

/-- **(12-rat)[k] at `m = 1`, `n = 2`** (blueprint `polynomial-heavy` §6.4): with FAST, NZ (in the
form: `J ≠ 0` and the `J_m` linearly independent over `k`) and the full rank of the fields
`Y_s` (multipliers `(1, d²)`) for the rest `F` over `k`, `c ≠ 0` and `d ≠ 0`. -/
theorem r12rat (hn : M.n = 2) (hc : M.c ≠ 0) (hd0 : M.d ≠ 0)
    (hfast : Fast (Fk (k := k) M)) (hJ : ∃ m, shiftAt k 0 (Jg (Fk (k := k) M) m) ≠ 0)
    (hJlin : ∀ l : Fin d₂ → k, l ≠ 0 → ∑ m, C (l m) * shiftAt k 0 (Jg (Fk (k := k) M) m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField (Fk M) 1 (algebraMap ℝ k M.d ^ 2) s)) :
    M.R12rat k := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  have hd : algebraMap ℝ k M.d ≠ 0 := (map_ne_zero _).2 hd0
  intro φ e l hid
  have hl : l = 0 := oneNeuron12_steps (F := Fk M) (c := algebraMap ℝ k M.c)
    (δ := algebraMap ℝ k M.d ^ 2) ((map_ne_zero _).2 hc) (pow_ne_zero _ hd) hfast hJ hJlin hX
    ⟨(oneι hd φ).order, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj⟩
    (oneEq12 M hd hn φ e l hid)
  refine ⟨hl, ?_⟩
  subst hl
  by_contra hφ
  have h11 := r11rat M (by omega) hc hd0 hfast hJ hX
  have hval : ∀ j, (-logGrad φ) ⬝ᵥ polyField (mapField k (M.core.field j)) =
      algebraMap _ 𝔽 (M.core.Tcoef k (ColModel.lin k e (algebraMap ℝ k (4 * M.c / M.d))) j) := by
    intro j
    have hlin : ColModel.lin k e (algebraMap ℝ k (4 * M.c / M.d)) = M.Mvec k e := by
      funext a
      simp only [ColModel.lin, ColModel.Mvec]
      ring
    rw [hlin, neg_dotProduct, neg_eq_iff_eq_neg]
    refine logGrad_dotProduct_of_eq hφ ?_
    have := hid j
    simp only [Pi.zero_apply, map_zero, Tcoef_zero] at this
    rw [neg_mul, eq_neg_iff_add_eq_zero]
    exact this
  have h := (h11 _ e _ (isClosedForm_logGrad φ).neg hval).2
  rw [map_eq_zero_iff _ (algebraMap ℝ k).injective] at h
  have : (4 : ℝ) * M.c / M.d ≠ 0 := div_ne_zero (mul_ne_zero four_ne_zero hc) hd0
  exact this h

end

end OneNeuron

end Heavy

end ConservationLaws
