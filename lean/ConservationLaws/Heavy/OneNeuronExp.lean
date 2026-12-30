/-
The column model at `m = 1` in the coordinates (13) and its Laurent expansion in `r = 1/v`
(blueprint `polynomial-heavy` §6.2, §6.3 "The Laurent equations").

For the column model `M : ColModel 1 d₂ Y` over a field `k ⊇ ℝ`, with `d ≠ 0`:
* the coordinates `(v, B, D, y)` with `B = W_1`, `D = d U` are the relabelling
  `oneEquiv : Idx 1 d₂ (Fin d₂ ⊕ Y) ≃ Option (AnVar (Fin d₂) Y)` (`v ↦ none`) with the scalings
  `oneScale` (`U ↦ D/d`), a `diagFrac`;
* `oneι = optionInf ∘ diagFrac`: `k(θ) → k(B, D, y)⸨r⸩`, `v ↦ r⁻¹`;
* substituting `t = (s − c) r^n` into the identity `ω(X_t) = T_t(L)` gives, for every `s ∈ k`,
  the Laurent identity `ω(Y_s) + n r ω_v P_s(B) = r^n P_s(L)` (`oneLaurent_identity`);
* its coefficient of `r^j` is the equation (14) in the form used by `oneNeuron11_steps`.
-/
import ConservationLaws.Heavy.Model
import ConservationLaws.Heavy.OneNeuron11Steps
import ConservationLaws.ForMathlib.LaurentInf
import ConservationLaws.ForMathlib.DiagSub
import ConservationLaws.ForMathlib.MvChain
import Mathlib.RingTheory.Derivation.MapCoeffs

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset AnVar Model

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The relabelling `(v, W_1, U, y) ↦ (none, B, D, y)` of the parameters at `m = 1`. -/
def oneEquiv : Idx 1 d₂ (Fin d₂ ⊕ Y) ≃ Option (AnVar (Fin d₂) Y) where
  toFun := Sum.elim (fun _ => none)
    (Sum.elim (fun p => some (Sum.inl p.2)) (fun q => some (Sum.inr q)))
  invFun := fun o => match o with
    | none => Sum.inl 0
    | some (Sum.inl a) => Sum.inr (Sum.inl (0, a))
    | some (Sum.inr q) => Sum.inr (Sum.inr q)
  left_inv := by
    rintro (i | (⟨i, a⟩ | q))
    · rw [Fin.fin_one_eq_zero i]; rfl
    · rw [Fin.fin_one_eq_zero i]; rfl
    · rfl
  right_inv := by rintro (_ | a | q) <;> rfl

@[simp] theorem oneEquiv_iv (i : Fin 1) :
    oneEquiv (iv i : Idx 1 d₂ (Fin d₂ ⊕ Y)) = none := rfl
@[simp] theorem oneEquiv_iW (i : Fin 1) (a : Fin d₂) :
    oneEquiv (iW i a : Idx 1 d₂ (Fin d₂ ⊕ Y)) = some (B a) := rfl
@[simp] theorem oneEquiv_iU (a : Fin d₂) :
    oneEquiv (ColModel.iU (m := 1) (Y := Y) a) = some (D a) := rfl
@[simp] theorem oneEquiv_iy (l : Y) :
    oneEquiv (ColModel.iy (m := 1) (d₂ := d₂) l) = some (y l) := rfl

variable {k : Type} [Field k]

/-- The scalings: `U = D/d`, all other coordinates unchanged. -/
def oneScale (dk : k) : Idx 1 d₂ (Fin d₂ ⊕ Y) → k :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => dk⁻¹) (fun _ => 1)))

theorem oneScale_ne_zero {dk : k} (hd : dk ≠ 0) (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) :
    oneScale dk i ≠ 0 := by
  rcases i with i | (p | (a | l)) <;> simp [oneScale, hd]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)
local notation "𝔽" => FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar (Fin d₂) Y) k) (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k))

/-- The expansion `k(θ) → k(B, D, y)⸨r⸩` at `v = ∞`, `r = 1/v`, in the coordinates (13). -/
def oneι {dk : k} (hd : dk ≠ 0) :
    FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) →+*
      LaurentSeries (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)) :=
  (optionInf (AnVar (Fin d₂) Y) k).comp (diagFrac oneEquiv (oneScale_ne_zero (Y := Y) hd))

theorem optionInf_algebraMap_k {σ : Type*} (a : k) :
    optionInf σ k (algebraMap k (FractionRing (MvPolynomial (Option σ) k)) a) =
      HahnSeries.C (algebraMap k (FractionRing (MvPolynomial σ k)) a) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Option σ) k), optionInf_algebraMap,
    algebraMap_eq, optionInfPoly_C]

variable {dk : k} (hd : dk ≠ 0)

theorem oneι_algebraMap_X (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (X i)) =
      HahnSeries.C (algebraMap k 𝕃 (oneScale dk i)) * optionInfPoly (AnVar (Fin d₂) Y) k (X (oneEquiv i)) := by
  simp only [oneι, RingHom.coe_comp, Function.comp_apply, diagFrac_algebraMap, diagSub_X,
    optionInf_algebraMap, map_mul, optionInfPoly_C]

@[simp] theorem oneι_X_iv :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (X (iv 0 : Idx 1 d₂ (Fin d₂ ⊕ Y)))) = HahnSeries.single (-1) 1 := by
  rw [oneι_algebraMap_X, oneEquiv_iv, optionInfPoly_X_none]
  simp [oneScale, iv]

@[simp] theorem oneι_X_iW (a : Fin d₂) :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (X (iW 0 a : Idx 1 d₂ (Fin d₂ ⊕ Y)))) = HahnSeries.C (ι₀ (X (B a))) := by
  rw [oneι_algebraMap_X, oneEquiv_iW, optionInfPoly_X_some]
  simp [oneScale, iW]

@[simp] theorem oneι_X_iU (a : Fin d₂) :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (X (ColModel.iU (m := 1) (Y := Y) a))) =
      HahnSeries.C (algebraMap k 𝕃 dk⁻¹ * ι₀ (X (D a))) := by
  rw [oneι_algebraMap_X, oneEquiv_iU, optionInfPoly_X_some, map_mul]
  simp [oneScale, ColModel.iU, iq]

@[simp] theorem oneι_X_iy (l : Y) :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (X (ColModel.iy (m := 1) (d₂ := d₂) l))) = HahnSeries.C (ι₀ (X (y l))) := by
  rw [oneι_algebraMap_X, oneEquiv_iy, optionInfPoly_X_some]
  simp [oneScale, ColModel.iy, iq]

@[simp] theorem oneι_C (a : k) :
    oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (C a)) = HahnSeries.C (algebraMap k 𝕃 a) := by
  simp only [oneι, RingHom.coe_comp, Function.comp_apply, diagFrac_algebraMap, diagSub_C,
    optionInf_algebraMap, optionInfPoly_C]

/-- The transported form `ω̃` on `Option (AnVar)`: `ω̃_{π i} = γ_i ω_i`. -/
def oneForm (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k)) :
    Option (AnVar (Fin d₂) Y) → FractionRing (MvPolynomial (Option (AnVar (Fin d₂) Y)) k) :=
  fun o => oneScale dk (oneEquiv.symm o) •
    diagFrac oneEquiv (oneScale_ne_zero (Y := Y) hd) (ω (oneEquiv.symm o))

theorem oneι_eq_oneForm
    (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
    (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) :
    oneι hd (ω i) = HahnSeries.C (algebraMap k 𝕃 (oneScale dk i)⁻¹) *
      optionInf (AnVar (Fin d₂) Y) k (oneForm hd ω (oneEquiv i)) := by
  rw [oneForm, Equiv.symm_apply_apply, Algebra.smul_def, map_mul, optionInf_algebraMap_k,
    ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ (oneScale_ne_zero hd i), map_one,
    map_one, one_mul]
  rfl

/-! ### The coefficientwise partial derivative on `ℝ[θ][t]` -/

/-- `∂_i` applied to each coefficient of a polynomial in `t`. -/
def coeffPderiv {σ : Type*} (i : σ) :
    Derivation ℝ (Polynomial (MvPolynomial σ ℝ)) (Polynomial (MvPolynomial σ ℝ)) :=
  (PolynomialModule.equivPolynomialSelf (R := MvPolynomial σ ℝ)).toLinearMap.compDer
    (pderiv i).mapCoeffs

theorem coeff_coeffPderiv {σ : Type*} (i : σ) (p : Polynomial (MvPolynomial σ ℝ)) (j : ℕ) :
    (coeffPderiv i p).coeff j = pderiv i (p.coeff j) := rfl

@[simp] theorem coeffPderiv_C {σ : Type*} (i : σ) (x : MvPolynomial σ ℝ) :
    coeffPderiv i (Polynomial.C x) = Polynomial.C (pderiv i x) := by
  simp [coeffPderiv, Derivation.coe_comp, ← Polynomial.monomial_zero_left]

@[simp] theorem coeffPderiv_X {σ : Type*} (i : σ) :
    coeffPderiv i (Polynomial.X : Polynomial (MvPolynomial σ ℝ)) = 0 := by
  simp [coeffPderiv, Derivation.coe_comp]

theorem pderiv_rename_of_notMem_range {σ τ R : Type*} [CommRing R] {f : σ → τ} {x : τ}
    (hx : ∀ a, f a ≠ x) (p : MvPolynomial σ R) : pderiv x (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, pderiv_X_of_ne (hx j)]

/-! ### The substitution `t = (s − c) r^n` -/

section Expansion

variable [Algebra ℝ k] (M : ColModel 1 d₂ Y) (hd : algebraMap ℝ k M.d ≠ 0)

/-- `ℝ[θ] → k(B, D, y)⸨r⸩`. -/
def oneR : MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ →+*
    LaurentSeries (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)) :=
  (oneι hd).comp ((algebraMap _ (FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))).comp
    (MvPolynomial.map (algebraMap ℝ k)))

/-- `t = (s − c) r^n`. -/
def oneTau (s : k) : LaurentSeries (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)) :=
  HahnSeries.single (M.n : ℤ) (algebraMap k _ (s - algebraMap ℝ k M.c))

/-- Evaluation of a polynomial in `t` at `t = (s − c) r^n`. -/
def onePsi (s : k) : Polynomial (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) →+*
    LaurentSeries (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)) :=
  Polynomial.eval₂RingHom (oneR M hd) (oneTau M s)

/-- The values of the substitution in the coordinates (13): `Z ↦ D + sB`, `U ↦ D/d`. -/
def hvec (s : k) : Fin d₂ ⊕ (Fin d₂ ⊕ Y) → MvPolynomial (AnVar (Fin d₂) Y) k :=
  Sum.elim (fun a => X (D a) + C s * X (B a))
    (Sum.elim (fun a => C (algebraMap ℝ k M.d)⁻¹ * X (D a)) (fun l => X (y l)))

/-- The substitution map of the model. -/
def gv : Fin d₂ ⊕ (Fin d₂ ⊕ Y) → Polynomial (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) :=
  Sum.elim M.core.Zt fun q => Polynomial.C (X (iq q))

@[simp] theorem oneR_X (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) :
    oneR M hd (X i) = oneι hd (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) 𝔽 (X i)) := by
  simp [oneR]

@[simp] theorem oneR_C (x : ℝ) :
    oneR M hd (C x) = HahnSeries.C (algebraMap k 𝕃 (algebraMap ℝ k x)) := by
  simp [oneR]

theorem single_neg_one_pow_mul (n : ℕ) (x : 𝕃) :
    (HahnSeries.single (-1 : ℤ) (1 : 𝕃)) ^ n * HahnSeries.single (n : ℤ) x = HahnSeries.C x := by
  rw [HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]
  have : n • (-1 : ℤ) + n = 0 := by simp
  rw [this]; rfl

theorem Zt_eq (a : Fin d₂) : M.core.Zt a =
    Polynomial.C (C M.d * X (ColModel.iU a) + X (iW 0 a) * C M.c) +
      Polynomial.C (X (iW 0 a) * X (iv 0) ^ M.n) * Polynomial.X := by
  simp only [Core.Zt, ColModel.core, Fin.sum_univ_one, map_mul, rename_C, rename_X, map_add,
    map_pow, ColModel.iU]
  ring

theorem onePsi_C_add (s : k) (p₀ p₁ : MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) :
    onePsi M hd s (Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X) =
      oneR M hd p₀ + oneR M hd p₁ * oneTau M s := by
  simp [onePsi]

theorem onePsi_gv (s : k) (v : Fin d₂ ⊕ (Fin d₂ ⊕ Y)) :
    onePsi M hd s (gv M v) = HahnSeries.C (ι₀ (hvec M s v)) := by
  rcases v with a | a | l
  · rw [gv, Sum.elim_inl, Zt_eq, onePsi_C_add, oneTau]
    simp only [map_add, map_mul, map_pow, oneR_X, oneR_C, oneι_X_iU, oneι_X_iW, oneι_X_iv]
    rw [mul_assoc, single_neg_one_pow_mul]
    simp only [← map_mul, ← map_add, hvec, Sum.elim_inl]
    congr 1
    simp only [map_add, map_mul, algebraMap_C_frac, map_sub]
    rw [← mul_assoc, ← map_mul (algebraMap k 𝕃), mul_inv_cancel₀ hd, map_one, one_mul]
    ring
  · simp only [gv, onePsi, hvec, Sum.elim_inr, Sum.elim_inl, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, oneR_X]
    exact (oneι_X_iU hd a).trans (by rw [map_mul ι₀, algebraMap_C_frac])
  · simp only [gv, onePsi, hvec, Sum.elim_inr, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, oneR_X]
    exact oneι_X_iy hd l

theorem onePsi_subst (s : k) (G : MvPolynomial (Fin d₂ ⊕ (Fin d₂ ⊕ Y)) ℝ) :
    onePsi M hd s (M.core.subst G) =
      HahnSeries.C (ι₀ (aeval (hvec M s) (MvPolynomial.map (algebraMap ℝ k) G))) := by
  induction G using MvPolynomial.induction_on with
  | C x =>
    simp [Core.subst, onePsi, algebraMap_C_frac, Polynomial.algebraMap_apply, algebraMap_eq]
  | add p q hp hq =>
    simp only [Core.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p v hp =>
    simp only [Core.subst, map_mul, aeval_X, map_X] at hp ⊢
    rw [hp, ← gv, onePsi_gv]

/-- The chain rule for the coefficient fields: `∂_i f(t) = Σ_v (∂_v F)(Z(t)) ∂_i (g_v)(t)`. -/
theorem coeffPderiv_subst (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) (G : MvPolynomial (Fin d₂ ⊕ (Fin d₂ ⊕ Y)) ℝ) :
    coeffPderiv i (M.core.subst G) =
      ∑ v, M.core.subst (pderiv v G) * coeffPderiv i (gv M v) := by
  classical
  exact (coeffPderiv i).map_aeval_mvPolynomial _ G

theorem coeffPderiv_C_add (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) (p₀ p₁ : MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) :
    coeffPderiv i (Polynomial.C p₀ + Polynomial.C p₁ * Polynomial.X) =
      Polynomial.C (pderiv i p₀) + Polynomial.C (pderiv i p₁) * Polynomial.X := by
  rw [map_add, Derivation.leibniz, coeffPderiv_C, coeffPderiv_C, coeffPderiv_X, smul_zero,
    zero_add, smul_eq_mul, mul_comm]

theorem single_neg_one_pow_pred_mul {n : ℕ} (hn : 1 ≤ n) (x : 𝕃) :
    (HahnSeries.single (-1 : ℤ) (1 : 𝕃)) ^ (n - 1) * HahnSeries.single (n : ℤ) x =
      HahnSeries.single 1 x := by
  rw [HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]
  congr 1
  simp only [smul_neg, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
  abel_nf

/-- The `v`-derivative of the preactivation, at `t = (s − c) r^n`: `n r (s − c) B`. -/
theorem onePsi_dZt_iv (hn : 1 ≤ M.n) (s : k) (a : Fin d₂) :
    onePsi M hd s (coeffPderiv (iv 0) (M.core.Zt a)) =
      HahnSeries.single 1 (ι₀ (C ((M.n : k) * (s - algebraMap ℝ k M.c)) * X (B a))) := by
  rw [Zt_eq, coeffPderiv_C_add, onePsi_C_add]
  have h0 : pderiv (iv 0) (C M.d * X (ColModel.iU a) + X (iW 0 a) * C M.c :
      MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = 0 := by
    simp [iv, iW, ColModel.iU, iq]
  have h1 : pderiv (iv 0) (X (iW 0 a) * X (iv 0) ^ M.n :
      MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = (M.n : MvPolynomial _ ℝ) * X (iW 0 a) * X (iv 0) ^ (M.n - 1) := by
    rw [Derivation.leibniz, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by simp [iv, iW])]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
    ring
  rw [h0, h1, map_zero, zero_add, oneTau]
  simp only [map_mul, map_pow, map_natCast, oneR_X, oneι_X_iW, oneι_X_iv]
  rw [mul_assoc, single_neg_one_pow_pred_mul hn]
  rw [← map_natCast (HahnSeries.C (R := 𝕃) (Γ := ℤ)), ← map_mul,
    show ∀ x : 𝕃, HahnSeries.C x = HahnSeries.single (0 : ℤ) x from fun _ => rfl,
    HahnSeries.single_mul_single, zero_add]
  congr 1
  rw [algebraMap_C_frac]
  ring

theorem onePsi_dZt_iW (s : k) (a b : Fin d₂) :
    onePsi M hd s (coeffPderiv (iW 0 b) (M.core.Zt a)) =
      if a = b then HahnSeries.C (algebraMap k 𝕃 s) else 0 := by
  rw [Zt_eq, coeffPderiv_C_add, onePsi_C_add]
  by_cases h : a = b
  · subst h
    have h0 : pderiv (iW 0 a) (C M.d * X (ColModel.iU a) + X (iW 0 a) * C M.c :
        MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = C M.c := by
      simp [iW, ColModel.iU, iq]
    have h1 : pderiv (iW 0 a) (X (iW 0 a) * X (iv 0) ^ M.n :
        MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = X (iv 0) ^ M.n := by
      rw [Derivation.leibniz, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (show (iv 0 : Idx 1 d₂ (Fin d₂ ⊕ Y)) ≠ iW 0 a by simp [iv, iW])]
      simp
    rw [h0, h1, ite_eq_left_of_eq_true _ _ (eq_self _), oneTau]
    simp only [map_pow, oneR_X, oneR_C, oneι_X_iv]
    rw [single_neg_one_pow_mul, ← map_add, map_sub, add_sub_cancel]
  · have h0 : pderiv (iW 0 b) (C M.d * X (ColModel.iU a) + X (iW 0 a) * C M.c :
        MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = 0 := by
      simp [iW, ColModel.iU, iq, h]
    have h1 : pderiv (iW 0 b) (X (iW 0 a) * X (iv 0) ^ M.n :
        MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = 0 := by
      simp [iv, iW, h]
    rw [h0, h1, ite_eq_right_iff.mpr (fun e => absurd e h)]
    simp

theorem onePsi_dZt_iU (s : k) (a b : Fin d₂) :
    onePsi M hd s (coeffPderiv (ColModel.iU b) (M.core.Zt a)) =
      if a = b then HahnSeries.C (algebraMap k 𝕃 (algebraMap ℝ k M.d)) else 0 := by
  rw [Zt_eq, coeffPderiv_C_add, onePsi_C_add]
  have h1 : pderiv (ColModel.iU b) (X (iW 0 a) * X (iv 0) ^ M.n :
      MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = 0 := by
    simp [iv, iW, ColModel.iU, iq]
  have h0 : pderiv (ColModel.iU b) (C M.d * X (ColModel.iU a) + X (iW 0 a) * C M.c :
      MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = if a = b then C M.d else 0 := by
    by_cases h : a = b
    · subst h; simp [iW, ColModel.iU, iq]
    · simp [iW, ColModel.iU, iq, h]
  rw [h0, h1, map_zero, zero_mul, add_zero]
  split_ifs <;> simp

theorem onePsi_dZt_iy (s : k) (a : Fin d₂) (l : Y) :
    onePsi M hd s (coeffPderiv (ColModel.iy l) (M.core.Zt a)) = 0 := by
  rw [Zt_eq, coeffPderiv_C_add, onePsi_C_add]
  have h1 : pderiv (ColModel.iy l) (X (iW 0 a) * X (iv 0) ^ M.n :
      MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = 0 := by
    simp [iv, iW, ColModel.iy, iq]
  have h0 : pderiv (ColModel.iy l) (C M.d * X (ColModel.iU a) + X (iW 0 a) * C M.c :
      MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ) = 0 := by
    simp [iW, ColModel.iU, ColModel.iy, iq]
  rw [h0, h1]
  simp

theorem onePsi_dq (s : k) (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) (q : Fin d₂ ⊕ Y) :
    onePsi M hd s (coeffPderiv i (Polynomial.C (X (iq q)))) = if iq q = i then 1 else 0 := by
  classical
  rw [coeffPderiv_C, pderiv_X]
  by_cases h : iq q = i
  · subst h; simp [onePsi]
  · rw [Pi.single_apply, ite_eq_right_iff.mpr (fun e => absurd e h),
      ite_eq_right_iff.mpr (fun e => absurd e h)]
    simp [onePsi]

/-- The rest `F` over `k`. -/
def Fk : MvPolynomial (Fin d₂ ⊕ Y) k := MvPolynomial.map (algebraMap ℝ k) M.F

theorem hvec_comp (s : k) :
    hvec M s ∘ Sum.map id Sum.inr =
      Sum.elim (fun m => X (D m) + C s * X (B m)) (fun l => X (y l)) := by
  funext v; rcases v with a | l <;> rfl

theorem aeval_hvec_rename (s : k) (G : MvPolynomial (Fin d₂ ⊕ Y) ℝ) :
    aeval (hvec M s) (MvPolynomial.map (algebraMap ℝ k) (rename (Sum.map id Sum.inr) G)) =
      shiftAt k s (MvPolynomial.map (algebraMap ℝ k) G) := by
  rw [map_rename, aeval_rename, hvec_comp]
  rfl

theorem map_pderiv_core_inl (s : k) (a : Fin d₂) :
    aeval (hvec M s) (MvPolynomial.map (algebraMap ℝ k) (pderiv (Sum.inl a) M.core.F)) =
      shiftAt k s (Jg (Fk M) a) := by
  have hinj : Function.Injective (Sum.map (id : Fin d₂ → Fin d₂) (Sum.inr : Y → Fin d₂ ⊕ Y)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
  have := pderiv_rename (R := ℝ) hinj (Sum.inl a) M.F
  simp only [Sum.map_inl, id] at this
  rw [ColModel.core]
  dsimp only
  rw [this, aeval_hvec_rename, Jg, Fk, pderiv_map]

theorem map_pderiv_core_y (s : k) (l : Y) :
    aeval (hvec M s) (MvPolynomial.map (algebraMap ℝ k) (pderiv (Sum.inr (Sum.inr l)) M.core.F)) =
      shiftAt k s (Fy (Fk M) l) := by
  have hinj : Function.Injective (Sum.map (id : Fin d₂ → Fin d₂) (Sum.inr : Y → Fin d₂ ⊕ Y)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
  have := pderiv_rename (R := ℝ) hinj (Sum.inr l) M.F
  simp only [Sum.map_inr] at this
  rw [ColModel.core]
  dsimp only
  rw [this, aeval_hvec_rename, Fy, Fk, pderiv_map]

theorem pderiv_core_U (a : Fin d₂) : pderiv (Sum.inr (Sum.inl a)) M.core.F = 0 := by
  rw [ColModel.core]
  exact pderiv_rename_of_notMem_range (by rintro (b | b) <;> simp) _

theorem C_mul_single_one (x z : 𝕃) :
    HahnSeries.C x * HahnSeries.single (1 : ℤ) z = HahnSeries.single 1 (x * z) := by
  rw [show HahnSeries.C x = HahnSeries.single (0 : ℤ) x from rfl, HahnSeries.single_mul_single,
    zero_add]

theorem single_one_eq_mul_C (z : 𝕃) :
    HahnSeries.single (1 : ℤ) z = HahnSeries.single 1 1 * HahnSeries.C z := by
  rw [show HahnSeries.C z = HahnSeries.single (0 : ℤ) z from rfl, HahnSeries.single_mul_single,
    add_zero, one_mul]

theorem onePsi_field_split (s : k) (i : Idx 1 d₂ (Fin d₂ ⊕ Y)) :
    onePsi M hd s (coeffPderiv i (M.core.subst M.core.F)) =
      ∑ a, HahnSeries.C (ι₀ (shiftAt k s (Jg (Fk M) a))) *
          onePsi M hd s (coeffPderiv i (M.core.Zt a)) +
        ∑ l, HahnSeries.C (ι₀ (shiftAt k s (Fy (Fk M) l))) *
          (if iq (Sum.inr l) = i then 1 else 0) := by
  rw [coeffPderiv_subst, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [map_mul, onePsi_subst, gv, Sum.elim_inl, Sum.elim_inr, onePsi_dq,
    map_pderiv_core_inl, map_pderiv_core_y, pderiv_core_U, map_zero,
    zero_mul, sum_const_zero, zero_add]

theorem onePsi_field_iW (s : k) (b : Fin d₂) :
    onePsi M hd s (coeffPderiv (iW 0 b) (M.core.subst M.core.F)) =
      HahnSeries.C (ι₀ (C s * shiftAt k s (Jg (Fk M) b))) := by
  rw [onePsi_field_split]
  simp only [onePsi_dZt_iW, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [sum_eq_zero fun l _ => by simp [iq, iW], add_zero, ← map_mul, map_mul ι₀, algebraMap_C_frac,
    mul_comm]

theorem onePsi_field_iU (s : k) (b : Fin d₂) :
    onePsi M hd s (coeffPderiv (ColModel.iU b) (M.core.subst M.core.F)) =
      HahnSeries.C (ι₀ (C (algebraMap ℝ k M.d) * shiftAt k s (Jg (Fk M) b))) := by
  rw [onePsi_field_split]
  simp only [onePsi_dZt_iU, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [sum_eq_zero fun l _ => by simp [iq, ColModel.iU], add_zero, ← map_mul, map_mul ι₀,
    algebraMap_C_frac, mul_comm]

theorem onePsi_field_iy (s : k) (l : Y) :
    onePsi M hd s (coeffPderiv (ColModel.iy l) (M.core.subst M.core.F)) =
      HahnSeries.C (ι₀ (shiftAt k s (Fy (Fk M) l))) := by
  rw [onePsi_field_split]
  simp only [onePsi_dZt_iy, mul_zero, sum_const_zero, zero_add]
  have : ∀ l', (iq (Sum.inr l') = (ColModel.iy l : Idx 1 d₂ (Fin d₂ ⊕ Y))) ↔ l' = l := by
    intro l'; simp [iq, ColModel.iy]
  simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

theorem onePsi_field_iv (hn : 1 ≤ M.n) (s : k) :
    onePsi M hd s (coeffPderiv (iv 0) (M.core.subst M.core.F)) =
      HahnSeries.single 1 (ι₀ (C ((M.n : k) * (s - algebraMap ℝ k M.c)) *
        ∑ a, shiftAt k s (Jg (Fk M) a) * X (B a))) := by
  rw [onePsi_field_split]
  have hz : ∀ l : Y, (if iq (Sum.inr l) = (iv 0 : Idx 1 d₂ (Fin d₂ ⊕ Y)) then
      (1 : LaurentSeries 𝕃) else 0) = 0 := fun l => by simp [iq, iv]
  simp only [onePsi_dZt_iv M hd hn, C_mul_single_one, hz, mul_zero, sum_const_zero, add_zero]
  rw [single_one_eq_mul_C, sum_congr rfl fun a _ => single_one_eq_mul_C (_ : 𝕃), ← mul_sum,
    ← map_sum]
  congr 2
  rw [mul_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [map_mul ι₀]
  ring

/-- `k[θ] → k(θ)` after `ℝ ⊆ k`. -/
abbrev ιF : MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) ℝ →+*
    FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) :=
  (algebraMap (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k) _).comp (MvPolynomial.map (algebraMap ℝ k))

/-- The hypothesis of (11-rat), for all `j`, as one identity in `k(θ)[t]`. -/
theorem poly_identity
    (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
    (L : Fin d₂ → MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k)
    (hid : ∀ j, ω ⬝ᵥ polyField (mapField k (M.core.field j)) =
      algebraMap _ (FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k)) (M.core.Tcoef k L j)) :
    ∑ i, Polynomial.C (ω i) * Polynomial.map (ιF (k := k)) (coeffPderiv i (M.core.subst M.core.F)) =
      Polynomial.map (algebraMap _ _) (M.core.Tt k L) := by
  apply AddMonoidAlgebra.coeff_injective
  refine Finsupp.ext fun j => ?_
  have h := hid j
  simp only [dotProduct, polyField, mapField, Core.field, Core.fCoef, Core.Tcoef] at h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    coeff_coeffPderiv, RingHom.coe_comp, Function.comp_apply]
  exact h

/-- **The Laurent identity** (blueprint `polynomial-heavy` §6.3): the substitution `t = (s − c) r^n` in
`ω(X_t) = T_t(L)`. -/
theorem laurent_identity
    (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
    (l : Fin d₂ → k) (α : k)
    (hid : ∀ j, ω ⬝ᵥ polyField (mapField k (M.core.field j)) =
      algebraMap _ (FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
        (M.core.Tcoef k (ColModel.lin k l α) j)) (s : k) :
    ∑ i, oneι hd (ω i) * onePsi M hd s (coeffPderiv i (M.core.subst M.core.F)) =
      HahnSeries.single (M.n : ℤ)
        (ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) (affL l (α / algebraMap ℝ k M.d) 0) s)) := by
  have e := congrArg (Polynomial.eval₂ (oneι hd) (oneTau M s)) (poly_identity M ω _ hid)
  rw [Polynomial.eval₂_finsetSum] at e
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map] at e
  refine e.trans ?_
  rw [Core.Tt, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map]
  have hψ : ∀ p, Polynomial.eval₂ (((oneι hd).comp (algebraMap _ _)).comp
      (MvPolynomial.map (algebraMap ℝ k))) (oneTau M s) p = onePsi M hd s p := fun p => rfl
  simp only [hψ, onePsi_subst, map_pderiv_core_inl, ColModel.lin, RingHom.coe_comp,
    Function.comp_apply, map_add, map_mul, oneι_C, oneι_X_iU]
  simp only [← map_mul (HahnSeries.C (R := 𝕃) (Γ := ℤ)), ← map_add (HahnSeries.C (R := 𝕃) (Γ := ℤ))]
  rw [← map_sum (HahnSeries.C (R := 𝕃) (Γ := ℤ)), oneTau,
    show ∀ z : 𝕃, HahnSeries.C z = HahnSeries.single (0 : ℤ) z from fun _ => rfl,
    HahnSeries.single_mul_single, add_zero, pForce_eq]
  congr 1
  simp only [map_mul, map_sum, affL, map_add, algebraMap_C_frac, map_zero, zero_mul, add_zero,
    mul_sum, map_div₀]
  refine sum_congr rfl fun a _ => ?_
  rw [map_inv₀]
  ring

end Expansion

end

end OneNeuron

end Heavy

end ConservationLaws
