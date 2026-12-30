/-
**(11-rat)[k] at `m = 1`** (blueprint `polynomial-heavy` §6.3), for every field `k ⊇ ℝ` and every
`n ≥ 2`: the column model `M_h(1, d)` satisfies `ColModel.R11rat k`.

The coefficient of `r^j` of the Laurent identity (`laurent_identity`) is the equation (14)
(`oneCoeff_eq`); with LAU-1 at infinity this is the input of `oneNeuron11_steps`.

Hypotheses on the rest `F` (over `k`, `F_k = F ⊗ k`, `Fk M`), named explicitly:
* `Fast (Fk M)` (FAST);
* `∃ m, shiftAt k 0 (Jg (Fk M) m) ≠ 0` (NZ: `J(D; y) ≠ 0`);
* full rank of the AN-fields `Y_s = anField (Fk M) 1 d² s` over `k` (MIX(h − 1; 1, d²)).
-/
import ConservationLaws.Heavy.OneNeuronExp

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace OneNeuron

open MvPolynomial Finset AnVar Model

noncomputable section

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] {k : Type} [Field k] [Algebra ℝ k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar (Fin d₂) Y) k) (FractionRing (MvPolynomial (AnVar (Fin d₂) Y) k))

theorem sum_idx {N : Type*} [AddCommMonoid N] (f : Idx 1 d₂ (Fin d₂ ⊕ Y) → N) :
    ∑ i, f i = f (iv 0) + (∑ a, f (iW 0 a) + (∑ a, f (ColModel.iU a) + ∑ l, f (ColModel.iy l))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  rfl

theorem coeff_C_mul_mul_C (a x : 𝕃) (W : LaurentSeries 𝕃) (j : ℤ) :
    (HahnSeries.C a * W * HahnSeries.C x).coeff j = a * W.coeff j * x := by
  rw [mul_comm, ← mul_assoc, ← map_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul]
  ring

theorem coeff_C_mul_mul_single (a x : 𝕃) (W : LaurentSeries 𝕃) (j : ℤ) :
    (HahnSeries.C a * W * HahnSeries.single 1 x).coeff j = a * W.coeff (j - 1) * x := by
  rw [mul_comm, ← mul_assoc, show ∀ z : 𝕃, HahnSeries.C z = HahnSeries.single (0 : ℤ) z from
    fun _ => rfl, HahnSeries.single_mul_single, add_zero, mul_comm x a,
    show j = (j - 1) + 1 by ring, HahnSeries.coeff_single_mul_add, show j - 1 + 1 - 1 = j - 1 by ring]
  ring

variable (M : ColModel 1 d₂ Y) (hd : algebraMap ℝ k M.d ≠ 0)

/-- The Laurent coefficients `W_o = ι(ω̃_o)` of the transported form. -/
def oneW (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
    (o : Option (AnVar (Fin d₂) Y)) : LaurentSeries 𝕃 :=
  optionInf (AnVar (Fin d₂) Y) k (oneForm hd ω o)

/-- **The equation (14)**: the coefficient of `r^j` of the Laurent identity,
`w_j(Y_s) + n u_{j−1} P_s(B) = 1_{j=n} P_s(l + (α/d) D)`. -/
theorem oneCoeff_eq (hn : 1 ≤ M.n)
    (ω : Idx 1 d₂ (Fin d₂ ⊕ Y) → FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
    (l : Fin d₂ → k) (α : k)
    (hid : ∀ j, ω ⬝ᵥ polyField (mapField k (M.core.field j)) =
      algebraMap _ (FractionRing (MvPolynomial (Idx 1 d₂ (Fin d₂ ⊕ Y)) k))
        (M.core.Tcoef k (ColModel.lin k l α) j)) (j : ℤ) (s : k) :
    (fun v => (oneW M hd ω (some v)).coeff j) ⬝ᵥ
        polyField (anField (Fk M) 1 (algebraMap ℝ k M.d ^ 2) s) +
      (M.n : 𝕃) * (oneW M hd ω none).coeff (j - 1) *
        ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) (fun m => X (B m)) s) =
      if j = M.n then
        ι₀ (pForce (Fk M) (algebraMap ℝ k M.c) (affL l (α / algebraMap ℝ k M.d) 0) s) else 0 := by
  have e := congrArg (fun f : LaurentSeries 𝕃 => f.coeff j) (laurent_identity M hd ω l α hid s)
  rw [sum_idx] at e
  simp only [oneι_eq_oneForm hd, onePsi_field_iv M hd hn, onePsi_field_iW, onePsi_field_iU,
    onePsi_field_iy, HahnSeries.coeff_add, HahnSeries.coeff_sum, coeff_C_mul_mul_C,
    coeff_C_mul_mul_single, HahnSeries.coeff_single, oneEquiv_iv, oneEquiv_iW, oneEquiv_iU,
    oneEquiv_iy] at e
  have s1 : oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (iv 0) = 1 := rfl
  have s2 : ∀ a, oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (iW 0 a) = 1 := fun _ => rfl
  have s3 : ∀ a : Fin d₂, oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (ColModel.iU a) =
    (algebraMap ℝ k M.d)⁻¹ := fun _ => rfl
  have s4 : ∀ l : Y, oneScale (d₂ := d₂) (Y := Y) (algebraMap ℝ k M.d) (ColModel.iy (m := 1) (d₂ := d₂) l) = 1 :=
    fun _ => rfl
  simp only [s1, s2, s3, s4, inv_one, inv_inv, map_one, one_mul] at e
  convert e using 1
  swap
  · congr
  rw [dotProduct, sum_anVar, pForce_eq]
  simp only [polyField, anField, Sum.elim_inl, Sum.elim_inr, map_mul, map_sum, algebraMap_C_frac,
    one_mul, oneW, mul_sum, map_pow, map_sub, map_natCast]
  simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  ring
/-- **(11-rat)[k] at `m = 1`** (blueprint `polynomial-heavy` §6.3): for the column model with
`n ≥ 2`, `c ≠ 0`, `d ≠ 0`, under FAST, NZ and the full rank of the AN-fields `Y_s`
(multipliers `(1, d²)`) of the rest over `k`. -/
theorem r11rat (hn : 2 ≤ M.n) (hc : M.c ≠ 0) (hd0 : M.d ≠ 0)
    (hfast : Fast (Fk (k := k) M)) (hJ : ∃ m, shiftAt k 0 (Jg (Fk (k := k) M) m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField (Fk M) 1 (algebraMap ℝ k M.d ^ 2) s)) :
    M.R11rat k := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
  have hd : algebraMap ℝ k M.d ≠ 0 := (map_ne_zero _).2 hd0
  intro ω l α hω hid
  have hcl := hω.diagTransport (π := oneEquiv) (oneScale_ne_zero (Y := Y) hd)
  have key := oneNeuron11_steps (F := Fk M) (c := algebraMap ℝ k M.c)
    (δ := algebraMap ℝ k M.d ^ 2) (n := M.n) hn
    ((map_ne_zero _).2 hc) (pow_ne_zero _ hd) hfast hJ hX
    (w := fun j v => (oneW M hd ω (some v)).coeff j) (u := fun j => (oneW M hd ω none).coeff j)
    l (α / algebraMap ℝ k M.d)
    (fun j => hcl.inf_coeff_closed j)
    (fun j v => by
      have := hcl.inf_coeff_rel j v
      rw [zsmul_eq_mul] at this
      exact this)
    ⟨(oneW M hd ω none).order, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order hj⟩
    (fun j s => oneCoeff_eq M hd (by omega) ω l α hid j s)
  refine ⟨key.1, ?_⟩
  have := key.2
  rwa [div_eq_zero_iff, or_iff_left hd] at this

end

end OneNeuron

end Heavy

end ConservationLaws
