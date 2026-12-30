/-
The first two terms of the activations, and their nonvanishing.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, equation
`app-m-eq:two-terms`.

If the coefficients of `δ^j`, `0 < j < e`, of the activations vanish, then so do those of the
activations of a further homogeneous layer, and the coefficients of `δ^0` and `δ^e` of
`u^r = (u_0 + δ^e u_e + …)^r` are `u_0^r` and `r u_0^{r-1} u_e`. If moreover `u_0 = 0`, then
`u^r = δ^{re} (u_e^r + …)`.

If, for every input, some activation has a nonzero constant coefficient, then so do all the
activations of a further layer and the output.
-/
import ConservationLaws.Unified.Invariants

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

/-! ### Powers of a power series whose low coefficients vanish -/

section powers

open Polynomial

variable {R : Type*} [CommRing R]

theorem exists_eq_C_add_X_pow_mul {u : R[X]} {e : ℕ}
    (hu : ∀ j, 0 < j → j < e → u.coeff j = 0) :
    ∃ w : R[X], u = C (u.coeff 0) + X ^ e * w := by
  have hd : X ^ e ∣ u - C (u.coeff 0) := by
    refine Polynomial.X_pow_dvd_iff.2 fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp
    · simp [coeff_C, hd0.ne', hu d hd0 hd]
  obtain ⟨w, hw⟩ := hd
  exact ⟨w, by rw [← hw]; ring⟩

theorem pow_succ_two_terms {u w : R[X]} {c : R} {e : ℕ} (hu : u = C c + X ^ e * w) (r : ℕ) :
    ∃ z : R[X], u ^ (r + 1) =
      C (c ^ (r + 1)) + X ^ e * (C (((r + 1 : ℕ) : R) * c ^ r) * w) + X ^ (2 * e) * z := by
  subst hu
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨C (((r + 1 : ℕ) : R) * c ^ r) * w ^ 2 + z * (C c + X ^ e * w), ?_⟩
    rw [pow_succ, hz]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

theorem coeff_three_terms (a : R) (b z : R[X]) {e j : ℕ} (hj : j < 2 * e) :
    (C a + X ^ e * b + X ^ (2 * e) * z).coeff j =
      (if j = 0 then a else 0) + if e ≤ j then b.coeff (j - e) else 0 := by
  simp [coeff_C, coeff_X_pow_mul', show ¬ 2 * e ≤ j by omega]

variable {u : R[X]} {e : ℕ}

/-- The coefficients of `δ^j`, `0 < j < e`, of `u^r` vanish. -/
theorem coeff_pow_eq_zero (hu : ∀ j, 0 < j → j < e → u.coeff j = 0) (r : ℕ) {j : ℕ}
    (hj0 : 0 < j) (hj : j < e) : (u ^ r).coeff j = 0 := by
  obtain ⟨w, hw⟩ := exists_eq_C_add_X_pow_mul hu
  rcases r with _ | r
  · simp [coeff_one, hj0.ne']
  · obtain ⟨z, hz⟩ := pow_succ_two_terms hw r
    rw [hz, coeff_three_terms _ _ _ (by omega)]
    simp [hj0.ne', show ¬ e ≤ j by omega]

theorem coeff_zero_pow' (r : ℕ) : (u ^ r).coeff 0 = u.coeff 0 ^ r := by
  rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]

/-- The coefficient of `δ^e` of `u^r` is `r u_0^{r-1} u_e`. -/
theorem coeff_pow_e (hu : ∀ j, 0 < j → j < e → u.coeff j = 0) (he : 0 < e) (r : ℕ) :
    (u ^ r).coeff e = (r : R) * u.coeff 0 ^ (r - 1) * u.coeff e := by
  obtain ⟨w, hw⟩ := exists_eq_C_add_X_pow_mul hu
  have hwe : u.coeff e = w.coeff 0 := by
    have := congrArg (fun p : R[X] => p.coeff e) hw
    simpa [coeff_C, he.ne', coeff_X_pow_mul'] using this
  rcases r with _ | r
  · simp [coeff_one, he.ne']
  · obtain ⟨z, hz⟩ := pow_succ_two_terms hw r
    rw [hz, coeff_three_terms _ _ _ (by omega), hwe]
    simp only [he.ne', ↓reduceIte, le_refl, Nat.sub_self, zero_add, coeff_C_mul,
      Nat.add_sub_cancel]

/-- If moreover `u_0 = 0`, then `u^r = δ^{re} (u_e^r + …)`. -/
theorem coeff_pow_of_coeff_zero (hu : ∀ j, 0 < j → j < e → u.coeff j = 0) (hu0 : u.coeff 0 = 0)
    (r : ℕ) {j : ℕ} (hj : j < r * e) : (u ^ r).coeff j = 0 := by
  obtain ⟨w, hw⟩ := exists_eq_C_add_X_pow_mul hu
  rw [hu0, map_zero, zero_add] at hw
  rw [hw, mul_pow, ← pow_mul, coeff_X_pow_mul']
  simp [show ¬ e * r ≤ j by rw [mul_comm]; omega]

theorem coeff_pow_mul_of_coeff_zero (hu : ∀ j, 0 < j → j < e → u.coeff j = 0)
    (hu0 : u.coeff 0 = 0) (r : ℕ) : (u ^ r).coeff (r * e) = u.coeff e ^ r := by
  obtain ⟨w, hw⟩ := exists_eq_C_add_X_pow_mul hu
  rw [hu0, map_zero, zero_add] at hw
  have hwe : u.coeff e = w.coeff 0 := by
    simp [hw, coeff_X_pow_mul']
  rw [hwe, hw, mul_pow, ← pow_mul, coeff_X_pow_mul', mul_comm r e]
  simp [coeff_zero_pow']

end powers

open MvPolynomial

/-! ### Linear forms -/

section linForm

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β] {n : ℕ}

theorem pderiv_coeff_linForm (e : Fin n → β) (he : Function.Injective e) (g : Fin n → PS ι)
    (j : ℕ) (k : Fin n) :
    pderiv (Sum.inr (e k)) ((linForm e g).coeff j) = rename Sum.inl ((g k).coeff j) := by
  classical
  simp [coeff_linForm, pderiv_inr_rename_inl, pderiv_X, Pi.single_apply, he.eq_iff]

theorem coeff_linForm_ne_zero (e : Fin n → β) (he : Function.Injective e) (g : Fin n → PS ι)
    {j : ℕ} (h : ∃ k, (g k).coeff j ≠ 0) : (linForm e g).coeff j ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  intro h0
  apply hk
  apply rename_injective _ Sum.inl_injective
  rw [← pderiv_coeff_linForm e he g j k, h0, map_zero, map_zero]

end linForm

/-! ### Feature systems -/

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n}

/-- The coefficients of `δ^j`, `0 < j < e`, of the activations vanish. -/
def ZeroBelow (𝔞 : FeatSys ι 𝒳 n) (e : ℕ) : Prop :=
  ∀ x k j, 0 < j → j < e → (𝔞.a x k).coeff j = 0

theorem coeff_pre (m : ℕ) (x : 𝒳) (i : Fin m) (j : ℕ) :
    (𝔞.pre m x i).coeff j = ∑ k, X (Sum.inr (i, k)) * rename Sum.inl ((𝔞.a x k).coeff j) :=
  coeff_linForm _ _ j

theorem coeff_readout (x : 𝒳) (j : ℕ) :
    (𝔞.readout x).coeff j = ∑ k, X (Sum.inr k) * rename Sum.inl ((𝔞.a x k).coeff j) :=
  coeff_linForm _ _ j

theorem coeff_layer (r m : ℕ) (x : 𝒳) (i : Fin m) (j : ℕ) :
    ((𝔞.layer r m).a x i).coeff j = ((𝔞.pre m x i) ^ r).coeff j := rfl

variable {e : ℕ}

theorem ZeroBelow.pre (h : 𝔞.ZeroBelow e) (m : ℕ) (x : 𝒳) (i : Fin m) :
    ∀ j, 0 < j → j < e → (𝔞.pre m x i).coeff j = 0 := fun j hj0 hj => by
  simp [coeff_pre, h x _ j hj0 hj]

theorem ZeroBelow.readout (h : 𝔞.ZeroBelow e) (x : 𝒳) {j : ℕ} (hj0 : 0 < j) (hj : j < e) :
    (𝔞.readout x).coeff j = 0 := by
  simp [coeff_readout, h x _ j hj0 hj]

/-- Vanishing of the low coefficients is preserved by adding a layer. -/
theorem ZeroBelow.layer (h : 𝔞.ZeroBelow e) (r m : ℕ) : (𝔞.layer r m).ZeroBelow e :=
  fun x i _ hj0 hj => coeff_pow_eq_zero (h.pre m x i) r hj0 hj

/-- The constant coefficient of the activations of a new layer (equation `app-m-eq:two-terms`). -/
theorem coeff_zero_layer (r m : ℕ) (x : 𝒳) (i : Fin m) :
    ((𝔞.layer r m).a x i).coeff 0 = ((𝔞.pre m x i).coeff 0) ^ r :=
  coeff_zero_pow' r

/-- The coefficient of `δ^e` of the activations of a new layer (equation `app-m-eq:two-terms`). -/
theorem coeff_e_layer (h : 𝔞.ZeroBelow e) (he : 0 < e) (r m : ℕ) (x : 𝒳) (i : Fin m) :
    ((𝔞.layer r m).a x i).coeff e =
      (r : ℝ) • ((𝔞.pre m x i).coeff 0) ^ (r - 1) * (𝔞.pre m x i).coeff e := by
  rw [coeff_layer, coeff_pow_e (h.pre m x i) he r, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-! ### Nonvanishing -/

/-- If some activation has a nonzero constant coefficient, then so does every pre-activation of
a new layer. -/
theorem coeff_zero_pre_ne_zero {x : 𝒳} (h : ∃ k, (𝔞.a x k).coeff 0 ≠ 0) (m : ℕ) (i : Fin m) :
    (𝔞.pre m x i).coeff 0 ≠ 0 :=
  coeff_linForm_ne_zero _ (fun _ _ hk => (Prod.mk.inj hk).2) _ h

theorem coeff_zero_layer_ne_zero (h : ∀ x, ∃ k, (𝔞.a x k).coeff 0 ≠ 0) (r m : ℕ) (x : 𝒳)
    (i : Fin m) : ((𝔞.layer r m).a x i).coeff 0 ≠ 0 := by
  rw [coeff_zero_layer]
  exact pow_ne_zero _ (coeff_zero_pre_ne_zero (h x) m i)

theorem coeff_zero_layer_exists_ne_zero (h : ∀ x, ∃ k, (𝔞.a x k).coeff 0 ≠ 0) (r : ℕ) {m : ℕ}
    (hm : 0 < m) (x : 𝒳) : ∃ i, ((𝔞.layer r m).a x i).coeff 0 ≠ 0 :=
  ⟨⟨0, hm⟩, coeff_zero_layer_ne_zero h r m x _⟩

theorem coeff_zero_readout_ne_zero {x : 𝒳} (h : ∃ k, (𝔞.a x k).coeff 0 ≠ 0) :
    (𝔞.readout x).coeff 0 ≠ 0 :=
  coeff_linForm_ne_zero _ (fun _ _ hk => hk) _ h

end FeatSys

end Unified

end ConservationLaws
