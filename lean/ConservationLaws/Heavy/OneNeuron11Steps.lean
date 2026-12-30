/-
(11) at `m = 1`: Steps 1–4 of the blueprint `polynomial-heavy` §6.3 (degree bookkeeping), in the
coefficient form produced by the Laurent expansion in `r = 1/v`.

The data are the Laurent coefficients of a closed form in the coordinates `(r, B, D, y)`:
* `w j : AnVar ιZ ιY → 𝕃`, the coefficient forms of `r^j` (closed, LAU-1);
* `u j : 𝕃`, the coefficients of `ω_v`, with `∂_x u_j = −(j − 1) w_{j−1}` (LAU-1 at infinity);
* the coefficient of `r^j` of the identity (14) of the blueprint:

  `w_j(Y_s) + n u_{j−1} P_s(B) = 1_{j=n} P_s(l + βD)`.

In the blueprint's notation `φ_j = −u_{j+1}/j` (`j ≠ 0`) and `λ = u_1`; here the steps are run on
the forms `w_j` directly, so the cases `k₀ = −2` and `k₀ ≠ −2` of Step 1 are one case.

The conclusion is `l = 0` and `β = 0` (`β = α/d` in the model).
-/
import ConservationLaws.Heavy.PrimitiveCor

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset AnVar

noncomputable section

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]
  {k : Type*} [Field k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar ιZ ιY) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar ιZ ιY) k) (FractionRing (MvPolynomial (AnVar ιZ ιY) k))

theorem algebraMap_C_frac (a : k) :
    ι₀ (C a) = algebraMap k (FractionRing (MvPolynomial (AnVar ιZ ιY) k)) a := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (AnVar ιZ ιY) k), algebraMap_eq]

/-- The forcing `P_s(L) = (s − c) J(D + sB)·L`. -/
def pForce (F : MvPolynomial (ιZ ⊕ ιY) k) (c : k) (L : ιZ → MvPolynomial (AnVar ιZ ιY) k)
    (s : k) : MvPolynomial (AnVar ιZ ιY) k :=
  anRhs F L (fun m => C (-c) * L m) s

theorem pForce_eq (F : MvPolynomial (ιZ ⊕ ιY) k) (c : k) (L : ιZ → MvPolynomial (AnVar ιZ ιY) k)
    (s : k) : pForce F c L s = C (s - c) * ∑ m, shiftAt k s (Jg F m) * L m := by
  simp only [pForce, anRhs, mul_sum, map_sub, map_neg]
  exact sum_congr rfl fun m _ => by ring

theorem pForce_mul_right (F : MvPolynomial (ιZ ⊕ ιY) k) (c : k)
    (L : ιZ → MvPolynomial (AnVar ιZ ιY) k) (Ψ : MvPolynomial (AnVar ιZ ιY) k) (s : k) :
    pForce F c (fun m => L m * Ψ) s = pForce F c L s * Ψ := by
  simp only [pForce_eq, mul_assoc, sum_mul]

theorem pForce_affL (F : MvPolynomial (ιZ ⊕ ιY) k) (c : k) (l : ιZ → k) (β b s : k) :
    pForce F c (affL l β b) s =
      pForce F c (affL l β 0) s + C b * pForce F c (fun m => X (B m)) s := by
  simp only [pForce_eq, affL, mul_sum, ← sum_add_distrib, map_zero, zero_mul, add_zero]
  exact sum_congr rfl fun m _ => by ring

/-- `∂_{D_m} p(E₀) = −(c/δ) (∂_m p)(E₀)` at `E₀ = −(c/δ) D`. -/
theorem pderiv_D_eSub0 (c δ : k) (m : ιZ) (p : MvPolynomial ιZ k) :
    pderiv (D m) (eSub0 (ιY := ιY) c δ p) = -(C (c / δ) * eSub0 (ιY := ιY) c δ (pderiv m p)) := by
  rw [eSub0, pderiv_aeval, sum_eq_single m]
  · simp only [map_neg, Derivation.leibniz, pderiv_C, pderiv_X_self,
      smul_eq_mul, mul_one]
    ring
  · intro j _ hj
    simp [hj]
  · simp

variable [CharZero k]

/-- **(11) at `m = 1`, Steps 1–4** (blueprint `polynomial-heavy` §6.3), in coefficient form. -/
theorem oneNeuron11_steps {F : MvPolynomial (ιZ ⊕ ιY) k} {c δ : k} {n : ℕ} (hn : 2 ≤ n)
    (hc : c ≠ 0) (hδ : δ ≠ 0) (hfast : Fast F) (hJ : ∃ m, shiftAt k 0 (Jg F m) ≠ 0)
    (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s))
    {w : ℤ → AnVar ιZ ιY → FractionRing (MvPolynomial (AnVar ιZ ιY) k)}
    {u : ℤ → FractionRing (MvPolynomial (AnVar ιZ ιY) k)} (l : ιZ → k) (β : k)
    (hw : ∀ j, IsClosedForm (w j))
    (hu : ∀ j v, fracPderiv k v (u j) = -(((j - 1 : ℤ) : 𝕃) * w (j - 1) v))
    (hfin : ∃ N : ℤ, ∀ j < N, u j = 0)
    (hE : ∀ (j : ℤ) (s : k), w j ⬝ᵥ polyField (anField F 1 δ s) +
        (n : 𝕃) * u (j - 1) * ι₀ (pForce F c (fun m => X (B m)) s) =
      if j = n then ι₀ (pForce F c (affL l β 0) s) else 0) :
    l = 0 ∧ β = 0 := by
  set Yf : k → AnVar ιZ ιY → 𝕃 := fun s => polyField (anField F 1 δ s) with hYf
  set PB : k → 𝕃 := fun s => ι₀ (pForce F c (fun m => X (B m)) s) with hPB
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the equations away from degree `n`
  have hE' : ∀ j : ℤ, j ≠ n → ∀ s, w j ⬝ᵥ Yf s + (n : 𝕃) * u (j - 1) * PB s = 0 := by
    intro j hj s
    have := hE j s
    rwa [ite_eq_right_iff.mpr (fun h => absurd h hj)] at this
  -- `fracGrad u_j = −(j − 1) w_{j−1}`
  have hgradY : ∀ j s, fieldDeriv (Yf s) (u j) = -(((j - 1 : ℤ) : 𝕃) * (w (j - 1) ⬝ᵥ Yf s)) := by
    intro j s
    rw [← fracGrad_dotProduct, dotProduct, dotProduct, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [fracGrad_apply, hu]
    ring
  -- a constant multiple of `P_s(B)` has no primitive
  have hNP : ∀ (κ : k) (j : ℤ),
      (∀ s, w j ⬝ᵥ Yf s + (n : 𝕃) * algebraMap k 𝕃 κ * PB s = 0) → κ = 0 := by
    intro κ j h
    by_contra hκ
    have hnκ : (n : k) * κ ≠ 0 := mul_ne_zero hn0 hκ
    apply np (δ := δ) hfast hc hJ
    refine ⟨(-((n : k) * κ)⁻¹) • w j, (hw j).smul _, fun s => ?_⟩
    rw [smul_dotProduct, eq_neg_of_add_eq_zero_left (h s), Algebra.smul_def]
    have hnκ' : (n : 𝕃) * algebraMap k 𝕃 κ ≠ 0 := by
      rw [← map_natCast (algebraMap k 𝕃), ← map_mul]
      exact (map_ne_zero _).2 hnκ
    have hκ' : algebraMap k 𝕃 κ ≠ 0 := (map_ne_zero _).2 hκ
    rw [map_neg, map_inv₀, map_mul, map_natCast]
    change _ = PB s
    field_simp
  have hKill : ∀ j, (∀ s, w j ⬝ᵥ Yf s = 0) → w j = 0 := fun j h =>
    (hw j).eq_zero_of_fullRank hX h
  have hConst : ∀ j, (∀ s, w (j - 1) ⬝ᵥ Yf s = 0) → ∃ κ : k, algebraMap k 𝕃 κ = u j := by
    intro j h
    refine hX.exists_eq_algebraMap fun s => ?_
    rw [hgradY, h, mul_zero, neg_zero]
  have hConst' : ∀ j, w (j - 1) = 0 → ∃ κ : k, algebraMap k 𝕃 κ = u j := fun j h =>
    hConst j fun s => by rw [h, zero_dotProduct]
  /- Step 1: no negative degrees. -/
  have hneg : ∀ j ≤ (0 : ℤ), u j = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := hfin
    obtain ⟨j₀, ⟨hj₀0, hj₀⟩, hmin⟩ := Int.exists_least_of_bdd
      (P := fun j => j ≤ 0 ∧ u j ≠ 0)
      ⟨N, fun z hz => by by_contra h; exact hz.2 (hN z (by omega))⟩ hcon
    have hprev : u (j₀ - 1 - 1) = 0 := by
      by_contra h
      have := hmin _ ⟨by omega, h⟩
      omega
    have h1 : ∀ s, w (j₀ - 1) ⬝ᵥ Yf s = 0 := fun s => by
      have := hE' (j₀ - 1) (by omega) s
      rwa [hprev, mul_zero, zero_mul, add_zero] at this
    obtain ⟨κ, hκ⟩ := hConst j₀ h1
    have hκ0 : κ ≠ 0 := by rintro rfl; exact hj₀ (by rw [← hκ, map_zero])
    refine hκ0 (hNP κ (j₀ + 1) fun s => ?_)
    have := hE' (j₀ + 1) (by omega) s
    rwa [add_sub_cancel_right, ← hκ] at this
  have hwneg : ∀ j ≤ (0 : ℤ), w j = 0 := fun j hj => hKill j fun s => by
    have := hE' j (by omega) s
    rwa [hneg (j - 1) (by omega), mul_zero, zero_mul, add_zero] at this
  /- Step 2: `0 < j < n`. -/
  have hlow : ∀ j : ℕ, j ≤ n - 1 →
      (∀ i : ℤ, i ≤ j → w i = 0) ∧ (∀ i : ℤ, i ≤ (j : ℤ) - 1 → u i = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun i hi => hwneg i (by simpa using hi), fun i hi => hneg i (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨ihw, ihu⟩ := ih (by omega)
      obtain ⟨κ, hκ⟩ := hConst' (j : ℤ) (ihw _ (by omega))
      have hκ0 : κ = 0 := hNP κ ((j : ℤ) + 1) fun s => by
        have := hE' ((j : ℤ) + 1) (by omega) s
        rwa [add_sub_cancel_right, ← hκ] at this
      have huj : u j = 0 := by rw [← hκ, hκ0, map_zero]
      have hwj : w ((j : ℤ) + 1) = 0 := hKill _ fun s => by
        have := hE' ((j : ℤ) + 1) (by omega) s
        rwa [add_sub_cancel_right, huj, mul_zero, zero_mul, add_zero] at this
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases (show i ≤ j ∨ i = (j : ℤ) + 1 by push_cast at hi; omega) with h | h
        · exact ihw i h
        · rw [h, hwj]
      · rcases (show i ≤ (j : ℤ) - 1 ∨ i = j by push_cast at hi; omega) with h | h
        · exact ihu i h
        · rw [h, huj]
  obtain ⟨hwlow, hulow⟩ := hlow (n - 1) le_rfl
  /- Step 3: degree `n`, the affine test. -/
  obtain ⟨κ₁, hκ₁⟩ := hConst' ((n : ℤ) - 1) (hwlow _ (by omega))
  set b : k := -((n : k) * κ₁) with hb
  have hidn : ∀ s : k, w n ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (affL l β b) (fun m => C (-c) * affL l β b m) s) := by
    intro s
    have e := hE n s
    rw [ite_eq_left_of_eq_true _ _ (eq_self _), ← hκ₁] at e
    change w n ⬝ᵥ Yf s = ι₀ (pForce F c (affL l β b) s)
    rw [pForce_affL, map_add, map_mul, algebraMap_C_frac, hb, map_neg, map_mul, map_natCast]
    change w n ⬝ᵥ Yf s + (n : 𝕃) * algebraMap k 𝕃 κ₁ * PB s = _ at e
    change _ = _ + _ * PB s
    linear_combination e
  have hcb := at_coeff hfast hJ l β b (hw n) hidn
  have hprim := at_primitive hfast hJ hδ l β b (hw n) hidn hX
  set Ψ := eSub (ιY := ιY) c δ (atPsiE l b) with hΨ
  /- Step 4: degree `n + 2`, the vanishing test. -/
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : k, algebraMap k 𝕃 κ₂ = u ((n : ℤ) + 1) + n • ι₀ Ψ := by
    refine exists_eq_algebraMap_of_fracPderiv_eq_zero fun v => ?_
    rw [map_add, map_nsmul, hu, show ((n : ℤ) + 1 - 1) = n by ring, hprim, fracGrad_apply,
      nsmul_eq_mul]
    push_cast
    ring
  set Ψ₀ : MvPolynomial (AnVar ιZ ιY) k := C ((n : k) ^ 2) * Ψ - C ((n : k) * κ₂) with hΨ₀
  have hidn2 : ∀ s : k, w ((n : ℤ) + 2) ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => X (B m) * Ψ₀) (fun m => C (-c) * (X (B m) * Ψ₀)) s) := by
    intro s
    have e := hE' ((n : ℤ) + 2) (by omega) s
    rw [show (n : ℤ) + 2 - 1 = n + 1 by ring,
      show u ((n : ℤ) + 1) = algebraMap k 𝕃 κ₂ - n • ι₀ Ψ by rw [hκ₂]; ring] at e
    change w ((n : ℤ) + 2) ⬝ᵥ Yf s = ι₀ (pForce F c (fun m => X (B m) * Ψ₀) s)
    rw [pForce_mul_right, hΨ₀]
    simp only [map_mul, map_sub, algebraMap_C_frac, map_pow, map_natCast]
    rw [nsmul_eq_mul] at e
    change _ = PB s * _
    linear_combination e
  have hΨy : ∀ l', pderiv (y l') Ψ₀ = 0 := fun l' => by
    rw [hΨ₀, map_sub, pderiv_C_mul, pderiv_C, hΨ, pderiv_y_eSub, mul_zero, sub_zero]
  have hz := z0 hfast hc hJ hΨy (hw _) hidn2
  rw [hΨ₀, map_sub, map_mul, scaleZero_C', scaleZero_C', hΨ, scaleZero_eSub] at hz
  -- coefficient extraction in `D_m`
  have hm : ∀ m, C ((n : k) ^ 2) * -(C (c / δ) * (C (l m) + C b * -(C (c / δ) * X (D m)))) =
      (0 : MvPolynomial (AnVar ιZ ιY) k) := by
    intro m
    have e := congrArg (pderiv (D m)) hz
    rw [map_sub, pderiv_C_mul, pderiv_C, sub_zero, map_zero, pderiv_D_eSub0, pderiv_atPsiE,
      map_add, map_mul, eSub0, aeval_C, aeval_C, aeval_X] at e
    simpa only [algebraMap_eq] using e
  have hcδ : c / δ ≠ 0 := div_ne_zero hc hδ
  have hl : l = 0 := funext fun m => by
    have e := congrArg constantCoeff (hm m)
    simp only [map_mul, map_neg, map_add, constantCoeff_C, constantCoeff_X, mul_zero, neg_zero,
      add_zero, map_zero] at e
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (pow_ne_zero _ hn0)
    · rcases mul_eq_zero.1 (neg_eq_zero.1 h) with h' | h'
      · exact absurd h' hcδ
      · exact h'
  obtain ⟨m, -⟩ := hJ
  have hb0 : b = 0 := by
    have e := congrArg (pderiv (D m)) (hm m)
    simp only [Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul, mul_zero, add_zero,
      zero_add, map_neg, map_add, mul_one, map_zero] at e
    have e' : C ((n : k) ^ 2 * (c / δ) * (b * (c / δ))) = (0 : MvPolynomial (AnVar ιZ ιY) k) := by
      rw [← e]; simp only [map_mul]; ring
    have := (C_injective _ _) (e'.trans (map_zero C).symm)
    simpa [hn0, hcδ] using this
  refine ⟨hl, ?_⟩
  rw [hb0, mul_zero, eq_comm, neg_eq_zero] at hcb
  exact (mul_eq_zero.1 hcb).resolve_left hδ

end

end Heavy

end ConservationLaws
