/-
The corollaries of Lemma AN (blueprint `polynomial-heavy` §3.3): NP (no primitive), AT (affine test),
Z0 (vanishing test), SK (skew test), over an arbitrary field `k` of characteristic zero.

Multipliers `b_* = 1`, `d_* = δ`; forcing `P_s(L) = (s − c) J(D + sB)·L`, i.e. `U = L`,
`V = −c L` (`anRhs F L (C (-c) * L)`). NZ enters as `J(D; y) ≠ 0`: some
`J_n(D; y) = shiftAt k 0 (Jg F n)` is a nonzero polynomial.
-/
import ConservationLaws.Heavy.Primitive

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset AnVar

noncomputable section

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]
  {k : Type*} [Field k] [CharZero k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar ιZ ιY) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar ιZ ιY) k) (FractionRing (MvPolynomial (AnVar ιZ ιY) k))

variable {F : MvPolynomial (ιZ ⊕ ιY) k} {c δ : k} {L : ιZ → MvPolynomial (AnVar ιZ ιY) k}
  {ω : AnVar ιZ ιY → FractionRing (MvPolynomial (AnVar ιZ ιY) k)}

/-- Formula (ii) of AN for the forcing `P_s(L)`:
`δ (∂_D L(0,D)) J(D) = −c (∂_B L(0,D))ᵀ J(D)`. -/
theorem an_second_forcing (hfast : Fast F) (hω : IsClosedForm ω)
    (hL : ∀ m l, pderiv (y l) (L m) = 0)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F L (fun m => C (-c) * L m) s)) (n : ιZ) :
    C δ * ∑ m, scaleZero IsB (pderiv (D m) (L n)) * shiftAt k 0 (Jg F m) =
      C (-c) * ∑ m, scaleZero IsB (pderiv (B n) (L m)) * shiftAt k 0 (Jg F m) := by
  rw [(an_primitive one_ne_zero hfast hω hL hid).2.2 n, map_one, one_mul, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [pderiv_C_mul, map_mul, scaleZero, aeval_C, algebraMap_eq, ← scaleZero, mul_assoc]

/-- The polynomial `J(D; y)` is nonzero (NZ), so a polynomial killing it vanishes. -/
theorem eq_zero_of_mul_J {p : MvPolynomial (AnVar ιZ ιY) k}
    (hJ : ∃ n, shiftAt k 0 (Jg F n) ≠ 0) (h : ∀ n, p * shiftAt k 0 (Jg F n) = 0) : p = 0 := by
  obtain ⟨n, hn⟩ := hJ
  exact (mul_eq_zero.1 (h n)).resolve_right hn

/-- **NP (no primitive).** No closed form has `ω(X_s) = P_s(B)`. -/
theorem np (hfast : Fast F) (hc : c ≠ 0) (hJ : ∃ n, shiftAt k 0 (Jg F n) ≠ 0) :
    ¬ ∃ ω : AnVar ιZ ιY → 𝕃, IsClosedForm ω ∧ ∀ s : k, ω ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => X (B m)) (fun m => C (-c) * X (B m)) s) := by
  rintro ⟨ω, hω, hid⟩
  have key := an_second_forcing (L := fun m => X (B m)) hfast hω
    (fun m l => pderiv_X_of_ne (by simp)) hid
  have : C (-c) = (0 : MvPolynomial (AnVar ιZ ιY) k) := by
    refine eq_zero_of_mul_J hJ fun n => ?_
    have e := key n
    simp only [pderiv_X_of_ne (show (B n : AnVar ιZ ιY) ≠ D _ by simp), map_zero, zero_mul,
      sum_const_zero, mul_zero] at e
    rw [eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · rw [e, zero_mul]
    · rw [sum_eq_single n (fun m _ hm => by rw [pderiv_X_of_ne (by simpa using hm), map_zero,
        zero_mul]) (by simp), pderiv_X_self, map_one, one_mul] at e
      rw [e, mul_zero]
  exact hc (neg_eq_zero.1 ((C_injective _ _) (this.trans (map_zero C).symm)))

/-- **Z0 (vanishing test).** If `ω(X_s) = P_s(B Ψ₀)` with `Ψ₀ ∈ k[B, D]` (no `y`), then
`Ψ₀(0, D) = 0`. -/
theorem z0 (hfast : Fast F) (hc : c ≠ 0) (hJ : ∃ n, shiftAt k 0 (Jg F n) ≠ 0)
    {Ψ₀ : MvPolynomial (AnVar ιZ ιY) k} (hΨ : ∀ l, pderiv (y l) Ψ₀ = 0) (hω : IsClosedForm ω)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => X (B m) * Ψ₀) (fun m => C (-c) * (X (B m) * Ψ₀)) s)) :
    scaleZero IsB Ψ₀ = 0 := by
  have key := an_second_forcing (L := fun m => X (B m) * Ψ₀) hfast hω
    (fun m l => by rw [pderiv_mul, hΨ, pderiv_X_of_ne (by simp)]; ring) hid
  have hB0 : ∀ n, scaleZero (k := k) IsB (X (B n : AnVar ιZ ιY)) = 0 := fun n =>
    scaleZero_X_of_scaled _ rfl
  refine eq_zero_of_mul_J hJ fun n => ?_
  have e := key n
  simp only [pderiv_mul, map_add, map_mul, hB0, zero_mul,
    pderiv_X_of_ne (show (B n : AnVar ιZ ιY) ≠ D _ by simp), mul_zero, add_zero,
    zero_add, sum_const_zero] at e
  rw [sum_eq_single n (fun m _ hm => by rw [pderiv_X_of_ne (by simpa using hm), map_zero,
    zero_mul, zero_mul]) (by simp), pderiv_X_self, map_one, one_mul, eq_comm, mul_eq_zero] at e
  rcases e with e | e
  · exact absurd ((C_injective _ _) (e.trans (map_zero C).symm)) (neg_ne_zero.2 hc)
  · exact e

theorem scaleZero_C' (a : k) : scaleZero (σ := AnVar ιZ ιY) IsB (C a) = C a := by
  rw [scaleZero, aeval_C, algebraMap_eq]

/-- The affine forcing `L = l + βD + bB`. -/
def affL (l : ιZ → k) (β b : k) (m : ιZ) : MvPolynomial (AnVar ιZ ιY) k :=
  C (l m) + C β * X (D m) + C b * X (B m)

theorem pderiv_D_affL (l : ιZ → k) (β b : k) (m n : ιZ) :
    pderiv (D m) (affL (ιY := ιY) l β b n) = if m = n then C β else 0 := by
  by_cases h : m = n
  · subst h; simp [affL]
  · simp [affL, h, Ne.symm h]

theorem pderiv_B_affL (l : ιZ → k) (β b : k) (m n : ιZ) :
    pderiv (B n) (affL (ιY := ιY) l β b m) = if m = n then C b else 0 := by
  by_cases h : m = n
  · subst h; simp [affL]
  · simp [affL, h]

/-- **AT (affine test), first part.** If `ω(X_s) = P_s(l + βD + bB)`, then `c b = −δ β`. -/
theorem at_coeff (hfast : Fast F) (hJ : ∃ n, shiftAt k 0 (Jg F n) ≠ 0) (l : ιZ → k) (β b : k)
    (hω : IsClosedForm ω)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (affL l β b) (fun m => C (-c) * affL l β b m) s)) :
    c * b = -(δ * β) := by
  have key := an_second_forcing (L := affL l β b) hfast hω
    (fun m l' => by simp [affL]) hid
  have : C (δ * β + c * b) = (0 : MvPolynomial (AnVar ιZ ιY) k) := by
    refine eq_zero_of_mul_J hJ fun n => ?_
    have e := key n
    simp only [pderiv_D_affL, pderiv_B_affL, apply_ite (scaleZero IsB), map_zero, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true, scaleZero_C'] at e
    rw [map_add, map_mul, map_mul, add_mul, mul_assoc, e, map_neg]
    ring
  have h := (C_injective _ _) (this.trans (map_zero C).symm)
  linear_combination h

/-- The slope-bias combination `E = B − (c/δ) D`, as a substitution `k[E] → k[B, D, y]`. -/
def eSub (c δ : k) : MvPolynomial ιZ k →ₐ[k] MvPolynomial (AnVar ιZ ιY) k :=
  aeval fun m => X (B m) - C (c / δ) * X (D m)

/-- Evaluation at `E₀ = −(c/δ) D`. -/
def eSub0 (c δ : k) : MvPolynomial ιZ k →ₐ[k] MvPolynomial (AnVar ιZ ιY) k :=
  aeval fun m => -(C (c / δ) * X (D m))

theorem scaleZero_eSub (p : MvPolynomial ιZ k) :
    scaleZero IsB (eSub (ιY := ιY) c δ p) = eSub0 c δ p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun m => ?_
  simp [eSub, eSub0, scaleZero, IsB]

theorem pderiv_D_eSub (m : ιZ) (p : MvPolynomial ιZ k) :
    pderiv (D m) (eSub (ιY := ιY) c δ p) = -(C (c / δ)) * eSub c δ (pderiv m p) := by
  rw [eSub, pderiv_aeval, sum_eq_single m]
  · simp; ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem pderiv_B_eSub (n : ιZ) (p : MvPolynomial ιZ k) :
    pderiv (B n) (eSub (ιY := ιY) c δ p) = eSub c δ (pderiv n p) := by
  rw [eSub, pderiv_aeval, sum_eq_single n]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem pderiv_y_eSub (l : ιY) (p : MvPolynomial ιZ k) :
    pderiv (y l) (eSub (ιY := ιY) c δ p) = 0 := by
  rw [eSub, pderiv_aeval]
  exact sum_eq_zero fun j _ => by simp

/-- **SK (skew test).** If `ω(X_s) = P_s(G(E))` with `G ∈ k[E]^{d_2}`, `E = B − (c/δ) D`, then
`(G'(E₀) − G'(E₀)ᵀ) J(D; y) = 0` at `E₀ = −(c/δ) D`. -/
theorem sk (hfast : Fast F) (hc : c ≠ 0) (hδ : δ ≠ 0) (G : ιZ → MvPolynomial ιZ k)
    (hω : IsClosedForm ω)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (fun m => eSub c δ (G m)) (fun m => C (-c) * eSub c δ (G m)) s)) (n : ιZ) :
    ∑ m, (eSub0 c δ (pderiv m (G n)) - eSub0 c δ (pderiv n (G m))) * shiftAt k 0 (Jg F m) = 0 := by
  have key := an_second_forcing (L := fun m => eSub c δ (G m)) hfast hω
    (fun m l => pderiv_y_eSub l _) hid n
  simp only [pderiv_D_eSub, pderiv_B_eSub, map_mul, map_neg, scaleZero_eSub,
    scaleZero_C'] at key
  have hcδ : C δ * C (c / δ) = (C c : MvPolynomial (AnVar ιZ ιY) k) := by
    rw [← map_mul, mul_div_cancel₀ _ hδ]
  have e : C (-c) * ∑ m, (eSub0 c δ (pderiv m (G n)) - eSub0 c δ (pderiv n (G m))) *
      shiftAt k 0 (Jg F m) = 0 := by
    rw [mul_sum, ← sub_eq_zero.2 key, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [map_neg, ← hcδ]
    ring
  exact (mul_eq_zero.1 e).resolve_left (by simpa using hc)

/-- `Ψ(E) = l·E + b‖E‖²/2` on `k[E]`. -/
def atPsiE (l : ιZ → k) (b : k) : MvPolynomial ιZ k :=
  ∑ m, C (l m) * X m + C (b / 2) * ∑ m, X m ^ 2

theorem pderiv_atPsiE (l : ιZ → k) (b : k) (m : ιZ) :
    pderiv m (atPsiE l b) = C (l m) + C b * X m := by
  simp only [atPsiE, map_add, map_sum, pderiv_C_mul, pderiv_pow, pderiv_X, Pi.single_apply]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h2 : (C b : MvPolynomial ιZ k) = 2 * C (b / 2) := by
    rw [← map_ofNat C 2, ← map_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [h2]
  push_cast
  ring

/-- **AT (affine test), second part.** If `ω(X_s) = P_s(l + βD + bB)` and the fields `X_s` have
full rank, then `ω = dΨ` with `Ψ = l·E + b‖E‖²/2`, `E = B − (c/δ) D`. -/
theorem at_primitive (hfast : Fast F) (hJ : ∃ n, shiftAt k 0 (Jg F n) ≠ 0) (hδ : δ ≠ 0)
    (l : ιZ → k) (β b : k) (hω : IsClosedForm ω)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F 1 δ s) =
      ι₀ (anRhs F (affL l β b) (fun m => C (-c) * affL l β b m) s))
    (hX : FieldFullRank fun s : k => polyField (anField F 1 δ s)) :
    ω = fracGrad (ι₀ (eSub c δ (atPsiE l b))) := by
  have hcb := at_coeff hfast hJ l β b hω hid
  have hβ : C β = -(C b * C (c / δ) : MvPolynomial (AnVar ιZ ιY) k) := by
    have hβ' : β = -(b * (c / δ)) :=
      calc β = δ⁻¹ * (δ * β) := by field_simp
      _ = -(b * (c / δ)) := by
        rw [show δ * β = -(c * b) by linear_combination hcb]; ring
    rw [hβ', map_neg, map_mul]
  refine hω.eq_of_fullRank hX (isClosedForm_fracGrad _) fun s => ?_
  rw [hid s, fracGrad_dotProduct, fieldDeriv_polyField_algebraMap, polyDeriv_apply, sum_anVar]
  congr 1
  simp only [anField, anRhs, Sum.elim_inl, Sum.elim_inr, pderiv_B_eSub, pderiv_D_eSub,
    pderiv_y_eSub, mul_zero, sum_const_zero, add_zero, pderiv_atPsiE, map_add, map_mul,
    one_mul, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hcδ : C δ * C (c / δ) = (C c : MvPolynomial (AnVar ιZ ιY) k) := by
    rw [← map_mul, mul_div_cancel₀ _ hδ]
  simp only [affL, eSub, aeval_C, aeval_X, algebraMap_eq, hβ, map_neg]
  linear_combination (shiftAt k s (Jg F m) * C (l m) + shiftAt k s (Jg F m) * C b * X (B m) -
    shiftAt k s (Jg F m) * C b * C (c / δ) * X (D m)) * hcδ

end

end Heavy

end ConservationLaws
