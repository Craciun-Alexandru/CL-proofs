/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.OnePowerTwo

/-!
# Class B2 at depth two (blueprint `polynomial-rest`, §3.1, Theorem B2-2)

Let `σ = P` be a polynomial with `σ_r ≠ 0`, `σ_s ≠ 0`, `2 ≤ r < s`. Then the network `(1, m, 1)`
without biases has full Lie rank for every width `m` (`twoPowers_depthTwo`), at the parameter
`w_i = i + 1`, `W_i = 0`.

* The coefficient fields of the one-neuron fields `Z_t` are `σ_k Γ_k`,
  `Γ_k = k W w^{k-1} ∂_w + w^k ∂_W` (`ls_Γk`, via `lieSpan_coeffField`).
* `B := [Γ_r, Γ_s] = (s − r)(r s W² w^{r+s−3} + w^{r+s−1}) ∂_w` (`br_Γ_Γ`).
* `A_0 = Γ_r`, `A_{j+1} = [A_j, B]` have the shape `A_j = (μ_j W w^{e_j−1} + W³ R_j,
  κ_j w^{e_j} + W² S_j)` (`Shape`, `shape_br`), with the recursion of the blueprint for
  `(κ_j, μ_j)`, `e_j = r + j (r + s − 2)`.
* At `W = 0`: `A_j = κ_j w^{e_j} ∂_W` and `[Γ_s, A_j] = (μ_j − s κ_j) w^{s+e_j−1} ∂_w`; the
  numbers `κ_j` and `μ_j − s κ_j` are nonzero (`κ_j μ_j < 0` for `j ≥ 1`, `sign_km`).
* Two Vandermonde systems at the points `(i + 1, 0)`.

Here `r = ρ + 2` and `s = ρ + τ + 3`, to avoid subtraction in exponents.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyTwoPowersTwo

open MvPolynomial MvPolyField Diagonal Module Graph PolyOnePowerTwo
open scoped ContDiff

/-- `Γ_k = ∇(W w^k) = k W w^{k-1} ∂_w + w^k ∂_W`. -/
noncomputable def Γk (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![(k : MvPolynomial (Fin 2) ℝ) * X 1 * X 0 ^ (k - 1), X 0 ^ k]

/-! ### The coefficient fields -/

section coeff

open PolyDepthTwo PolyRead

theorem zs_zero (t : ℝ) (x : Fin 2 → ℝ) : Zs (σP 0) t x = 0 := by
  funext j; fin_cases j <;> simp [Zs]

theorem zs_add (P Q : Polynomial ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    Zs (σP (P + Q)) t x = Zs (σP P) t x + Zs (σP Q) t x := by
  funext j; fin_cases j <;> simp [Zs, Polynomial.deriv] <;> ring

theorem zs_mono (a : ℝ) (k : ℕ) (t : ℝ) (x : Fin 2 → ℝ) :
    Zs (σP (Polynomial.C a * Polynomial.X ^ k)) t x = (a * t ^ k) • vf (Γk k) x := by
  funext j
  fin_cases j
  · rcases k with _ | k
    · simp [Zs, vf, Γk, Polynomial.deriv]
    · simp [Zs, vf, Γk, Polynomial.deriv]; ring
  · simp [Zs, vf, Γk]; ring

theorem zs_sum (s : Finset ℕ) (f : ℕ → Polynomial ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    Zs (σP (∑ k ∈ s, f k)) t x = ∑ k ∈ s, Zs (σP (f k)) t x := by
  induction s using Finset.induction_on with
  | empty => simpa using zs_zero t x
  | insert a s ha ih => rw [Finset.sum_insert ha, zs_add, ih, Finset.sum_insert ha]

/-- **The coefficient fields**: `Γ_k` lies in the one-neuron Lie algebra when `σ_k ≠ 0`. -/
theorem ls_Γk (P : Polynomial ℝ) {k : ℕ} (hk : P.coeff k ≠ 0) :
    LieSpan (Zs (σP P)) (vf (Γk k)) := by
  set N := P.natDegree
  have hkN : k < N + 1 := Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hk)
  have hc : coeffField (Zs (σP P)) N ⟨k, hkN⟩ = P.coeff k • vf (Γk k) := by
    funext x
    have h : ∀ t : ℝ, Zs (σP P) t x
        = ∑ j : Fin (N + 1), t ^ (j : ℕ) • (P.coeff j • vf (Γk j) x) := by
      intro t
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      rw [zs_sum, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zs_mono, smul_smul, mul_comm]
    exact coeffField_apply_eq h ⟨k, hkN⟩
  have := (lieSpan_coeffField (fun t => LieSpan.gen (B := Zs (σP P)) t) N ⟨k, hkN⟩).smul
    (P.coeff k)⁻¹
  rwa [hc, smul_smul, inv_mul_cancel₀ hk, one_smul] at this

end coeff

/-! ### Brackets -/

variable (ρ τ : ℕ)

/-- `B = [Γ_r, Γ_s] = (s − r)(r s W² w^{r+s−3} + w^{r+s−1}) ∂_w`. -/
noncomputable def Bf : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![((τ + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * ((((ρ + 2) * (ρ + τ + 3) : ℕ) : MvPolynomial (Fin 2) ℝ) * X 1 ^ 2 *
    X 0 ^ (2 * ρ + τ + 2) + X 0 ^ (2 * ρ + τ + 4)), 0]

theorem br_Γ_Γ : br (Γk (ρ + 2)) (Γk (ρ + τ + 3)) = Bf ρ τ := by
  funext j
  fin_cases j <;> simp [br, Γk, Bf, Fin.sum_univ_two, pderiv_mul, pderiv_pow] <;> ring

/-- The shape `A = (μ W w^{ε+1} + W³ R, κ w^{ε+2} + W² S)`. -/
def Shape (A : Fin 2 → MvPolynomial (Fin 2) ℝ) (ε : ℕ) (κ μ : ℝ) : Prop :=
  ∃ R S : MvPolynomial (Fin 2) ℝ, A 0 = C μ * X 1 * X 0 ^ (ε + 1) + X 1 ^ 3 * R ∧
    A 1 = C κ * X 0 ^ (ε + 2) + X 1 ^ 2 * S

theorem shape_Γ : Shape (Γk (ρ + 2)) ρ 1 ((ρ : ℝ) + 2) :=
  ⟨0, 0, by simp [Γk, map_ofNat], by simp [Γk]⟩

/-- **The recursion** of Lemma B2-2: `[A, B]` has the shape with `ε + (r + s − 2)`,
`κ' = −(s − r) e κ`, `μ' = (s − r)(2 r s κ + (r + s − e) μ)`, `e = ε + 2`. -/
theorem shape_br {A : Fin 2 → MvPolynomial (Fin 2) ℝ} {ε : ℕ} {κ μ : ℝ} (h : Shape A ε κ μ) :
    Shape (br A (Bf ρ τ)) (ε + (2 * ρ + τ + 3))
      (-((τ : ℝ) + 1) * ((ε : ℝ) + 2) * κ)
      (((τ : ℝ) + 1) * (2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) * κ
        + (2 * (ρ : ℝ) + τ + 3 - ε) * μ)) := by
  obtain ⟨R, S, h0, h1⟩ := h
  set β0 : MvPolynomial (Fin 2) ℝ := ((τ + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) * X 0 ^ (2 * ρ + τ + 4)
  set z : MvPolynomial (Fin 2) ℝ :=
    ((τ + 1 : ℕ) : MvPolynomial (Fin 2) ℝ) *
      (((ρ + 2) * (ρ + τ + 3) : ℕ) : MvPolynomial (Fin 2) ℝ) * X 0 ^ (2 * ρ + τ + 2)
  refine ⟨C μ * X 0 ^ (ε + 1) * pderiv 0 z + R * pderiv 0 β0 + X 1 ^ 2 * R * pderiv 0 z
      + 2 * S * z - β0 * pderiv 0 R - z * pderiv 0 (C μ * X 0 ^ (ε + 1))
      - X 1 ^ 2 * z * pderiv 0 R,
    -(β0 * pderiv 0 S + z * pderiv 0 (C κ * X 0 ^ (ε + 2)) + X 1 ^ 2 * z * pderiv 0 S), ?_, ?_⟩
  · simp only [br, Fin.sum_univ_two, h0, h1, Bf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, β0, z]
    simp [pderiv_mul, pderiv_pow, map_mul, map_add, map_sub, map_neg, map_ofNat, map_natCast]
    ring
  · simp only [br, Fin.sum_univ_two, h0, h1, Bf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, β0, z]
    simp [pderiv_mul, pderiv_pow, map_mul, map_add, map_sub, map_neg, map_ofNat, map_natCast]
    ring

/-! ### Values at `W = 0` -/

theorem vf_shape_at {A : Fin 2 → MvPolynomial (Fin 2) ℝ} {ε : ℕ} {κ μ : ℝ} (h : Shape A ε κ μ)
    (l : ℝ) : vf A ![l, 0] = Pi.single 1 (κ * l ^ (ε + 2)) := by
  obtain ⟨R, S, h0, h1⟩ := h
  funext j; fin_cases j <;> simp [vf, h0, h1]

theorem vf_br_at {A : Fin 2 → MvPolynomial (Fin 2) ℝ} {ε : ℕ} {κ μ : ℝ} (h : Shape A ε κ μ)
    (l : ℝ) : vf (br (Γk (ρ + τ + 3)) A) ![l, 0]
      = Pi.single 0 ((μ - ((ρ : ℝ) + τ + 3) * κ) * l ^ (ρ + τ + ε + 4)) := by
  obtain ⟨R, S, h0, h1⟩ := h
  funext j
  fin_cases j
  · simp [vf, br, Fin.sum_univ_two, h0, h1, Γk, pderiv_mul, pderiv_pow, map_ofNat]
    ring
  · simp [vf, br, Fin.sum_univ_two, h0, h1, Γk, pderiv_mul, pderiv_pow, map_ofNat]

/-! ### The recursion and the signs -/

/-- `ε_j = e_j − 2 = ρ + j (r + s − 2)`. -/
def eps (j : ℕ) : ℕ := ρ + j * (2 * ρ + τ + 3)

/-- `(κ_j, μ_j)`. -/
noncomputable def km : ℕ → ℝ × ℝ
  | 0 => (1, (ρ : ℝ) + 2)
  | j + 1 => (-((τ : ℝ) + 1) * ((eps ρ τ j : ℝ) + 2) * (km j).1,
      ((τ : ℝ) + 1) * (2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) * (km j).1
        + (2 * (ρ : ℝ) + τ + 3 - eps ρ τ j) * (km j).2))

/-- `A_0 = Γ_r`, `A_{j+1} = [A_j, B]`. -/
noncomputable def Aj : ℕ → Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => Γk (ρ + 2)
  | j + 1 => br (Aj j) (Bf ρ τ)

theorem shape_Aj (j : ℕ) : Shape (Aj ρ τ j) (eps ρ τ j) (km ρ τ j).1 (km ρ τ j).2 := by
  induction j with
  | zero => simpa [Aj, eps, km] using shape_Γ ρ
  | succ j ih =>
    have e : eps ρ τ (j + 1) = eps ρ τ j + (2 * ρ + τ + 3) := by simp [eps]; ring
    rw [e]
    exact shape_br ρ τ ih

theorem km_fst_ne (j : ℕ) : (km ρ τ j).1 ≠ 0 := by
  induction j with
  | zero => simp [km]
  | succ j ih =>
    simp only [km]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)) ih

/-- **The sign lemma**: `κ_j μ_j < 0` for `j ≥ 1`. -/
theorem sign_km (j : ℕ) : (km ρ τ (j + 1)).1 * (km ρ τ (j + 1)).2 < 0 := by
  induction j with
  | zero =>
    simp only [km, eps]
    have h1 : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (ρ : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (ρ : ℝ) + τ + 3 := by positivity
    push_cast
    nlinarith [mul_pos (mul_pos (mul_pos h1 h1) (mul_pos h2 h2)) h3]
  | succ j ih =>
    set κ := (km ρ τ (j + 1)).1
    set μ := (km ρ τ (j + 1)).2
    have hκ : κ ≠ 0 := km_fst_ne ρ τ (j + 1)
    have he : (2 * (ρ : ℝ) + τ + 3 - eps ρ τ (j + 1)) ≤ 0 := by
      have : 2 * ρ + τ + 3 ≤ eps ρ τ (j + 1) := by simp only [eps]; nlinarith
      have : ((2 * ρ + τ + 3 : ℕ) : ℝ) ≤ (eps ρ τ (j + 1) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    show (-((τ : ℝ) + 1) * ((eps ρ τ (j + 1) : ℝ) + 2) * κ) *
        (((τ : ℝ) + 1) * (2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) * κ
          + (2 * (ρ : ℝ) + τ + 3 - eps ρ τ (j + 1)) * μ)) < 0
    have h1 : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (eps ρ τ (j + 1) : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < 2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) := by positivity
    have hk2 : 0 < κ * κ := mul_self_pos.mpr hκ
    have hin : 0 < 2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) * (κ * κ)
        + (2 * (ρ : ℝ) + τ + 3 - eps ρ τ (j + 1)) * (κ * μ) :=
      add_pos_of_pos_of_nonneg (mul_pos h3 hk2) (mul_nonneg_of_nonpos_of_nonpos he ih.le)
    have : (-((τ : ℝ) + 1) * ((eps ρ τ (j + 1) : ℝ) + 2) * κ) *
        (((τ : ℝ) + 1) * (2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) * κ
          + (2 * (ρ : ℝ) + τ + 3 - eps ρ τ (j + 1)) * μ))
        = -(((τ : ℝ) + 1) * ((τ : ℝ) + 1) * ((eps ρ τ (j + 1) : ℝ) + 2)) *
          (2 * ((ρ : ℝ) + 2) * ((ρ : ℝ) + τ + 3) * (κ * κ)
            + (2 * (ρ : ℝ) + τ + 3 - eps ρ τ (j + 1)) * (κ * μ)) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hin

/-- `μ_j − s κ_j ≠ 0`. -/
theorem coef_ne (j : ℕ) : (km ρ τ j).2 - ((ρ : ℝ) + τ + 3) * (km ρ τ j).1 ≠ 0 := by
  rcases j with _ | j
  · simp only [km]; intro h; have : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
    linarith
  · intro h
    have hs := sign_km ρ τ j
    have hμ : (km ρ τ (j + 1)).2 = ((ρ : ℝ) + τ + 3) * (km ρ τ (j + 1)).1 := by linarith
    rw [hμ] at hs
    have : 0 ≤ (km ρ τ (j + 1)).1 * (((ρ : ℝ) + τ + 3) * (km ρ τ (j + 1)).1) := by
      have : (km ρ τ (j + 1)).1 * (((ρ : ℝ) + τ + 3) * (km ρ τ (j + 1)).1)
          = ((ρ : ℝ) + τ + 3) * ((km ρ τ (j + 1)).1 * (km ρ τ (j + 1)).1) := by ring
      rw [this]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
    linarith

/-! ### The Lie algebra and the rank -/

section rank

open PolyDepthTwo PolyRead

variable {ρ τ} {P : Polynomial ℝ}

theorem ls_Aj (hr : P.coeff (ρ + 2) ≠ 0) (hs : P.coeff (ρ + τ + 3) ≠ 0) (j : ℕ) :
    LieSpan (Zs (σP P)) (vf (Aj ρ τ j)) := by
  induction j with
  | zero => exact ls_Γk P hr
  | succ j ih =>
    have hB : LieSpan (Zs (σP P)) (vf (Bf ρ τ)) := by
      rw [← br_Γ_Γ, ← lieBracket_vf]; exact (ls_Γk P hr).bracket (ls_Γk P hs)
    show LieSpan _ (vf (br (Aj ρ τ j) (Bf ρ τ)))
    rw [← lieBracket_vf]; exact ih.bracket hB

theorem ls_Mj (hr : P.coeff (ρ + 2) ≠ 0) (hs : P.coeff (ρ + τ + 3) ≠ 0) (j : ℕ) :
    LieSpan (Zs (σP P)) (vf (br (Γk (ρ + τ + 3)) (Aj ρ τ j))) := by
  rw [← lieBracket_vf]; exact (ls_Γk P hs).bracket (ls_Aj hr hs j)

theorem mem_comap_of_smul {m : ℕ} {L : Submodule ℝ (Fin m → Fin 2 → ℝ)} {j : Fin 2} {c : ℝ}
    (hc : c ≠ 0) {v : Fin m → ℝ} (h : ins j (c • v) ∈ L) : v ∈ L.comap (ins j) := by
  have : c⁻¹ • ins j (c • v) ∈ L := L.smul_mem _ h
  rwa [← map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem lieEval_top {m : ℕ} (hr : P.coeff (ρ + 2) ≠ 0) (hs : P.coeff (ρ + τ + 3) ≠ 0) :
    lieEval (fun t : ℝ => Diagonal.diag m (Zs (σP P) t)) (fun i => ![lam i, 0]) = ⊤ := by
  set L := lieEval (fun t : ℝ => Diagonal.diag m (Zs (σP P) t)) (fun i => ![lam i, 0])
  have hZ : ∀ t, ContDiff ℝ ∞ (Zs (σP P) t) := fun t => contDiff_Zs P t
  have hφ := pow_lam_injective (m := m) (e := 2 * ρ + τ + 3) (by omega)
  have h1 : L.comap (ins 1) = ⊤ := by
    refine eq_top_of_vandermonde (fun i => lam i ^ (2 * ρ + τ + 3)) (fun i => lam i ^ (ρ + 2))
      hφ (fun i => (pow_pos (lam_pos i) _).ne') _ fun j => ?_
    have h := diag_mem_lieEval (m := m) hZ (ls_Aj hr hs j) (fun i => ![lam i, 0])
    simp only [vf_shape_at (shape_Aj ρ τ j)] at h
    refine mem_comap_of_smul (km_fst_ne ρ τ j) ?_
    convert h using 1
    funext i
    rw [ins_apply]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← pow_mul, show eps ρ τ j + 2 = (ρ + 2) + (2 * ρ + τ + 3) * j by simp only [eps]; ring,
      pow_add]
    ring
  have h0 : L.comap (ins 0) = ⊤ := by
    refine eq_top_of_vandermonde (fun i => lam i ^ (2 * ρ + τ + 3))
      (fun i => lam i ^ (2 * ρ + τ + 4)) hφ (fun i => (pow_pos (lam_pos i) _).ne') _ fun j => ?_
    have h := diag_mem_lieEval (m := m) hZ (ls_Mj hr hs j) (fun i => ![lam i, 0])
    simp only [vf_br_at ρ τ (shape_Aj ρ τ j)] at h
    refine mem_comap_of_smul (coef_ne ρ τ j) ?_
    convert h using 1
    funext i
    rw [ins_apply]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← pow_mul, show ρ + τ + eps ρ τ j + 4 = (2 * ρ + τ + 4) + (2 * ρ + τ + 3) * j by
      simp only [eps]; ring, pow_add]
    ring
  rw [eq_top_iff]
  intro v _
  rw [eq_ins v]
  refine add_mem ?_ ?_
  · have : (fun i => v i 0) ∈ L.comap (ins 0) := by rw [h0]; trivial
    exact this
  · have : (fun i => v i 1) ∈ L.comap (ins 1) := by rw [h1]; trivial
    exact this

end rank

open scoped Classical in
/-- **Theorem B2-2** (blueprint `polynomial-rest` §3.1; paper Section `an-fast`, depth two):
if the polynomial `P` has two nonzero coefficients `σ_r`, `σ_s` with `2 ≤ r < s`, every network
`(1, m, 1)` without biases has full Lie rank at some parameter (`w_i = i + 1`, `W_i = 0`). -/
theorem twoPowers_depthTwo (P : Polynomial ℝ) {r s : ℕ} (hr2 : 2 ≤ r) (hrs : r < s)
    (hr : P.coeff r ≠ 0) (hs : P.coeff s ≠ 0)
    (d : Fin (1 + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hdl : d (Fin.last 2) = 1) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => P.eval z) ∅).lieRank θ
        = finrank ℝ (layered d False).Param := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + 2 := ⟨r - 2, by omega⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, s = ρ + τ + 3 := ⟨s - ρ - 3, by omega⟩
  exact PolyDepthTwo.fullRank_of_diag hd hd0 hdl P _ (lieEval_top hr hs)

end PolyTwoPowersTwo

end ConservationLaws
