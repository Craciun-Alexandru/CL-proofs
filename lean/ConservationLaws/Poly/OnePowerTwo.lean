/-
Copyright 2026 Alexandru Craciun.
Released under the Apache License 2.0, see the file LICENSE.
-/
import ConservationLaws.Poly.DepthTwo
import ConservationLaws.ForMathlib.MvPolyField

/-!
# Class C at depth two (blueprint `polynomial-rest`, §4.1, Theorem C-2)

For `σ = a z^n + c`, `a c ≠ 0`, `n ≥ 2`, the network `(1, m, 1)` without biases has full Lie rank
for every width `m` (`onePower_depthTwo`).

One-neuron fields on `ℝ²` (coordinates `X 0 = w`, `X 1 = W`, `n = q + 2`): the input `0` gives
`c ∂_W`, the inputs `1` and `0` together give `Γ = n W w^{n-1} ∂_w + w^n ∂_W`. Brackets:
* `[∂_W, Γ] = n w^{n-1} ∂_w =: H`, `[H, Γ] = n² w^{2n-2} ∂_W`;
* `[w^{m+1} ∂_W, Γ] = n w^{m+n} ∂_w − n (m+1) W w^{m+n-1} ∂_W`;
* with `K = [w^{2n-2} ∂_W, Γ]`: `[K, w^{m+1} ∂_W] = n (m + 2n − 1) w^{m+3n−3} ∂_W`.
So `w^{m_k} ∂_W` with `m_k = 2n − 2 + k (3n − 4)` lie in the algebra, and at `p_i = (i + 1, 0)` the
values of the diagonals of `w^{m_k} ∂_W` and `[w^{m_k} ∂_W, Γ]` form two Vandermonde systems.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyOnePowerTwo

open MvPolynomial MvPolyField Diagonal Module Graph
open scoped ContDiff

variable (q : ℕ)

/-- `∂_W`. -/
noncomputable def E1 : Fin 2 → MvPolynomial (Fin 2) ℝ := ![0, 1]

/-- `Γ = n W w^{n-1} ∂_w + w^n ∂_W`, `n = q + 2`. -/
noncomputable def Γ : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![((q + 2 : ℕ) : MvPolynomial (Fin 2) ℝ) * X 1 * X 0 ^ (q + 1), X 0 ^ (q + 2)]

/-- `w^m ∂_W`. -/
noncomputable def g (m : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ := ![0, X 0 ^ m]

/-- `H = n w^{n-1} ∂_w`. -/
noncomputable def H : Fin 2 → MvPolynomial (Fin 2) ℝ := ![((q + 2 : ℕ) : MvPolynomial (Fin 2) ℝ) * X 0 ^ (q + 1), 0]

/-- `[w^{m+1} ∂_W, Γ]`. -/
noncomputable def Hg (m : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![((q + 2 : ℕ) : MvPolynomial (Fin 2) ℝ) * X 0 ^ (m + q + 2), - (((q + 2) * (m + 1) : ℕ) : MvPolynomial (Fin 2) ℝ) * X 1 * X 0 ^ (m + q + 1)]

@[simp] theorem pderiv_two (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
  have := (pderiv i).map_natCast (A := MvPolynomial (Fin 2) ℝ) 2
  simpa using this

@[simp] theorem pderiv_three (i : Fin 2) : pderiv i (3 : MvPolynomial (Fin 2) ℝ) = 0 := by
  have := (pderiv i).map_natCast (A := MvPolynomial (Fin 2) ℝ) 3
  simpa using this

theorem br_E1_Γ : br E1 (Γ q) = H q := by
  funext j
  fin_cases j <;> simp [br, E1, Γ, H, Fin.sum_univ_two, pderiv_mul, pderiv_pow] <;> ring

theorem br_H_Γ : br (H q) (Γ q) = fun j =>
    (((q + 2) ^ 2 : ℕ) : MvPolynomial (Fin 2) ℝ) * g (2 * q + 2) j := by
  funext j
  fin_cases j <;> simp [br, Γ, H, g, Fin.sum_univ_two, pderiv_mul, pderiv_pow] <;> ring

theorem br_g_Γ (m : ℕ) : br (g (m + 1)) (Γ q) = Hg q m := by
  funext j
  fin_cases j <;> simp [br, Γ, g, Hg, Fin.sum_univ_two, pderiv_mul, pderiv_pow] <;> ring

theorem br_K_g (m : ℕ) :
    br (Hg q (2 * q + 1)) (g (m + 1)) = fun j =>
      (((q + 2) * (m + 2 * q + 3) : ℕ) : MvPolynomial (Fin 2) ℝ) * g (m + 3 * q + 3) j := by
  funext j
  fin_cases j <;> simp [Hg, g, br, Fin.sum_univ_two, pderiv_mul, pderiv_pow] <;> ring

theorem vf_natCast_mul (k : ℕ) (F : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    vf (fun j => (k : MvPolynomial (Fin 2) ℝ) * F j) = (k : ℝ) • vf F := by
  funext x j; simp [vf]

/-! ### The one-neuron Lie algebra -/

section algebra

variable (a c : ℝ)

/-- The activation `a z^{q+2} + c` as a polynomial. -/
noncomputable def Pc : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ (q + 2) + Polynomial.C c

theorem zs0 : PolyDepthTwo.Zs (PolyRead.σP (Pc q a c)) 0 = c • vf E1 := by
  funext x j
  fin_cases j <;> simp [PolyDepthTwo.Zs, vf, E1, Pc]

theorem zs1 : PolyDepthTwo.Zs (PolyRead.σP (Pc q a c)) 1
    + (-1 : ℝ) • PolyDepthTwo.Zs (PolyRead.σP (Pc q a c)) 0 = a • vf (Γ q) := by
  funext x j
  fin_cases j <;> simp [PolyDepthTwo.Zs, vf, Γ, Pc, Polynomial.deriv] <;> ring

variable {a c}

/-- The one-neuron fields. -/
local notation "𝔅" => PolyDepthTwo.Zs (PolyRead.σP (Pc q a c))

theorem ls_E1 (hc : c ≠ 0) : LieSpan 𝔅 (vf E1) := by
  have h := (LieSpan.gen (B := 𝔅) 0).smul c⁻¹
  rw [zs0, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  exact h

theorem ls_Γ (ha : a ≠ 0) : LieSpan 𝔅 (vf (Γ q)) := by
  have h := ((LieSpan.gen (B := 𝔅) 1).add ((LieSpan.gen (B := 𝔅) 0).smul (-1))).smul a⁻¹
  rw [zs1, smul_smul, inv_mul_cancel₀ ha, one_smul] at h
  exact h

theorem ls_br {F G : Fin 2 → MvPolynomial (Fin 2) ℝ} (hF : LieSpan 𝔅 (vf F))
    (hG : LieSpan 𝔅 (vf G)) : LieSpan 𝔅 (vf (br F G)) := by
  rw [← lieBracket_vf]; exact hF.bracket hG

theorem ls_g0 (ha : a ≠ 0) (hc : c ≠ 0) : LieSpan 𝔅 (vf (g (2 * q + 2))) := by
  have h := (ls_br q (ls_br q (ls_E1 q hc) (ls_Γ q ha)) (ls_Γ q ha)).smul
    (((((q + 2) ^ 2 : ℕ) : ℝ))⁻¹)
  rw [br_E1_Γ, br_H_Γ, vf_natCast_mul, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul] at h
  exact h

/-- The exponents `m_k = 2n − 2 + k (3n − 4)`, written `m_k = (2q + 1 + k(3q + 2)) + 1`. -/
def mk (k : ℕ) : ℕ := 2 * q + 1 + k * (3 * q + 2)

theorem ls_g (ha : a ≠ 0) (hc : c ≠ 0) (k : ℕ) : LieSpan 𝔅 (vf (g (mk q k + 1))) := by
  induction k with
  | zero => simpa [mk] using ls_g0 q ha hc
  | succ k ih =>
    have hK : LieSpan 𝔅 (vf (Hg q (2 * q + 1))) := by
      rw [← br_g_Γ]; exact ls_br q (ls_g0 q ha hc) (ls_Γ q ha)
    have h := (ls_br q hK ih).smul ((((q + 2) * (mk q k + 2 * q + 3) : ℕ) : ℝ))⁻¹
    rw [br_K_g, vf_natCast_mul, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h
    have e : mk q k + 3 * q + 3 = mk q (k + 1) + 1 := by simp [mk]; ring
    rw [e] at h
    exact h

theorem ls_Hg (ha : a ≠ 0) (hc : c ≠ 0) (k : ℕ) : LieSpan 𝔅 (vf (Hg q (mk q k))) := by
  rw [← br_g_Γ]; exact ls_br q (ls_g q ha hc k) (ls_Γ q ha)

end algebra

/-! ### Rank at the points `p_i = (i + 1, 0)` -/

section rank

variable {m : ℕ}

/-- The embedding of the `j`-th coordinate: `u ↦ (u_i e_j)_i`. -/
noncomputable def ins (j : Fin 2) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → Fin 2 → ℝ) :=
  LinearMap.pi fun i => (LinearMap.single ℝ (fun _ : Fin 2 => ℝ) j).comp (LinearMap.proj i)

theorem ins_apply (j : Fin 2) (u : Fin m → ℝ) (i : Fin m) : ins j u i = Pi.single j (u i) := rfl

theorem eq_ins (v : Fin m → Fin 2 → ℝ) : v = ins 0 (fun i => v i 0) + ins 1 (fun i => v i 1) := by
  funext i j
  fin_cases j <;> simp [ins_apply]

/-- The points `λ_i = i + 1`. -/
noncomputable def lam (i : Fin m) : ℝ := (i : ℝ) + 1

theorem lam_pos (i : Fin m) : 0 < lam i := by unfold lam; positivity

theorem pow_lam_injective {e : ℕ} (he : e ≠ 0) : Function.Injective fun i : Fin m => lam i ^ e := by
  intro i j h
  have := (pow_left_inj₀ (lam_pos i).le (lam_pos j).le he).mp h
  simp only [lam, add_left_inj, Nat.cast_inj] at this
  exact Fin.ext this

theorem vf_g_at (k : ℕ) (l : ℝ) : vf (g k) ![l, 0] = Pi.single 1 (l ^ k) := by
  funext j; fin_cases j <;> simp [vf, g]

theorem vf_Hg_at (k : ℕ) (l : ℝ) :
    vf (Hg q k) ![l, 0] = Pi.single 0 (((q : ℝ) + 2) * l ^ (k + q + 2)) := by
  funext j; fin_cases j <;> simp [vf, Hg]

variable {a c : ℝ}

theorem lieEval_top (ha : a ≠ 0) (hc : c ≠ 0) :
    lieEval (fun s : ℝ => Diagonal.diag m (PolyDepthTwo.Zs (PolyRead.σP (Pc q a c)) s))
      (fun i => ![lam i, 0]) = ⊤ := by
  set L := lieEval (fun s : ℝ => Diagonal.diag m (PolyDepthTwo.Zs (PolyRead.σP (Pc q a c)) s))
      (fun i => ![lam i, 0])
  have hZ : ∀ s, ContDiff ℝ ∞ (PolyDepthTwo.Zs (PolyRead.σP (Pc q a c)) s) :=
    fun s => PolyDepthTwo.contDiff_Zs _ s
  have hφ := pow_lam_injective (m := m) (e := 3 * q + 2) (by omega)
  have h1 : L.comap (ins 1) = ⊤ := by
    refine eq_top_of_vandermonde (fun i => lam i ^ (3 * q + 2)) (fun i => lam i ^ (2 * q + 2))
      hφ (fun i => (pow_pos (lam_pos i) _).ne') _ fun k => ?_
    have h := diag_mem_lieEval (m := m) hZ (ls_g q ha hc k) (fun i => ![lam i, 0])
    simp only [vf_g_at] at h
    show ins 1 _ ∈ L
    convert h using 1
    funext i
    rw [ins_apply]
    congr 1
    rw [← pow_mul, ← pow_add]
    congr 1
    simp [mk]; ring
  have h0 : L.comap (ins 0) = ⊤ := by
    refine eq_top_of_vandermonde (fun i => lam i ^ (3 * q + 2))
      (fun i => ((q : ℝ) + 2) * lam i ^ (3 * q + 3)) hφ
      (fun i => mul_ne_zero (by positivity) (pow_pos (lam_pos i) _).ne') _ fun k => ?_
    have h := diag_mem_lieEval (m := m) hZ (ls_Hg q ha hc k) (fun i => ![lam i, 0])
    simp only [vf_Hg_at] at h
    show ins 0 _ ∈ L
    convert h using 1
    funext i
    rw [ins_apply]
    congr 1
    rw [mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    simp [mk]; ring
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
/-- **Theorem C-2** (blueprint `polynomial-rest` §4.1; paper Section `an-onepower`, depth two):
for `σ = a z^n + c`, `a c ≠ 0`, `n ≥ 2`, every network `(1, m, 1)` without biases has full Lie
rank at some parameter (the parameter `w_i = i + 1`, `W_i = 0`). -/
theorem onePower_depthTwo (a c : ℝ) (n : ℕ) (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n)
    (d : Fin (1 + 2) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hdl : d (Fin.last 2) = 1) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => a * z ^ n + c) ∅).lieRank θ
        = finrank ℝ (layered d False).Param := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  have e : (fun z : ℝ => a * z ^ (q + 2) + c) = PolyRead.σP (Pc q a c) := by
    funext z; simp [Pc]
  rw [e]
  exact PolyDepthTwo.fullRank_of_diag hd hd0 hdl _ _ (lieEval_top q ha hc)

end PolyOnePowerTwo

end ConservationLaws
