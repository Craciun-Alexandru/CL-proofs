/-
The moves of one hidden neuron used in step (iv) of the proof of Proposition `prop:onelayer`.

For the hidden neuron `k`, a direction `(v, β)` of its row `(w_k, b_k)` and a sign `s = ±1`,
`Psi θ ε` moves the row of `k` to `(w_k + ε v, b_k + ε β)` and replaces `a_k` by
`A(θ, ε) = s √(a_k² + 2 (N(θ, ε) - N(θ, 0)))`, where `N(θ, ε) = p/2 (‖w_k + ε v‖² + (b_k + ε β)²)
+ q (b_k + ε β)`. So the balance `Λ_k = p/2 (‖w_k‖² + b_k²) + q b_k - a_k²/2` of the neuron does
not change, and all other coordinates are fixed.
-/
import ConservationLaws.OneLayer.Affine

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set Filter TwoLayer Polynomial

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

section move

variable (p q s β : ℝ) (k : Fin (D 1)) (v : (layered D True).Input → ℝ)

/-- The direction `(v, β)` in the row of the hidden neuron `k`. -/
noncomputable def dirV : (layered D True).Param :=
  ∑ i, v i • EuclideanSpace.single (iW hd k i) (1 : ℝ) + β • EuclideanSpace.single (iB hd k) 1

/-- The direction of the coordinate `a_k`. -/
noncomputable def eA : (layered D True).Param := EuclideanSpace.single (iA hd k) 1

/-- `N(θ, ε) = p/2 (‖w_k + ε v‖² + (b_k + ε β)²) + q (b_k + ε β)`. -/
noncomputable def Nsh (θ : (layered D True).Param) (ε : ℝ) : ℝ :=
  p / 2 * (∑ i, (θ (iW hd k i) + ε * v i) ^ 2 + (θ (iB hd k) + ε * β) ^ 2)
    + q * (θ (iB hd k) + ε * β)

/-- `a_k² + 2 (N(θ, ε) - N(θ, 0))`, the square of the new `a_k`. -/
noncomputable def Sq (θ : (layered D True).Param) (ε : ℝ) : ℝ :=
  θ (iA hd k) ^ 2 + 2 * (Nsh hd p q β k v θ ε - Nsh hd p q β k v θ 0)

/-- The new `a_k`: `s √(a_k² + 2 (N(θ, ε) - N(θ, 0)))`. -/
noncomputable def Amv (θ : (layered D True).Param) (ε : ℝ) : ℝ :=
  s * Real.sqrt (Sq hd p q β k v θ ε)

/-- **The move along the level set of the balance of the neuron `k`.** -/
noncomputable def Psi (θ : (layered D True).Param) (ε : ℝ) : (layered D True).Param :=
  θ + ε • dirV hd β k v + (Amv hd p q s β k v θ ε - θ (iA hd k)) • eA hd k

theorem dirV_apply (idx : (layered D True).Index) :
    dirV hd β k v idx
      = ∑ i, v i * (if idx = iW hd k i then 1 else 0) + β * (if idx = iB hd k then 1 else 0) := by
  simp [dirV, Pi.single_apply]

/-- `∂_ε N(θ, ε) = p (⟨w_k + ε v, v⟩ + (b_k + ε β) β) + q β`. -/
noncomputable def Mder (θ : (layered D True).Param) (ε : ℝ) : ℝ :=
  p * (∑ i, (θ (iW hd k i) + ε * v i) * v i + (θ (iB hd k) + ε * β) * β) + q * β

theorem eA_apply (idx : (layered D True).Index) :
    eA hd k idx = if idx = iA hd k then 1 else 0 := by
  simp [eA]

theorem Psi_apply (θ : (layered D True).Param) (ε : ℝ) (idx : (layered D True).Index) :
    Psi hd p q s β k v θ ε idx = θ idx + ε * dirV hd β k v idx
      + (Amv hd p q s β k v θ ε - θ (iA hd k)) * eA hd k idx := by
  simp [Psi]

variable {k}

theorem dirV_iW (i : (layered D True).Input) : dirV hd β k v (iW hd k i) = v i := by
  rw [dirV_apply]
  simp [iW_inj hd, iW_ne_iB hd]

theorem dirV_iB : dirV hd β k v (iB hd k) = β := by
  rw [dirV_apply]
  simp [(iW_ne_iB hd _ _ _).symm]

theorem dirV_iW_ne {j : Fin (D 1)} (hjk : j ≠ k) (i : (layered D True).Input) :
    dirV hd β k v (iW hd j i) = 0 := by
  rw [dirV_apply]
  simp [iW_inj hd, iW_ne_iB hd, hjk]

theorem dirV_iB_ne {j : Fin (D 1)} (hjk : j ≠ k) : dirV hd β k v (iB hd j) = 0 := by
  rw [dirV_apply]
  simp [iB_inj hd, (iW_ne_iB hd _ _ _).symm, hjk]

theorem dirV_iA (j : Fin (D 1)) : dirV hd β k v (iA hd j) = 0 := by
  rw [dirV_apply]
  simp [(iW_ne_iA hd _ _ _).symm, (iB_ne_iA hd _ _).symm]

theorem dirV_iO : dirV hd β k v (iO hd) = 0 := by
  rw [dirV_apply]
  simp [(iW_ne_iO hd _ _).symm, (iB_ne_iO hd _).symm]

theorem eA_iW (j : Fin (D 1)) (i : (layered D True).Input) : eA hd k (iW hd j i) = 0 := by
  simp [eA_apply, iW_ne_iA hd]

theorem eA_iB (j : Fin (D 1)) : eA hd k (iB hd j) = 0 := by
  simp [eA_apply, iB_ne_iA hd]

theorem eA_iA (j : Fin (D 1)) : eA hd k (iA hd j) = if j = k then 1 else 0 := by
  simp [eA_apply, iA_inj hd]

theorem eA_iO : eA hd k (iO hd) = 0 := by
  simp [eA_apply, (iA_ne_iO hd _).symm]

variable (θ : (layered D True).Param) (ε : ℝ)

theorem Psi_iW (i : (layered D True).Input) :
    Psi hd p q s β k v θ ε (iW hd k i) = θ (iW hd k i) + ε * v i := by
  rw [Psi_apply, dirV_iW, eA_iW]; ring

theorem Psi_iB : Psi hd p q s β k v θ ε (iB hd k) = θ (iB hd k) + ε * β := by
  rw [Psi_apply, dirV_iB, eA_iB]; ring

theorem Psi_iA : Psi hd p q s β k v θ ε (iA hd k) = Amv hd p q s β k v θ ε := by
  rw [Psi_apply, dirV_iA, eA_iA, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; ring

theorem Psi_iA_ne {j : Fin (D 1)} (hjk : j ≠ k) :
    Psi hd p q s β k v θ ε (iA hd j) = θ (iA hd j) := by
  simp only [Psi_apply, dirV_iA, eA_iA, hjk, ite_false]; ring

theorem Psi_iW_ne {j : Fin (D 1)} (hjk : j ≠ k) (i : (layered D True).Input) :
    Psi hd p q s β k v θ ε (iW hd j i) = θ (iW hd j i) := by
  rw [Psi_apply, dirV_iW_ne hd β v hjk, eA_iW]; ring

theorem Psi_iB_ne {j : Fin (D 1)} (hjk : j ≠ k) :
    Psi hd p q s β k v θ ε (iB hd j) = θ (iB hd j) := by
  rw [Psi_apply, dirV_iB_ne hd β v hjk, eA_iB]; ring

theorem Psi_iO : Psi hd p q s β k v θ ε (iO hd) = θ (iO hd) := by
  rw [Psi_apply, dirV_iO, eA_iO]; ring

theorem u_Psi_ne {j : Fin (D 1)} (hjk : j ≠ k) (x : (layered D True).Input → ℝ) :
    u hd (Psi hd p q s β k v θ ε) j x = u hd θ j x := by
  simp only [u, Psi_iW_ne hd p q s β v θ ε hjk, Psi_iB_ne hd p q s β v θ ε hjk]

theorem u_Psi_self (x : (layered D True).Input → ℝ) :
    u hd (Psi hd p q s β k v θ ε) k x = u hd θ k x + ε * (∑ i, v i * x i + β) := by
  simp only [u, Psi_iW, Psi_iB, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have : ∑ i, ε * v i * x i = ∑ i, ε * (v i * x i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

/-- `N(θ, ε)` only depends on the row of `k`. -/
theorem Nsh_congr {θ θ' : (layered D True).Param} (hW : ∀ i, θ' (iW hd k i) = θ (iW hd k i))
    (hB : θ' (iB hd k) = θ (iB hd k)) (ε : ℝ) :
    Nsh hd p q β k v θ' ε = Nsh hd p q β k v θ ε := by
  simp only [Nsh, hW, hB]

theorem Sq_zero : Sq hd p q β k v θ 0 = θ (iA hd k) ^ 2 := by
  simp [Sq]

/-- `Psi θ 0 = θ` if `s a_k > 0`. -/
theorem Psi_zero (hs : s = 1 ∨ s = -1) (ha : 0 < s * θ (iA hd k)) :
    Psi hd p q s β k v θ 0 = θ := by
  have hA : Amv hd p q s β k v θ 0 = θ (iA hd k) := by
    rw [Amv, Sq_zero, Real.sqrt_sq_eq_abs]
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  simp [Psi, hA]

/-! ### Derivatives -/

theorem hasDerivAt_Nsh :
    HasDerivAt (fun ε => Nsh hd p q β k v θ ε) (Mder hd p q β k v θ ε) ε := by
  have h1 : ∀ i, HasDerivAt (fun ε : ℝ => (θ (iW hd k i) + ε * v i) ^ 2)
      (2 * (θ (iW hd k i) + ε * v i) * v i) ε := by
    intro i
    exact ((((hasDerivAt_id ε).mul_const (v i)).const_add (θ (iW hd k i))).fun_pow 2).congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun ε : ℝ => (θ (iB hd k) + ε * β) ^ 2)
      (2 * (θ (iB hd k) + ε * β) * β) ε :=
    ((((hasDerivAt_id ε).mul_const β).const_add (θ (iB hd k))).fun_pow 2).congr_deriv
      (by simp)
  have h3 : HasDerivAt (fun ε : ℝ => θ (iB hd k) + ε * β) β ε := by
    simpa using ((hasDerivAt_id ε).mul_const β).const_add (θ (iB hd k))
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).fun_add h2).const_mul
    (p / 2)).fun_add (h3.const_mul q)
  refine h.congr_deriv ?_
  have e : ∑ i, 2 * (θ (iW hd k i) + ε * v i) * v i
      = 2 * ∑ i, (θ (iW hd k i) + ε * v i) * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Mder]
  ring

theorem hasDerivAt_Sq :
    HasDerivAt (fun ε => Sq hd p q β k v θ ε) (2 * Mder hd p q β k v θ ε) ε :=
  (((hasDerivAt_Nsh hd p q β v θ ε).sub_const (Nsh hd p q β k v θ 0)).const_mul 2).const_add
    (θ (iA hd k) ^ 2)

theorem hasDerivAt_Amv (hS : Sq hd p q β k v θ ε ≠ 0) :
    HasDerivAt (fun ε => Amv hd p q s β k v θ ε)
      (s * Mder hd p q β k v θ ε / Real.sqrt (Sq hd p q β k v θ ε)) ε := by
  have h := ((hasDerivAt_Sq hd p q β v θ ε).sqrt hS).const_mul s
  refine h.congr_deriv ?_
  rw [mul_div_mul_left _ _ two_ne_zero, mul_div_assoc]

theorem hasDerivAt_Psi (hS : Sq hd p q β k v θ ε ≠ 0) :
    HasDerivAt (fun ε => Psi hd p q s β k v θ ε)
      (dirV hd β k v + (s * Mder hd p q β k v θ ε / Real.sqrt (Sq hd p q β k v θ ε)) • eA hd k)
      ε := by
  have h1 := ((hasDerivAt_id ε).smul_const (dirV hd β k v)).const_add θ
  have h2 := ((hasDerivAt_Amv hd p q s β v θ ε hS).sub_const (θ (iA hd k))).smul_const (eA hd k)
  refine (h1.add h2).congr_deriv ?_
  simp

/-! ### Translations which do not touch the neuron `k` -/

theorem Amv_add {e : (layered D True).Param} (hW : ∀ i, e (iW hd k i) = 0)
    (hB : e (iB hd k) = 0) (hA : e (iA hd k) = 0) (t : ℝ) :
    Amv hd p q s β k v (θ + t • e) ε = Amv hd p q s β k v θ ε := by
  have hW' : ∀ i, (θ + t • e) (iW hd k i) = θ (iW hd k i) := fun i => by simp [hW]
  have hB' : (θ + t • e) (iB hd k) = θ (iB hd k) := by simp [hB]
  have hA' : (θ + t • e) (iA hd k) = θ (iA hd k) := by simp [hA]
  unfold Amv Sq
  rw [Nsh_congr hd p q β v hW' hB', Nsh_congr hd p q β v hW' hB', hA']

/-- Translating `θ` along a direction which does not touch the neuron `k` commutes with the
move. -/
theorem Psi_add {e : (layered D True).Param} (hW : ∀ i, e (iW hd k i) = 0)
    (hB : e (iB hd k) = 0) (hA : e (iA hd k) = 0) (t : ℝ) :
    Psi hd p q s β k v (θ + t • e) ε = Psi hd p q s β k v θ ε + t • e := by
  have hA' : (θ + t • e) (iA hd k) = θ (iA hd k) := by simp [hA]
  unfold Psi
  rw [Amv_add hd p q s β v θ ε hW hB hA, hA']
  abel

theorem coord_add_eA (t : ℝ) : (θ + t • eA hd k) (iA hd k) = θ (iA hd k) + t := by
  simp [eA_iA]

theorem Psi_add_eA (t : ℝ) :
    Psi hd p q s β k v (θ + t • eA hd k) ε = Psi hd p q s β k v θ ε
      + (Amv hd p q s β k v (θ + t • eA hd k) ε - Amv hd p q s β k v θ ε) • eA hd k := by
  unfold Psi
  rw [coord_add_eA]
  module

theorem hasDerivAt_Amv_eA (hS : Sq hd p q β k v θ ε ≠ 0) :
    HasDerivAt (fun t : ℝ => Amv hd p q s β k v (θ + t • eA hd k) ε)
      (s * θ (iA hd k) / Real.sqrt (Sq hd p q β k v θ ε)) 0 := by
  have hW' : ∀ (t : ℝ) i, (θ + t • eA hd k) (iW hd k i) = θ (iW hd k i) := fun t i => by
    simp [eA_iW]
  have hB' : ∀ t : ℝ, (θ + t • eA hd k) (iB hd k) = θ (iB hd k) := fun t => by simp [eA_iB]
  set c := 2 * (Nsh hd p q β k v θ ε - Nsh hd p q β k v θ 0)
  have e1 : (fun t : ℝ => Amv hd p q s β k v (θ + t • eA hd k) ε)
      = fun t => s * Real.sqrt ((θ (iA hd k) + t) ^ 2 + c) := by
    funext t
    unfold Amv Sq
    rw [Nsh_congr hd p q β v (hW' t) (hB' t), Nsh_congr hd p q β v (hW' t) (hB' t),
      coord_add_eA]
  rw [e1]
  have hg : HasDerivAt (fun t : ℝ => (θ (iA hd k) + t) ^ 2 + c) (2 * θ (iA hd k)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add (θ (iA hd k))).fun_pow 2).add_const c
    refine this.congr_deriv ?_
    simp
  have hS' : (θ (iA hd k) + 0) ^ 2 + c ≠ 0 := by
    simpa [Sq, c] using hS
  have h := (hg.sqrt hS').const_mul s
  refine h.congr_deriv ?_
  have : (θ (iA hd k) + 0) ^ 2 + c = Sq hd p q β k v θ ε := by simp [Sq, c]
  rw [this, mul_div_mul_left _ _ two_ne_zero, mul_div_assoc]

/-! ### Continuity -/

theorem continuous_Sq : Continuous fun z : ℝ × (layered D True).Param => Sq hd p q β k v z.2 z.1 := by
  have hc : ∀ idx, Continuous fun z : ℝ × (layered D True).Param => z.2 idx := fun idx =>
    (continuous_coord idx).comp continuous_snd
  unfold Sq Nsh
  fun_prop

theorem continuous_Psi :
    Continuous fun z : ℝ × (layered D True).Param => Psi hd p q s β k v z.2 z.1 := by
  have hc : ∀ idx, Continuous fun z : ℝ × (layered D True).Param => z.2 idx := fun idx =>
    (continuous_coord idx).comp continuous_snd
  have hS := continuous_Sq hd p q β (k := k) v
  unfold Psi Amv
  fun_prop

end move

end OneLayer

end ConservationLaws
