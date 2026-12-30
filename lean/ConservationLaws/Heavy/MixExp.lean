/-
**The exponent comparison for the bias-free tail** (blueprint `polynomial-heavy` §4.4, proof of
L-mix(H), "Along rays `s A` …").

For the tail `H` (`layered (dt d) False`) with `σ = a z^n + c`, `n ≥ 2`, along a ray of inputs
`s ↦ s x` the pre-activations of the first hidden layer are linear in `s`, and every later
activation is a polynomial in `s^n` (`act_smul_pow`). So the output is `≡ e mod n` in `s`, with
`e = 1` for depth one (`h = 1`) and `e = 0` otherwise (`hres_tail`), and by
`exists_res_field` every linear form of `∇_ϑ H(s A)` has the same exponents.

On the other side `∑_t W_{t,i} ∂_{W_{t,i}} H(sA) = s A_i H_i(sA)` (`HeavyA2.sum_weight_gradT`).
Multiplying the identity `dΦ(∇_ϑ H(sA)) = κ l(H_·(sA))` by `s` gives
`X · f = g` with `f`, `g` in the same residue class, so `g = 0` (`eq_zero_of_X_mul`); hence
`f = 0` and `κ l(H_·(A)) = 0`. This is `ExpMix` (`expMix`), first for `A` with all `A_i ≠ 0`
and then for all `A` by continuity.
-/
import ConservationLaws.Heavy.MixLift
import ConservationLaws.Heavy.MixExpPoly
import Mathlib.Topology.Algebra.MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Heavy

namespace Mix

open PolySplit PolyRead PolyBiasedNet HeavyA2 Graph Module Set PolyB2
open scoped Classical Topology ContDiff

noncomputable section

variable {h : ℕ} {d : Fin (h + 2) → ℕ} (hd : ∀ ℓ, 0 < d ℓ)

/-! ### Exponents along rays in the tail -/

theorem bias_tail (ϑ : (layered (dt d) False).Param) (v : LayeredVertex (dt d)) :
    bias ϑ v = 0 :=
  bias_of_not_biased ϑ fun hb => hb.1

include hd in
/-- The first hidden layer is linear along rays. -/
theorem pre_smul_one (σ : ℝ → ℝ) (ϑ : (layered (dt d) False).Param)
    (x : (layered (dt d) False).Input → ℝ) (s : ℝ) {ℓ : Fin (h + 1)} (hℓ : ℓ.val = 1)
    (k : Fin (dt d ℓ)) :
    (layered (dt d) False).pre σ ϑ (s • x) ⟨ℓ, k⟩ =
      s * (layered (dt d) False).pre σ ϑ x ⟨ℓ, k⟩ := by
  have h1 : (⟨0, by omega⟩ : Fin (h + 1)).val + 1 = ℓ.val := by simp [hℓ]
  rw [layered.pre_eq_layer σ ϑ _ h1, layered.pre_eq_layer σ ϑ _ h1]
  simp only [bias_tail, add_zero]
  rw [
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [layered.act_layer_zero (dt_pos hd) _ _ _ _ rfl,
    layered.act_layer_zero (dt_pos hd) _ _ _ _ rfl, Pi.smul_apply, smul_eq_mul]
  ring

/-- A layer whose activations are polynomials in `s^n` gives pre-activations of the same kind
in the next layer. -/
theorem pre_of_prev (σ : ℝ → ℝ) (n : ℕ) (ϑ : (layered (dt d) False).Param)
    (x : (layered (dt d) False).Input → ℝ) {ℓ' ℓ : Fin (h + 1)} (h1 : ℓ'.val + 1 = ℓ.val)
    (hprev : ∀ j : Fin (dt d ℓ'), ∃ r : Polynomial ℝ,
      ∀ s : ℝ, (layered (dt d) False).act σ ϑ (s • x) ⟨ℓ', j⟩ = r.eval (s ^ n))
    (k : Fin (dt d ℓ)) : ∃ r : Polynomial ℝ,
      ∀ s : ℝ, (layered (dt d) False).pre σ ϑ (s • x) ⟨ℓ, k⟩ = r.eval (s ^ n) := by
  choose r hr using hprev
  refine ⟨∑ j, Polynomial.C (weight ϑ ⟨ℓ', j⟩ ⟨ℓ, k⟩) * r j, fun s => ?_⟩
  rw [layered.pre_eq_layer σ ϑ _ h1]
  simp only [bias_tail, add_zero]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hr]

include hd in
/-- Every activation after the first hidden layer's input is a polynomial in `s^n`. -/
theorem act_smul_pow {P : Polynomial ℝ} {a c : ℝ} {n : ℕ}
    (hP : P = Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)
    (ϑ : (layered (dt d) False).Param) (x : (layered (dt d) False).Input → ℝ) :
    ∀ m : ℕ, ∀ (ℓ : Fin (h + 1)), ℓ.val = m + 1 → ∀ k : Fin (dt d ℓ), ∃ r : Polynomial ℝ,
      ∀ s : ℝ, (layered (dt d) False).act (σP P) ϑ (s • x) ⟨ℓ, k⟩ = r.eval (s ^ n) := by
  intro m
  induction m with
  | zero =>
    intro ℓ hℓ k
    refine ⟨Polynomial.C (a * (layered (dt d) False).pre (σP P) ϑ x ⟨ℓ, k⟩ ^ n) *
      Polynomial.X + Polynomial.C c, fun s => ?_⟩
    rw [layered.act_layer_pos (dt_pos hd) _ _ _ _ (by simp [hℓ]),
      pre_smul_one hd _ ϑ x s hℓ k]
    simp only [σP, hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
    ring
  | succ m ih =>
    intro ℓ hℓ k
    have hm : m + 1 < h + 1 := by have := ℓ.isLt; omega
    obtain ⟨r, hr⟩ := pre_of_prev (σP P) n ϑ x (ℓ' := ⟨m + 1, hm⟩) (by simp [hℓ])
      (fun j => ih ⟨m + 1, hm⟩ rfl j) k
    refine ⟨P.comp r, fun s => ?_⟩
    rw [layered.act_layer_pos (dt_pos hd) _ _ _ _ (by simp [hℓ]), hr, Polynomial.eval_comp]

/-- The residue class of the tail output: `1` in depth one, `0` otherwise. -/
def eT (h : ℕ) : ℕ := if h = 1 then 1 else 0

include hd in
/-- **The output of the tail along rays** has exponents `≡ eT h mod n`. -/
theorem hres_tail (hh : 0 < h) {P : Polynomial ℝ} {a c : ℝ} {n : ℕ} (hn2 : 2 ≤ n)
    (hP : P = Polynomial.C a * Polynomial.X ^ n + Polynomial.C c)
    (x : (layered (dt d) False).Input → ℝ) (ϑ : (layered (dt d) False).Param) :
    ∃ q : Polynomial ℝ, ResZero n (eT h) q ∧
      ∀ s, (layered (dt d) False).pre (fun u => P.eval u) ϑ (s • x) (outT (wb := False) hd hh).1 =
        q.eval s := by
  by_cases h1 : h = 1
  · refine ⟨Polynomial.C ((layered (dt d) False).pre (σP P) ϑ x (outT (wb := False) hd hh).1) *
      Polynomial.X, fun j hj => ?_, fun s => ?_⟩
    · rw [Polynomial.coeff_C_mul_X]
      have : j ≠ 1 := by rintro rfl; exact hj (by simp [eT, h1])
      simp [this]
    · show (layered (dt d) False).pre (σP P) ϑ (s • x) ⟨Fin.last h, _⟩ = _
      rw [pre_smul_one hd _ ϑ x s (by simp [h1])]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
      rfl
  · have h2 : 2 ≤ h := by omega
    have hm : h - 1 < h + 1 := by omega
    obtain ⟨r, hr⟩ := pre_of_prev (σP P) n ϑ x (ℓ' := ⟨h - 1, hm⟩) (ℓ := Fin.last h)
      (by simp; omega) (fun j => act_smul_pow hd hP ϑ x (h - 2) ⟨h - 1, hm⟩ (by simp; omega) j)
      ⟨0, dt_pos hd _⟩
    refine ⟨Polynomial.expand ℝ n r, fun j hj => ?_, fun s => ?_⟩
    · rw [Polynomial.coeff_expand (by omega)]
      have : ¬ n ∣ j := fun hdv => hj (by simp [eT, h1, Nat.mod_eq_zero_of_dvd hdv])
      simp [this]
    · rw [Polynomial.expand_eval]
      exact hr s

/-! ### The exponent comparison -/

theorem tin_smul (s : ℝ) (A : Fin (dt d 0) → ℝ) :
    tin (wb := False) (s • A) = s • tin (wb := False) A := by
  funext u
  simp only [tin, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem lin_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (l : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    l v = ∑ i, v i * l (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  simp [Pi.single_apply]

variable (hh : 0 < h) (P : Polynomial ℝ)

theorem continuous_GiT (i : Fin (dt d 0)) (ϑ : Th d False) :
    Continuous fun A => GiT (wb := False) hd P i A ϑ := by
  have hb : ∀ t, Continuous fun A : Fin (dt d 0) → ℝ =>
      (layered (dt d) False).back (σP P) ϑ (tin A) (oT hd) t := by
    intro t
    obtain ⟨p, hp⟩ := isPolyFn_back (G := layered (dt d) False) P (oT hd) t
    have e : (fun A : Fin (dt d 0) → ℝ =>
        (layered (dt d) False).back (σP P) ϑ (tin A) (oT hd) t) =
        fun A => MvPolynomial.eval (xθ (G := layered (dt d) False) (tin A, ϑ)) p :=
      funext fun A => hp (tin A, ϑ)
    rw [e]
    refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun k => ?_)
    rcases k with u | k
    · simp only [xθ, Sum.elim_inl, tin]
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    · simp only [xθ, Sum.elim_inr]; exact continuous_const
  exact continuous_finsetSum _ fun t _ => continuous_const.mul (hb t)

theorem dense_ne_zero (m : ℕ) : Dense {A : Fin m → ℝ | ∀ i, A i ≠ 0} := by
  have e : {A : Fin m → ℝ | ∀ i, A i ≠ 0} = ⋂ i, (fun A : Fin m → ℝ => A i) ⁻¹' {0}ᶜ := by
    ext A; simp
  rw [e]
  exact dense_iInter_of_isOpen (fun i => isOpen_compl_singleton.preimage (continuous_apply i))
    fun i => (dense_compl_singleton (0 : ℝ)).preimage (isOpenMap_eval i)

/-- **The exponent comparison** (blueprint `polynomial-heavy` §4.4): for `σ = a z^n + c`, `n ≥ 2`,
and `κ ≠ 0`, the identity `dΦ(∇_ϑ H(A)) = κ l(H_·(A))` on an open set forces
`l(H_·(A)) = 0` there, for every `A`. -/
theorem expMix {a c : ℝ} {n : ℕ} (hn2 : 2 ≤ n)
    (hP : P = Polynomial.C a * Polynomial.X ^ n + Polynomial.C c) (κ : ℝ) (hκ : κ ≠ 0) :
    ExpMix hd hh P κ := by
  intro O hO l Φ hΦ hid A ϑ hϑ
  have key : ∀ A : Fin (dt d 0) → ℝ, (∀ i, A i ≠ 0) →
      l (fun i => GiT (wb := False) hd P i A ϑ) = 0 := by
    intro A hA
    set Λ := fderiv ℝ Φ ϑ
    have hres := hres_tail hd hh hn2 hP
    have hgrad : ∀ s : ℝ, gradT (wb := False) hd hh P (s • A) ϑ =
        ((layered (dt d) False).family (fun u => P.eval u) ∅).field ϑ (s • tin A)
          (outT hd hh) := fun s => by
      rw [gradT, tin_smul]
    obtain ⟨qΛ, hqΛ, hqΛs⟩ := exists_res_field P (outT hd hh) hres Λ (tin A) ϑ
    let μ : Fin (dt d 0) → (Th d False →L[ℝ] ℝ) := fun i =>
      ∑ t, weight ϑ ⟨0, i⟩ t • weightL (G := layered (dt d) False) ⟨0, i⟩ t
    choose qμ hqμ hqμs using fun i => exists_res_field P (outT hd hh) hres (μ i) (tin A) ϑ
    have hμ : ∀ i (s : ℝ), (qμ i).eval s = s * A i * GiT (wb := False) hd P i (s • A) ϑ := by
      intro i s
      have hw := sum_weight_gradT (wb := False) hd hh P (s • A) ϑ i
      simp only [Pi.smul_apply, smul_eq_mul] at hw
      rw [← hqμs, ← hgrad, ← hw]
      simp [μ, weightL_apply]
    have hΛ : ∀ s : ℝ, qΛ.eval s =
        κ * ∑ i, GiT (wb := False) hd P i (s • A) ϑ * l (Pi.single i 1) := by
      intro s
      rw [← hqΛs, ← hgrad, hid (s • A) ϑ hϑ, lin_pi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    set g := ∑ i, (κ * l (Pi.single i 1) / A i) • qμ i
    have hg : ResZero n (eT h) g := ResZero.sum _ fun i _ => (hqμ i).smul _
    have heq : Polynomial.X * qΛ = g := by
      refine Polynomial.funext fun s => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_X, hΛ, Polynomial.eval_finsetSum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_smul, hμ, smul_eq_mul]
      field_simp [hA i]
    have hg0 := eq_zero_of_X_mul hn2 hqΛ hg heq
    rw [hg0, mul_eq_zero] at heq
    have hq0 : qΛ = 0 := heq.resolve_left Polynomial.X_ne_zero
    have h1 := hΛ 1
    rw [hq0, Polynomial.eval_zero, one_smul, eq_comm, mul_eq_zero] at h1
    rw [lin_pi]
    exact h1.resolve_left hκ
  have hc : Continuous fun A : Fin (dt d 0) → ℝ => l (fun i => GiT (wb := False) hd P i A ϑ) :=
    l.continuous.comp (continuous_pi fun i => continuous_GiT hd P i ϑ)
  exact congrFun (hc.ext_on (dense_ne_zero _) continuous_const fun A hA => key A hA) A

end

end Mix

end Heavy

end ConservationLaws
