/-
**The threshold of Theorem `app-s-thm:two` (ii) for several outputs** (sections/appendix/
c-no-laws.tex). For one output the theorem says: if `σ` is resonant with a polynomial of degree
`≤ p`, then `N(θ) ≠ 0` for every `θ` as soon as `m > binom(d_0 + p, p)`. For `d_2 ≥ 2` outputs
this threshold is not enough; the proved statement (`TwoLayer.kernel_ne_bot_of_resonance`) has
`m > d_2 · binom(d_0 + p, p)`.

Counterexample: `σ = s + 1` with `s = c_± |z|^r` of class (P), not a polynomial (for instance
`|z|^{3/2} + 1`), is resonant: `-r σ + z σ' = -r` (`p = 0`). Take the network `(2, 2, 2)` without
biases and `θ_c` with `w_1 = e_1`, `w_2 = e_2`, `a_1 = e_1`, `a_2 = e_2`. Then `m = 2 > 1 =
binom(2, 0)`, but `N(θ_c) = 0` (`TwoCount.counter_kernel_eq_bot`).

Proof: the constant `1` only adds `∑_k ȧ_{k,o}` to the output-bias term of the relation
`app-eq:two-rel`, so the claim of `app-thm:two-count` applies and gives `ẇ_k = t_k w_k`,
`ȧ_{k,o} = -r t_k a_{k,o}`; the constant term gives `∑_k ȧ_{k,o} = -r t_o = 0` for each `o`.
-/
import ConservationLaws.TwoCount.Multi

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoCount

open scoped Classical
open Finset Polynomial Set TwoLayer

variable {cp cm r : ℝ}

/-- The architecture `(2, 2, 2)`. -/
abbrev dC : Fin 3 → ℕ := fun _ => 2

theorem dC_pos : ∀ ℓ, 0 < dC ℓ := fun _ => by norm_num

/-- The parameter `θ_c`: `w_k = e_k`, `a_k = e_k`. -/
noncomputable def thetaC : (layered dC False).Param :=
  Graph.paramOf (fun a v => if a.2.val = v.2.val then 1 else 0) fun _ => 0

theorem weight_thetaC (ℓ ℓ' : Fin 3) (i k : Fin 2) (h : ℓ.val + 1 = ℓ'.val) :
    Graph.weight thetaC ⟨ℓ, i⟩ ⟨ℓ', k⟩ = if i = k then 1 else 0 := by
  rw [thetaC, Graph.weight_paramOf, if_pos (show (layered dC False).adj ⟨ℓ, i⟩ ⟨ℓ', k⟩ from h)]
  simp only [Fin.val_inj]

theorem counter_kernel_eq_bot (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r) :
    ((layered dC False).family (fun z => sP cp cm r z + 1) {0}).kernel thetaC = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  have hd := dC_pos
  have hK : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ (fun z => sP cp cm r z + 1) z :=
    fun z hz => ((isActivation_powerAbout cp cm 0 hr0).differentiableAt hz).add_const _
  -- the relation for `s`, with the output-bias term `γ_{0,o} + ∑_k ȧ_{k,o}`
  let R : Fin 2 → TwoLayer.Rel ((layered dC False).Input → ℝ) (Fin 2) := fun o =>
    { relOut thetaC ξ o with γ0 := (relOut thetaC ξ o).γ0 + ∑ k, (relOut thetaC ξ o).α k }
  have hrel : ∀ o, ∀ x, (R o).Good x → (R o).Phi (sP cp cm r) x = 0 := by
    intro o x hx
    have h := relOut_Phi hd hK hξ o x fun k => by simpa using hx k
    rw [← h]
    simp only [R, Rel.Phi, Rel.term, deriv_add_const, mul_add, add_mul, mul_one,
      Finset.sum_add_distrib]
    ring
  have hw : ∀ k : Fin 2, ∃ i : Fin 2, Graph.weight thetaC ⟨0, i⟩ ⟨1, k⟩ ≠ 0 := fun k =>
    ⟨k, by rw [weight_thetaC _ _ _ _ rfl, if_pos rfl]; norm_num⟩
  have hpar : ∀ j k : Fin 2, j ≠ k → ∀ s : ℝ,
      ∃ i : Fin 2, Graph.weight thetaC ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight thetaC ⟨0, i⟩ ⟨1, k⟩ :=
    fun j k hjk s => ⟨j, by
      rw [weight_thetaC _ _ _ _ rfl, weight_thetaC _ _ _ _ rfl, if_pos rfl, if_neg hjk]
      norm_num⟩
  have hφ : ∀ o k, (R o).φ k ≠ 0 := fun o => relOut_phi_ne hd thetaC ξ o hw
  have hpar' : ∀ o, ∀ j k, j ≠ k → ∀ s : ℝ, (R o).φ j ≠ s • (R o).φ k ∨
      (R o).c j ≠ s * (R o).c k := fun o j k hjk s => Or.inl (relOut_par hd thetaC ξ o hpar j k hjk s)
  have ha : ∀ k o, (R o).a k = if k = o then 1 else 0 := fun k o =>
    weight_thetaC 1 2 k o rfl
  -- the claim, from the output `k`
  have hcl : ∀ k, ∃ t : ℝ, (R k).ψ k = t • (R k).φ k ∧ (R k).γ k = t * (R k).c k := fun k => by
    obtain ⟨t, h1, h2, -⟩ := claim_of_ne hr0 hcls (hφ k) (hpar' k) (hrel k) (k := k)
      (by rw [ha, if_pos rfl]; norm_num)
    exact ⟨t, h1, h2⟩
  choose t ht using hcl
  have hα : ∀ o k, (R o).α k = -(r * t k * (R o).a k) := by
    intro o k
    obtain ⟨x, hxk, hx⟩ := exists_generic_aff (R o).φ (R o).c k (hφ o k)
      fun j hj => hpar' o j k hj
    obtain ⟨e, he⟩ := exists_eq_one (hφ o k)
    have h2 := (step_gen hr0 hcls (hrel o) hxk hx he).2
    have hψe : (R o).ψ k e = t k := by
      have e1 : (R o).ψ k = t k • (R o).φ k := (ht k).1
      rw [e1, LinearMap.smul_apply, he, smul_eq_mul, mul_one]
    rw [h2, hψe]
  have htt : ∀ o k, ∃ s : ℝ, (R o).ψ k = s • (R o).φ k ∧ (R o).γ k = s * (R o).c k ∧
      (R o).α k = -(r * s * (R o).a k) := fun o k => ⟨t k, (ht k).1, (ht k).2, hα o k⟩
  -- the constant term: `∑_k ȧ_{k,o} = -r t_o = 0`
  have ht0 : ∀ o, t o = 0 := by
    intro o
    have h := gamma0_eq_zero (hφ o) (hpar' o) (hrel o) 0 (htt o)
    have hb : (relOut thetaC ξ o).γ0 = 0 :=
      Graph.bias_of_not_biased _ fun hb => hb.1
    have hs : ∑ k, (relOut thetaC ξ o).α k = -(r * t o) := by
      rw [Finset.sum_eq_single o]
      · have := hα o o; rw [ha, if_pos rfl] at this; rw [show (relOut thetaC ξ o).α o
          = (R o).α o from rfl, this]; ring
      · intro k _ hko
        have := hα o k; rw [ha, if_neg hko] at this
        rw [show (relOut thetaC ξ o).α k = (R o).α k from rfl, this]; ring
      · simp
    have : (R o).γ0 = -(r * t o) := by
      show (relOut thetaC ξ o).γ0 + ∑ k, (relOut thetaC ξ o).α k = _
      rw [hb, hs, zero_add]
    rw [this] at h
    have := mul_eq_zero.mp (neg_eq_zero.mp h)
    exact this.resolve_left hr0.ne'
  -- hence `ξ = 0`
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hav : (layered dC False).adj a v
    · obtain ⟨ℓ, i⟩ := a
      obtain ⟨ℓ', k⟩ := v
      have hadj := (layered.adj_iff (withBias := False)).mp hav
      rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
      · have hℓ' : ℓ' = 1 := Fin.ext (by simp at hadj ⊢; omega)
        subst hℓ'
        have e1 : (R k).ψ k = 0 := by rw [(ht k).1, ht0, zero_smul]
        have := LinearMap.congr_fun e1 (Pi.single (inp hd i) 1)
        simp only [R, relOut, lin_single, LinearMap.zero_apply] at this
        exact this
      · have hℓ' : ℓ' = 2 := Fin.ext (by simp at hadj ⊢; omega)
        subst hℓ'
        have := hα k i
        rw [ht0, mul_zero, zero_mul, neg_zero] at this
        exact this
      · exfalso
        have := ℓ'.isLt
        simp at hadj
        omega
    · exact Graph.weight_of_not_adj _ hav
  · rw [Graph.bias_zero]
    exact Graph.bias_of_not_biased _ fun hb => hb.1

/-- `|z|^{3/2} + 1`-type activations are resonant with `p = 0`: `-r σ + z σ' = -r`. -/
theorem resonant_sP_add_one {z : ℝ} (hz : z ≠ 0) :
    (-r) * (sP cp cm r z + 1) + (1 * z + 0) * deriv (fun z => sP cp cm r z + 1) z
      = (C (-r) : ℝ[X]).eval z := by
  rw [deriv_add_const, eval_C, one_mul, add_zero, euler_sP hz]
  ring

/-- **The one-output threshold of `app-s-thm:two` (ii) fails for two outputs.** For
`σ(z) = |z|^{3/2} + 1`, which is resonant with `p = 0` (`resonant_sP_add_one`) and is not a
polynomial on `(0, ∞)` (an elementary fact which is not formalized here), the network `(2, 2, 2)` without biases has `m = 2 > binom(2 + 0, 0)`,
and nevertheless `N(θ_c) = 0`. -/
theorem counter_threshold :
    (dC 0 + 0).choose 0 < dC 1 ∧
      ((layered dC False).family (fun z => sP 1 1 (3 / 2) z + 1) {0}).kernel thetaC = ⊥ := by
  refine ⟨by norm_num, counter_kernel_eq_bot (by norm_num) (Or.inl ⟨fun n h => ?_, by norm_num⟩)⟩
  have h2 : (2 : ℝ) * n = 3 := by rw [← h]; norm_num
  have h3 : (2 : ℤ) * n = 3 := by exact_mod_cast h2
  omega

end TwoCount

end ConservationLaws
