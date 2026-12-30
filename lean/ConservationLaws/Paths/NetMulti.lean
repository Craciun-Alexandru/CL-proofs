/-
**The step at a neuron with several predecessors** (Section `an-rad`, paragraph "Paths", step
C2 (ii); blueprint `paths`, Part C, item C2 and Gap C').

* `Paths.multiStep_of_good`: at a parameter with nonconstant pre-activations which is good
  (`Paths.GoodUpTo`: the layers separate their terms, the neurons with at least two predecessors
  have the moving-pole property), `MultiStep` holds. The label `Q` of `j` loses its components
  `Q₀, Q₂` by the moving-pole property, then `u̇_j = Q₁ u_j` and the separation of the terms of
  the layer below gives each incoming term, first on `[0, 1]`, then everywhere by analyticity.
* `Paths.mobius_poly_rel`: `σ'(z) (a z^m + b)(c z^m + d) = (ad - bc) z^{m-1} σ(z)`.
* `Paths.NoPoleStep`: **named hypothesis**, the moving-pole step (`Paths.NoPoleLocal`) for all
  architectures.
* `Paths.multiSep_of_noPoleStep`: `NoPoleStep` gives `MultiSep` (with `U` the whole space).
* `AnalyticStatement.algRadMobiusUnbiased_of_noPoleStep`: the path case of `an-rad` from the
  chain lemma in the case `b c ≠ 0` and the moving-pole step.
-/
import ConservationLaws.Paths.NetSep
import ConservationLaws.Algebraic.Data

namespace ConservationLaws

namespace Paths

open PolyExp Mobius Finset Set Polynomial Alg _root_.ConservationLaws.Dilation
open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {a b c δ : ℝ}

/-- The variations of the pre-activations are analytic. -/
theorem analytic_dpr (hσ : AnalyticOnNhd ℝ σ univ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (θ ξ : (layered d False).Param) :
    ∀ (n : ℕ) (v : LayeredVertex d), v.1.val = n + 1 → AnalyticOnNhd ℝ (dpr σ θ ξ v) univ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [show dpr σ θ ξ v = fun t => Graph.weight ξ (a0 hd) v * t + Graph.bias ξ v from
      funext (dpr_one hσd hd hd0 hv θ ξ)]
    intro t _
    exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
  | succ n ih =>
    intro v hv
    rw [show dpr σ θ ξ v = fun t => ∑ a ∈ lev d (n + 1), (Graph.weight ξ a v * σ (pr σ θ a t)
        + Graph.weight θ a v * (deriv σ (pr σ θ a t) * dpr σ θ ξ a t)) + Graph.bias ξ v from
      funext (dpr_succ (n := n) hσd hd hv θ ξ)]
    intro t _
    refine AnalyticAt.add ?_ analyticAt_const
    refine Finset.analyticAt_fun_sum _ fun a ha => ?_
    have hpa := analytic_pr hσ θ a t (mem_univ _)
    exact (analyticAt_const.mul ((hσ _ (mem_univ _)).comp hpa)).add (analyticAt_const.mul
      (((hσ.deriv _ (mem_univ _)).comp hpa).mul (ih a (mem_lev.mp ha) t (mem_univ _))))

/-- **C2 (ii) at a good parameter.** -/
theorem multiStep_of_good (hσ : AnalyticOnNhd ℝ σ univ) (hm : 1 ≤ m) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : d 0 = 1) {θ : (layered d False).Param} (hNC : NonConst σ θ)
    (hG : GoodUpTo σ m b c h θ) : MultiStep σ m b c θ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  intro j n hj hcard ξ Q hQ hL
  have hjh : n + 2 ≤ h := by have := j.1.isLt; omega
  -- the moving pole: `Q₀ = Q₂ = 0`
  have hvmem : (fun t => dpr σ θ ξ j t - Q 1 * pr σ θ j t) ∈ VS0 σ (pr σ θ) (n + 1) := by
    have e : (fun t => dpr σ θ ξ j t - Q 1 * pr σ θ j t) = dpr σ θ ξ j - Q 1 • pr σ θ j := by
      funext t
      simp
    rw [e]
    exact Submodule.sub_mem _ (dpr_mem_VS0 hσd hd hd0 θ ξ (n + 1) j hj)
      (Submodule.smul_mem _ _ (pr_mem_VS0 (σ := σ) hd hd0 θ hj))
  have hpow : ∀ x, pr σ θ j x ^ (m - 1) * pr σ θ j x = pr σ θ j x ^ m := fun x =>
    pow_sub_one_mul (by omega) _
  obtain ⟨hQ0, hQ2⟩ := hG.2 j n hj hjh hcard (Q 0) (Q 2) hQ.1 hQ.2 _ hvmem (fun x _ => by
    have e1 := hL x
    unfold quadEval at e1
    linear_combination e1 - Q 1 * hpow x)
  -- `u̇_j = Q₁ u_j` on `[0, 1]`
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1, dpr σ θ ξ j x - Q 1 * pr σ θ j x = 0 := by
    refine cancel_An (g := fun x => pr σ θ j x ^ (m - 1)) (fun x _ =>
      (analytic_dpr hσ hd hd0 θ ξ (n + 1) j hj x (mem_univ _)).sub
        (analyticAt_const.mul (analytic_pr hσ θ j x (mem_univ _))))
      ((continuousOn_univ.mp (analytic_pr hσ θ j).continuousOn).pow _).continuousOn
      (fun x _ => ?_) (fun h0 => ?_)
    · have e1 := hL x
      unfold quadEval at e1
      rw [hQ0, hQ2] at e1
      linear_combination e1 - Q 1 * hpow x
    · exact nonconst_Icc hσ hNC (v := j) (by omega) ⟨0, fun x hx => eq_zero_of_pow_eq_zero (h0 x hx)⟩
  -- the separation of the terms of the layer `n + 1`
  have hsep := hG.1 n (by omega) (fun i => Graph.weight ξ i j - Q 1 * Graph.weight θ i j)
    (fun i => Graph.weight θ i j • dpr σ θ ξ i)
    (fun i hi => Submodule.smul_mem _ _ (dpr_mem_VS0 hσd hd hd0 θ ξ n i (mem_lev.mp hi)))
    (fun x hx => by
      have e1 := hdiff x hx
      rw [dpr_succ (n := n) hσd hd hj, pr_succ (n := n) hd hj, bias_zero, bias_zero] at e1
      simp only [Pi.smul_apply, smul_eq_mul, add_zero] at e1 ⊢
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at e1
      rw [← e1]
      exact sum_congr rfl fun i _ => by ring)
  refine ⟨Q 1, fun i hi t => ?_⟩
  have hi1 := mem_lev.mp hi
  have hpi := analytic_pr hσ θ i
  have hF : AnalyticOnNhd ℝ (fun t => Graph.weight ξ i j * σ (pr σ θ i t)
      + Graph.weight θ i j * deriv σ (pr σ θ i t) * dpr σ θ ξ i t
      - Q 1 * (Graph.weight θ i j * σ (pr σ θ i t))) univ := fun t _ =>
    ((analyticAt_const.mul ((hσ _ (mem_univ _)).comp (hpi t (mem_univ _)))).add
      ((analyticAt_const.mul ((hσ.deriv _ (mem_univ _)).comp (hpi t (mem_univ _)))).mul
        (analytic_dpr hσ hd hd0 θ ξ n i hi1 t (mem_univ _)))).sub
      (analyticAt_const.mul (analyticAt_const.mul ((hσ _ (mem_univ _)).comp
        (hpi t (mem_univ _)))))
  have := eq_of_const_on_uIcc hF zero_ne_one (C := 0) (fun z hz => by
    rw [Set.uIcc_of_le zero_le_one] at hz
    have e1 := hsep i hi z hz
    simp only [Pi.smul_apply, smul_eq_mul] at e1
    linear_combination e1) t
  exact sub_eq_zero.mp this

/-- `σ'(z) (a z^m + b)(c z^m + d) = (ad - bc) z^{m-1} σ(z)` for an activation in the Möbius
normal form. -/
theorem mobius_poly_rel (hM : MobiusNormal σ m a b c δ) (hσd : Differentiable ℝ σ) (z : ℝ) :
    ((C a * X ^ m + C b) * (C c * X ^ m + C δ)).eval z * deriv σ z
      = (C (a * δ - b * c) * X ^ (m - 1)).eval z * σ z := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hM.one_le; omega⟩
  have h1 := hM.deriv_identity (hσd z)
  have h2 := hM.eq z
  simp only [Nat.add_sub_cancel] at h1 ⊢
  simp only [eval_mul, eval_add, eval_C, eval_pow, eval_X]
  linear_combination σ z * h1 - (c * z ^ (k + 1) + δ) * deriv σ z * h2

theorem mobius_P2_ne (hM : MobiusNormal σ m a b c δ) :
    (C a * X ^ m + C b) * (C c * X ^ m + C δ) ≠ 0 := by
  have hm0 : m ≠ 0 := by have := hM.one_le; omega
  refine mul_ne_zero (fun h0 => ?_) (fun h0 => ?_)
  · have e0 := congrArg (eval 0) h0
    have e1 := congrArg (eval 1) h0
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero, zero_pow hm0,
      one_pow] at e0 e1
    apply hM.det_ne
    have hb : b = 0 := by linarith
    have ha : a = 0 := by linarith
    rw [ha, hb]
    ring
  · have e0 := congrArg (eval 0) h0
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at e0
    exact hM.denom_ne 0 e0

/-- **The moving-pole step (named hypothesis)** for all bias-free architectures
`(1, d₁, …, d_{h-1}, 1)` with `h ≥ 2` (Section `an-rad`, paragraph "Paths", the
"two-predecessor moving-pole argument"; see `Paths.NoPoleLocal`). -/
def NoPoleStep (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    NoPoleLocal σ m b c d

/-- **C2 (ii) from the moving-pole step**: the good parameters are dense, and `MultiStep` holds
at them. -/
theorem multiSep_of_noPoleStep (hM : MobiusNormal σ m a b c δ) (hσ : AnalyticOnNhd ℝ σ univ)
    (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂) (hind : Indep2 σ) (hNP : NoPoleStep σ m b c) :
    MultiSep σ m b c := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  intro h d hh hd hd0 hdl
  obtain ⟨G, hG, hGd, hgood⟩ := exists_dense_good hσ hσc hd hd0
  refine ⟨univ, {θ | GoodUpTo σ m b c h θ}, isOpen_univ, univ_nonempty, fun θ _ => ?_,
    fun θ hθ _ _ hNC => multiStep_of_good hσ hM.one_le hd hd0 hNC hθ⟩
  rw [mem_closure_iff]
  intro o ho hθo
  obtain ⟨θ', hθ'O, hθ'G⟩ := exists_goodUpTo hσ hind (mobius_poly_rel hM hσd) (mobius_P2_ne hM)
    hgood (hNP h d hh hd hd0 hdl) h le_rfl (o ∩ G) (ho.inter hG) inter_subset_right
    (hGd.inter_open_nonempty o ho ⟨θ, hθo⟩)
  exact ⟨θ', hθ'O.1, hθ'G⟩

end Paths

namespace AnalyticStatement

/-- **The moving-pole step** (`Paths.NoPoleStep`) for the activations of
`algRadMobiusUnbiased`. Statement only. -/
def noPoleStepMobius : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
      d ≠ 0 → a * d - b * c ≠ 0 → (b ≠ 0 ∨ c ≠ 0) →
      (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → Paths.NoPoleStep σ m b c

theorem multiSepMobius_of_noPoleStep (hS : noPoleStepMobius) : multiSepMobius := by
  intro σ hσ hnr m a b c d hm hmin hd hdet hbc hE
  exact Paths.multiSep_of_noPoleStep (Paths.MobiusNormal.of_eq (by omega) hdet hE) hσ
    (nonconst_of_not_isRat hnr) (Alg.indep2_of_not_isRat hσ hnr)
    (hS σ hσ hnr m a b c d hm hmin hd hdet hbc hE)

/-- **`pathDescentMobius` from the moving-pole step.** -/
theorem pathDescentMobius_of_noPoleStep (hS : noPoleStepMobius) : pathDescentMobius :=
  pathDescentMobius_of_multiSep (multiSepMobius_of_noPoleStep hS)

/-- **The paper's path case** (`algRadMobiusUnbiased`) from the chain lemma in the case
`b c ≠ 0` and the moving-pole step. -/
theorem algRadMobiusUnbiased_of_noPoleStep (hC : chainMobius) (hS : noPoleStepMobius) :
    algRadMobiusUnbiased :=
  algRadMobiusUnbiased_of_multiSep hC (multiSepMobius_of_noPoleStep hS)

end AnalyticStatement

end ConservationLaws
