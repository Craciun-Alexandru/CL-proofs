/-
Section `an-minimal` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
the case `R` constant without biases: `σ = p + a e^{μ z}` with a polynomial `p` (which may be
zero), `a μ ≠ 0`, in a network without biases.

The paper treats this case in `an-minimal` with the power `k = 0`: `R(u_i) ∈ V_ℓ` means that
the constants belong to the variation span, and at the earliest such layer (5) reads
`1 = a σ(u) + v σ'(u)`, which gives a constant in the variation span one layer earlier. Here:
at the parameters of `PolyExp.Good` (dense, `PolyExp.exists_goodUpTo`) the variation spans
without constants `VS0` contain no nonzero constant (`noConst`), so the constants `u̇_v` of
`PolyExp.kernel_structure` vanish, the tangent kernel is zero and the Lie rank is full.
-/
import ConservationLaws.PolyExp.Kernel
import ConservationLaws.Dilation.RationalClass

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace PolyExp

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-- The generators of the variation span of the layer `n + 2` without biases. -/
def gen0 (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (n : ℕ) :
    Set (ℝ → ℝ) :=
  {f | ∃ v : LayeredVertex d, v.1.val = n + 1 ∧
    (f = (fun x => σ (P v x)) ∨ ∃ w ∈ V, f = fun x => deriv σ (P v x) * w x)}

/-- The space `V_{n+1}` of the paper without biases: no constants are added. -/
noncomputable def VS0 (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) : ℕ → Submodule ℝ (ℝ → ℝ)
  | 0 => Submodule.span ℝ {fun x : ℝ => x}
  | n + 1 => Submodule.span ℝ (gen0 σ P (VS0 σ P n) n)

theorem VS0_le_VS (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) : ∀ n, VS0 σ P n ≤ VS σ P n := by
  intro n
  induction n with
  | zero =>
    rw [VS0, VS]
    exact Submodule.span_mono (by simp)
  | succ n ih =>
    rw [VS0]
    refine Submodule.span_le.mpr ?_
    rintro f ⟨v, hv, rfl | ⟨w, hw, rfl⟩⟩
    · exact sigma_mem_VS σ P hv
    · exact mul_mem_VS σ P hv (ih hw)

/-- Every element of `V_{n+2}` is a sum over the neurons of the layer `n + 1`. -/
theorem VS0_rep (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) {f : ℝ → ℝ}
    (hf : f ∈ VS0 σ P (n + 1)) :
    ∃ (c : LayeredVertex d → ℝ) (w : LayeredVertex d → ℝ → ℝ), (∀ v, w v ∈ VS0 σ P n) ∧
      ∀ x, f x = ∑ v ∈ lev d (n + 1), (c v * σ (P v x) + deriv σ (P v x) * w v x) := by
  rw [VS0] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v0, hv0, rfl | ⟨w0, hw0, rfl⟩⟩ := hf
    · refine ⟨fun v => if v = v0 then 1 else 0, fun _ => 0, fun _ => Submodule.zero_mem _,
        fun x => ?_⟩
      rw [Finset.sum_eq_single v0]
      · simp
      · intro v _ hne
        simp [hne]
      · intro hn
        exact absurd (mem_lev.mpr hv0) hn
    · refine ⟨fun _ => 0, fun v => if v = v0 then w0 else 0, fun v => ?_, fun x => ?_⟩
      · by_cases hv : v = v0
        · simp only [hv, if_true]
          exact hw0
        · simp only [hv, if_false]
          exact Submodule.zero_mem _
      · rw [Finset.sum_eq_single v0]
        · simp
        · intro v _ hne
          simp [hne]
        · intro hn
          exact absurd (mem_lev.mpr hv0) hn
  | zero =>
    exact ⟨fun _ => 0, fun _ => 0, fun _ => Submodule.zero_mem _, fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c1, w1, hw1, h1⟩ := hf
    obtain ⟨c2, w2, hw2, h2⟩ := hg
    refine ⟨fun v => c1 v + c2 v, fun v => w1 v + w2 v,
      fun v => Submodule.add_mem _ (hw1 v) (hw2 v), fun x => ?_⟩
    rw [Pi.add_apply, h1 x, h2 x, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [Pi.add_apply]
    ring
  | smul a f _ hf =>
    obtain ⟨c1, w1, hw1, h1⟩ := hf
    refine ⟨fun v => a * c1 v, fun v => a • w1 v, fun v => Submodule.smul_mem _ _ (hw1 v),
      fun x => ?_⟩
    rw [Pi.smul_apply, h1 x, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- Without biases the variations of the layer `n + 1` lie in `VS0`. -/
theorem dpr_mem_VS0 (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (θ ξ : (layered d False).Param) :
    ∀ (n : ℕ) (v : LayeredVertex d), v.1.val = n + 1 → dpr σ θ ξ v ∈ VS0 σ (pr σ θ) n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have e : dpr σ θ ξ v = Graph.weight ξ (a0 hd) v • (fun x : ℝ => x) := by
      funext t
      rw [dpr_one hσ hd hd0 hv, Graph.bias_of_not_biased ξ (layered.withoutBiases d v)]
      simp
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | succ n ih =>
    intro v hv
    have e : dpr σ θ ξ v = ∑ a ∈ lev d (n + 1), (Graph.weight ξ a v • (fun x => σ (pr σ θ a x))
        + Graph.weight θ a v • (fun x => deriv σ (pr σ θ a x) * dpr σ θ ξ a x)) := by
      funext t
      rw [dpr_succ hσ hd hv, Graph.bias_of_not_biased ξ (layered.withoutBiases d v)]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_zero]
    rw [e, VS0]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha' := mem_lev.mp ha
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha', Or.inl rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha', Or.inr ⟨_, ih a ha', rfl⟩⟩))

/-- **No constants in the variation spans.** If the layers `1, …, n` are separated, a function
of `VS0 n` which is constant on `[0, 1]` vanishes there. -/
theorem noConst {μ : ℝ} (hμ : μ ≠ 0) {r : ℝ[X]}
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z) {D : ℕ} (hD : r.natDegree ≤ D)
    (P : LayeredVertex d → ℝ → ℝ) :
    ∀ n : ℕ, (∀ m < n, IndC (CS σ P D m) σ P (lev d (m + 1))) →
      ∀ f ∈ VS0 σ P n, ∀ c : ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, f x = c) → c = 0 := by
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  intro n
  induction n with
  | zero =>
    intro _ f hf c hc
    rw [VS0] at hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    have := hc 0 h0I
    simpa using this.symm
  | succ n ih =>
    intro hI f hf c hc
    obtain ⟨cc, w, hw, hrep⟩ := VS0_rep σ P n hf
    have hwV : ∀ v, w v ∈ VS σ P n := fun v => VS0_le_VS σ P n (hw v)
    have key := hI n (Nat.lt_succ_self n) (fun v x => cc v + μ * w v x)
      (fun v _ => by
        have e : (fun x => cc v + μ * w v x) = (fun _ : ℝ => cc v) + μ • w v := by
          funext x
          simp
        rw [e]
        exact Submodule.add_mem _ (const_mem_CS σ P D n _)
          (Submodule.smul_mem _ _ (VS_le_CS σ P D n (hwV v))))
      (fun x => -c - ∑ v ∈ lev d (n + 1), r.eval (P v x) * w v x)
      (by
        have e : (fun x => -c - ∑ v ∈ lev d (n + 1), r.eval (P v x) * w v x)
            = (fun _ : ℝ => -c) - ∑ v ∈ lev d (n + 1), ∑ e ∈ range (D + 1),
                r.coeff e • (fun x => P v x ^ e * w v x) := by
          funext x
          simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          congr 1
          refine sum_congr rfl fun v _ => ?_
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hD), Finset.sum_mul]
          exact sum_congr rfl fun e _ => by ring
        rw [e]
        refine Submodule.sub_mem _ (const_mem_CS σ P D n _) (Submodule.sum_mem _ fun v hv => ?_)
        refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
        exact pow_mul_mem_CS σ P (mem_lev.mp hv) (by have := mem_range.mp he; omega) (hwV v))
      (fun x hx => by
        have h1 := hc x hx
        rw [hrep x] at h1
        have h2 : ∑ v ∈ lev d (n + 1), (cc v * σ (P v x) + deriv σ (P v x) * w v x)
            = ∑ v ∈ lev d (n + 1), (cc v + μ * w v x) * σ (P v x)
              - ∑ v ∈ lev d (n + 1), r.eval (P v x) * w v x := by
          rw [← Finset.sum_sub_distrib]
          refine sum_congr rfl fun v _ => ?_
          rw [hrel]
          ring
        rw [h2] at h1
        linarith)
    have hcc : ∀ v ∈ lev d (n + 1), cc v = 0 := by
      intro v hv
      have h1 := ih (fun m hm => hI m (by omega)) (w v) (hw v) (-(cc v) / μ) (fun x hx => by
        have := key v hv x hx
        field_simp
        linarith)
      have h2 : -(cc v) = 0 := by
        rcases div_eq_zero_iff.mp h1 with h3 | h3
        · exact h3
        · exact absurd h3 hμ
      linarith
    have h1 := hc 0 h0I
    rw [hrep 0] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun v hv => ?_
    have h2 := key v hv 0 h0I
    rw [hcc v hv, zero_add] at h2
    have h3 := (mul_eq_zero.mp h2).resolve_left hμ
    rw [hcc v hv, h3]
    ring

/-- **The tangent kernel is zero at the good parameters, without biases.** -/
theorem kernel_eq_bot (hσ : Differentiable ℝ σ) {μ : ℝ} (hμ : μ ≠ 0) {r : ℝ[X]}
    (hrel : ∀ z, deriv σ z = μ * σ z - r.eval z) {D : ℕ} (hD : r.natDegree ≤ D)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) {θ : (layered d False).Param}
    (hG : Good σ D θ) :
    ((layered d False).family σ ∅).kernel θ = ⊥ := by
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  rw [Family.mem_kernel_iff_fderiv] at hξ
  have hker : ∀ v : LayeredVertex d, v.1.val = h → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv t _ =>
    hξ (fun _ => t) (fun _ _ => Set.notMem_empty _)
      ⟨v, (layered.isOutput_iff hd hh _).mpr hv⟩
  obtain ⟨hall, hwt, hw0⟩ := kernel_structure hσ hμ hrel hD hd hd0 hG ξ hker
  have hz : ∀ v : LayeredVertex d, 0 < v.1.val → dpr σ θ ξ v 0 = 0 := by
    intro v hv
    obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
    have hlt := v.1.isLt
    exact noConst hμ hrel hD (pr σ θ) n (fun m hm => hG.2 m (by omega)) _
      (dpr_mem_VS0 hσ hd hd0 θ ξ n v hn) _ (hall v hv)
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases h0 : a.1.val = 0
    · exact hw0 a v h0
    · by_cases hadj : (layered d False).adj a v
      · rw [hwt a v (by omega) hadj, hz a (by omega)]
        ring
      · exact Graph.weight_of_not_adj _ hadj
  · rw [Graph.bias_zero]
    exact Graph.bias_of_not_biased ξ (layered.withoutBiases d v)

end PolyExp

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation _root_.ConservationLaws.PolyExp Polynomial Module

/-- **A polynomial plus an exponential without biases** (Section `an-minimal` with `R`
constant, the power `k = 0`): for `σ = p + a e^{μ z}`, `a μ ≠ 0`, the tangent kernel is zero at
a dense set of parameters and the Lie rank is full. The polynomial `p` may be zero or constant:
without biases the exponential has no law. -/
theorem fullRankScalar_polyExp_unbiased (P : ℝ[X]) {a μ : ℝ} (ha : a ≠ 0) (hμ : μ ≠ 0) :
    FullRankScalar False (fun z => P.eval z + a * Real.exp (μ * z)) := by
  intro h d hh hd hd0 _
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => P.eval z + a * Real.exp (μ * z)) Set.univ := by
    refine (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P).add (analyticOnNhd_const.mul ?_)
    intro z _
    exact AnalyticAt.comp (g := Real.exp) (f := fun z => μ * z) analyticAt_rexp
      (analyticAt_const.mul analyticAt_id)
  have hσd : Differentiable ℝ (fun z : ℝ => P.eval z + a * Real.exp (μ * z)) := fun z =>
    (hσ z (Set.mem_univ _)).differentiableAt
  have hrel : ∀ z : ℝ, deriv (fun z : ℝ => P.eval z + a * Real.exp (μ * z)) z
      = μ * (P.eval z + a * Real.exp (μ * z)) - (C μ * P - derivative P).eval z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => P.eval z + a * Real.exp (μ * z))
        ((derivative P).eval z + a * (Real.exp (μ * z) * (μ * 1))) z :=
      (Polynomial.hasDerivAt P z).add ((((hasDerivAt_id z).const_mul μ).exp).const_mul a)
    rw [h1.deriv]
    simp only [eval_sub, eval_mul, eval_C]
    ring
  obtain ⟨θ, -, hG⟩ := exists_goodUpTo (wb := False) hσ (indep2_polyExp P ha hμ) hd hd0
    (C μ * P - derivative P).natDegree h Set.univ isOpen_univ Set.univ_nonempty
  refine ⟨θ, ?_⟩
  have hk := kernel_eq_bot hσd hμ hrel le_rfl hd hd0 (by omega) hG
  have key := (layered d False).finrank_le_lieRank_add_kernel
    (fun z => P.eval z + a * Real.exp (μ * z)) θ
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

/-- What is left of `algRemUnbiased`: `σ` algebraic over the polynomials, without biases
(Sections `an-minimal`, `an-rad`). Statement only. -/
def algUnbiased : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → RatRel σ → ¬ Transc σ →
    FullRankScalar False σ

theorem algRemUnbiased_of_alg (h : algUnbiased) : algRemUnbiased := by
  rintro σ hσ h1 hrel (htr | ⟨r, K, μ, hK, hμ, rfl⟩)
  · exact h σ hσ h1 hrel htr
  · exact fullRankScalar_polyExp_unbiased r hK hμ

/-- **Theorem `an-main` without biases**, given the two class statements for polynomial
activations and the case of an algebraic `σ` with `1, σ, σ'` dependent. -/
theorem withoutBiases_of_two (h1 : polyTwoPowers) (h2 : onePower) (h4 : algUnbiased) :
    withoutBiases :=
  withoutBiases_of_three h1 h2 (algRemUnbiased_of_alg h4)

end AnalyticStatement

end ConservationLaws
