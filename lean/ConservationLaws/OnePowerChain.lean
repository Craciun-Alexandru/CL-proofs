/-
Section `an-onepower` of Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex),
"One neuron", `m = 1`, `d = 0`, and its iteration: the bias-free chain `(1, 1, …, 1)` with
`σ(z) = a z^n + c`, `a c ≠ 0`, `n ≥ 2`.

The paper argues with a law and the first weight: `δG(A) + λ (A - c) G'(A) = 0`, compared in
degrees modulo `n`. Here the same obstruction is used from the top: along a variation `ξ`, the
pre-activations `u_k` and their derivatives `u̇_k` are polynomials in the input, and
`u̇_{k+1} = ẇ_k (a u_k^n + c) + w_k a n u_k^{n-1} u̇_k`. If `u̇_{k+1} = 0`, then the constant
`ẇ_k c` is a multiple of the nonconstant polynomial `u_k^{n-1}`, so `ẇ_k = 0` and `u̇_k = 0`.
Hence the tangent kernel is zero when all weights are nonzero, and the Lie rank is full
(`Graph.finrank_le_lieRank_add_kernel`); no bracket is needed.

This is the case "all widths one" of the statement `AnalyticStatement.onePower`; the general
case of that statement is not proved.
-/
import ConservationLaws.AnalyticCases
import ConservationLaws.Complete
import Mathlib.Algebra.Polynomial.Degree.Lemmas

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace OnePower

open scoped Classical
open Polynomial Module

section Poly

variable (a c : ℝ) (n : ℕ) (w wd : ℕ → ℝ)

/-- The pre-activation of layer `k + 1` of the chain, as a polynomial in the input. -/
noncomputable def P : ℕ → ℝ[X]
  | 0 => C (w 0) * X
  | k + 1 => C (w (k + 1)) * (C a * P k ^ n + C c)

/-- The derivative of the pre-activation of layer `k + 1` along the variation `wd`. -/
noncomputable def Pd : ℕ → ℝ[X]
  | 0 => C (wd 0) * X
  | k + 1 => C (wd (k + 1)) * (C a * P a c n w k ^ n + C c)
      + C (w (k + 1)) * (C (a * n) * P a c n w k ^ (n - 1) * Pd k)

variable {a c n w wd}

theorem one_le_natDegree_P (ha : a ≠ 0) (hn : 1 ≤ n) (hw : ∀ k, w k ≠ 0) (k : ℕ) :
    1 ≤ (P a c n w k).natDegree := by
  induction k with
  | zero =>
    rw [P, natDegree_C_mul_X _ (hw 0)]
  | succ k ih =>
    rw [P, natDegree_C_mul (hw _), natDegree_add_C, natDegree_C_mul ha, natDegree_pow]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- If the derivative of the last pre-activation vanishes identically, the variation is zero. -/
theorem wd_eq_zero (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n) (hw : ∀ k, w k ≠ 0) :
    ∀ K, Pd a c n w wd K = 0 → ∀ k, k ≤ K → wd k = 0 := by
  intro K
  induction K with
  | zero =>
    intro h k hk
    obtain rfl : k = 0 := by omega
    rw [Pd] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact C_eq_zero.mp h1
    · exact absurd h1 X_ne_zero
  | succ K ih =>
    intro h k hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp := one_le_natDegree_P (c := c) ha (by omega : 1 ≤ m + 1) hw K
    set p := P a c (m + 1) w K with hpdef
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hp
      omega
    set Qf : ℝ[X] := C (wd (K + 1) * a) * p + C (w (K + 1) * a * ((m + 1 : ℕ) : ℝ)) * Pd a c (m + 1) w wd K
      with hQ
    have hid : Pd a c (m + 1) w wd (K + 1) = p ^ m * Qf + C (wd (K + 1) * c) := by
      rw [Pd, hQ, ← hpdef, Nat.add_sub_cancel]
      simp only [map_mul, pow_succ]
      ring
    rw [hid] at h
    have hQ0 : Qf = 0 := by
      by_contra hne
      have h1 : p ^ m * Qf = C (-(wd (K + 1) * c)) := by
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_left h
      have h2 := congrArg natDegree h1
      rw [natDegree_mul (pow_ne_zero m hp0) hne, natDegree_pow, natDegree_C] at h2
      have hm : 1 ≤ m := by omega
      have h3 : 1 ≤ m * p.natDegree := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    rw [hQ0, mul_zero, zero_add] at h
    have hwd : wd (K + 1) = 0 := by
      have h1 := C_eq_zero.mp h
      exact (mul_eq_zero.mp h1).resolve_right hc
    have hPd : Pd a c (m + 1) w wd K = 0 := by
      rw [hQ, hwd, zero_mul, map_zero, zero_mul, zero_add] at hQ0
      rcases mul_eq_zero.mp hQ0 with h1 | h1
      · exfalso
        have h2 := C_eq_zero.mp h1
        have h3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_ne_zero (mul_ne_zero (hw _) ha) h3 h2
      · exact h1
    rcases Nat.lt_or_ge k (K + 1) with hlt | hge
    · exact ih hPd k (by omega)
    · obtain rfl : k = K + 1 := by omega
      exact hwd

end Poly

section Net

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The vertex of layer `k` of the chain. -/
def vx (hd1 : ∀ ℓ, d ℓ = 1) (k : ℕ) (hk : k ≤ h) : LayeredVertex d :=
  ⟨⟨k, by omega⟩, ⟨0, by rw [hd1]; exact Nat.one_pos⟩⟩

theorem eq_vx (hd1 : ∀ ℓ, d ℓ = 1) (v : LayeredVertex d) :
    v = vx hd1 v.1.val (by have := v.1.2; omega) := by
  obtain ⟨ℓ, j⟩ := v
  have hj : j.val = 0 := by
    have h1 := j.2
    have h2 := hd1 ℓ
    omega
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

theorem vx_congr (hd1 : ∀ ℓ, d ℓ = 1) {k k' : ℕ} (e : k = k') (hk : k ≤ h) (hk' : k' ≤ h) :
    vx hd1 k hk = vx hd1 k' hk' := by
  subst e
  rfl

theorem hpos (hd1 : ∀ ℓ, d ℓ = 1) (ℓ : Fin (h + 1)) : 0 < d ℓ := by
  rw [hd1]
  exact Nat.one_pos

/-- The weights of the chain. -/
noncomputable def wseq (hd1 : ∀ ℓ, d ℓ = 1) (θ : (layered d False).Param) (k : ℕ) : ℝ :=
  if hk : k < h then Graph.weight θ (vx hd1 k hk.le) (vx hd1 (k + 1) hk) else 1

/-- The components of a variation. -/
noncomputable def wdseq (hd1 : ∀ ℓ, d ℓ = 1) (ξ : (layered d False).Param) (k : ℕ) : ℝ :=
  if hk : k < h then Graph.weight ξ (vx hd1 k hk.le) (vx hd1 (k + 1) hk) else 0

/-- The scalar input. -/
def x0 (hd1 : ∀ ℓ, d ℓ = 1) (x : (layered d False).Input → ℝ) : ℝ :=
  x ⟨vx hd1 0 (Nat.zero_le h), (layered.isInput_iff (hpos hd1) _).mpr rfl⟩

theorem sum_eq_vx (hd1 : ∀ ℓ, d ℓ = 1) {k : ℕ} (hk : k < h) (F : LayeredVertex d → ℝ)
    (hF : ∀ b, ¬ (layered d False).adj b (vx hd1 (k + 1) hk) → F b = 0) :
    ∑ b, F b = F (vx hd1 k hk.le) := by
  refine Finset.sum_eq_single _ (fun b _ hb => hF b fun hadj => hb ?_)
    (fun hne => absurd (Finset.mem_univ _) hne)
  have h1 : b.1.val + 1 = k + 1 := hadj
  exact (eq_vx hd1 b).trans (vx_congr hd1 (by omega) _ _)

theorem not_biased (v : LayeredVertex d) : ¬ (layered d False).biased v := fun hb => hb.1

theorem not_isInput_vx (hd1 : ∀ ℓ, d ℓ = 1) (k : ℕ) (hk : k + 1 ≤ h) :
    ¬ (layered d False).IsInput (vx hd1 (k + 1) hk) := fun hin =>
  absurd ((layered.isInput_iff (hpos hd1) _).mp hin) (Nat.succ_ne_zero k)

variable (a c : ℝ) (n : ℕ)

theorem pre_vx (hd1 : ∀ ℓ, d ℓ = 1) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) : ∀ k (hk : k < h),
    (layered d False).pre (fun z => a * z ^ n + c) θ x (vx hd1 (k + 1) hk)
      = (P a c n (wseq hd1 θ) k).eval (x0 hd1 x) := by
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Graph.pre_eq, Graph.bias_of_not_biased θ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by rw [Graph.weight_of_not_adj θ hb, zero_mul]),
      Graph.act_of_isInput _ θ x ((layered.isInput_iff (hpos hd1) _).mpr rfl), P]
    simp [wseq, hk, x0]
  | succ k ih =>
    intro hk
    rw [Graph.pre_eq, Graph.bias_of_not_biased θ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by rw [Graph.weight_of_not_adj θ hb, zero_mul]),
      Graph.act_of_not_isInput _ θ x (not_isInput_vx hd1 k (by omega)), ih (by omega), P]
    simp [wseq, hk]

theorem fderiv_vx (hd1 : ∀ ℓ, d ℓ = 1) (θ ξ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) : ∀ k (hk : k < h),
    fderiv ℝ (fun θ' : (layered d False).Param =>
        (layered d False).pre (fun z => a * z ^ n + c) θ' x (vx hd1 (k + 1) hk)) θ ξ
      = (Pd a c n (wseq hd1 θ) (wdseq hd1 ξ) k).eval (x0 hd1 x) := by
  have hσ : Differentiable ℝ fun z : ℝ => a * z ^ n + c := by fun_prop
  have hderiv : ∀ z : ℝ, deriv (fun z : ℝ => a * z ^ n + c) z = a * n * z ^ (n - 1) := by
    intro z
    simp
    ring
  intro k
  induction k with
  | zero =>
    intro hk
    rw [Graph.fderiv_pre_eq hσ, Graph.bias_of_not_biased ξ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by
        rw [Graph.weight_of_not_adj ξ hb, Graph.weight_of_not_adj θ hb, zero_mul, zero_mul,
          add_zero]),
      ite_eq_left ((layered.isInput_iff (hpos hd1) _).mpr rfl),
      Graph.act_of_isInput _ θ x ((layered.isInput_iff (hpos hd1) _).mpr rfl), Pd]
    simp [wdseq, hk, x0]
  | succ k ih =>
    intro hk
    rw [Graph.fderiv_pre_eq hσ, Graph.bias_of_not_biased ξ (not_biased _), add_zero,
      sum_eq_vx hd1 hk _ (fun b hb => by
        rw [Graph.weight_of_not_adj ξ hb, Graph.weight_of_not_adj θ hb, zero_mul, zero_mul,
          add_zero]),
      ite_eq_right (not_isInput_vx hd1 k (by omega)),
      Graph.act_of_not_isInput _ θ x (not_isInput_vx hd1 k (by omega)), ih (by omega),
      pre_vx a c n hd1 θ x k (by omega), hderiv, Pd]
    simp [wseq, wdseq, hk]

variable {a c n}

/-- **The tangent kernel of the chain is zero** where all weights are nonzero. -/
theorem kernel_eq_bot (hd1 : ∀ ℓ, d ℓ = 1) (hh : 0 < h) (ha : a ≠ 0) (hc : c ≠ 0) (hn : 2 ≤ n)
    (θ : (layered d False).Param)
    (hθ : ∀ k (hk : k < h), Graph.weight θ (vx hd1 k hk.le) (vx hd1 (k + 1) hk) ≠ 0) :
    ((layered d False).family (fun z => a * z ^ n + c) ∅).kernel θ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  rw [Family.mem_kernel_iff_fderiv] at hξ
  have hw : ∀ k, wseq hd1 θ k ≠ 0 := by
    intro k
    unfold wseq
    split_ifs with hk
    · exact hθ k hk
    · exact one_ne_zero
  have hk1 : h - 1 < h := by omega
  have hPd : Pd a c n (wseq hd1 θ) (wdseq hd1 ξ) (h - 1) = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [eval_zero]
    have key : fderiv ℝ (fun θ' : (layered d False).Param =>
        (layered d False).pre (fun z => a * z ^ n + c) θ' (fun _ => t)
          (vx hd1 (h - 1 + 1) hk1)) θ ξ = 0 :=
      hξ (fun _ => t) (fun _ _ => Set.notMem_empty _)
        ⟨vx hd1 (h - 1 + 1) hk1, (layered.isOutput_iff (hpos hd1) hh _).mpr
          (show h - 1 + 1 = h by omega)⟩
    rw [fderiv_vx] at key
    exact key
  have hz := wd_eq_zero ha hc hn hw (h - 1) hPd
  refine Graph.ext_weight_bias (fun b v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hbv : (layered d False).adj b v
    · have h1 : b.1.val + 1 = v.1.val := hbv
      have hk : b.1.val < h := by
        have := v.1.2
        omega
      have h2 := hz b.1.val (by omega)
      unfold wdseq at h2
      rw [dite_eq_left hk] at h2
      have hv : v = vx hd1 (b.1.val + 1) hk :=
        (eq_vx hd1 v).trans (vx_congr hd1 h1.symm _ _)
      rw [congrArg₂ (Graph.weight ξ) (eq_vx hd1 b) hv]
      exact h2
    · exact Graph.weight_of_not_adj ξ hbv
  · rw [Graph.bias_zero, Graph.bias_of_not_biased ξ (not_biased _)]

/-- **Full rank for the chain** `(1, 1, …, 1)` without biases, `σ = a z^n + c`, `a c ≠ 0`,
`n ≥ 2` (Section `an-onepower`, "One neuron", `d = 0`): the case "all widths one" of the
statement `AnalyticStatement.onePower`. -/
theorem fullRank_chain (hd1 : ∀ ℓ, d ℓ = 1) (hh : 0 < h) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : 2 ≤ n) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family (fun z => a * z ^ n + c) ∅).lieRank θ
        = finrank ℝ (layered d False).Param := by
  refine ⟨(WithLp.toLp 2 fun _ => 1 : (layered d False).Param), ?_⟩
  have hθ : ∀ k (hk : k < h), Graph.weight
      (WithLp.toLp 2 fun _ => 1 : (layered d False).Param) (vx hd1 k hk.le)
        (vx hd1 (k + 1) hk) ≠ 0 := by
    intro k hk
    have hadj : (layered d False).adj (vx hd1 k hk.le) (vx hd1 (k + 1) hk) :=
      (rfl : k + 1 = k + 1)
    unfold Graph.weight
    rw [dite_eq_left hadj]
    simp
  have hk := kernel_eq_bot hd1 hh ha hc hn _ hθ
  have key := (layered d False).finrank_le_lieRank_add_kernel (fun z => a * z ^ n + c)
    (WithLp.toLp 2 fun _ => 1 : (layered d False).Param)
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end Net

end OnePower

end ConservationLaws
