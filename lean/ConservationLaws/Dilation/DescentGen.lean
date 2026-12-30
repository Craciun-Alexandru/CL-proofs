/-
The descent of `Dilation/Descent.lean` for an arbitrary sequence of spaces `Vs n` which contain
the variations of the pre-activations of the layer `n + 1`: it is enough that `Vs 0` contains
`1, x` and that `Vs (n + 1)` contains `1`, the functions `σ(u_k)` and the products `σ'(u_k) v`,
`v ∈ Vs n`. (In `Descent.lean` the space of the next layer also contains the previous one; for
rational activations this is too large.)
-/
import ConservationLaws.Dilation.Descent

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

section Net

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop} {σ : ℝ → ℝ} {s : ℕ → ℕ → ℝ}

/-- The hypotheses on the spaces `Vs n`. -/
structure VarSpaces (σ : ℝ → ℝ) (d : Fin (h + 1) → ℕ) (s : ℕ → ℕ → ℝ)
    (Vs : ℕ → Submodule ℝ (ℝ → ℝ)) : Prop where
  one0 : (fun _ : ℝ => (1 : ℝ)) ∈ Vs 0
  id0 : (fun x : ℝ => x) ∈ Vs 0
  one : ∀ n, (fun _ : ℝ => (1 : ℝ)) ∈ Vs (n + 1)
  comp : ∀ n k, k < dn d (n + 1) → (fun x => σ (s n k * (LT σ (dn d) s n).1 x)) ∈ Vs (n + 1)
  mul : ∀ n k, k < dn d (n + 1) → ∀ v ∈ Vs n,
    (fun x => deriv σ (s n k * (LT σ (dn d) s n).1 x) * v x) ∈ Vs (n + 1)
  sep : ∀ n, Sep σ (LT σ (dn d) s n).1 (Vs n) (dn d (n + 1)) (s n)

variable {Vs : ℕ → Submodule ℝ (ℝ → ℝ)}

/-- The variations of the layer `n + 1` lie in the space `Vs n`. -/
theorem mem_U' (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ)
    (hV : VarSpaces σ d s Vs)
    (hd0 : d 0 = 1) (ξ : (layered d wb).Param) :
    ∀ (n : ℕ) (ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ.val = n + 1 →
      (fun t => U σ d wb s ξ ⟨ℓ, k⟩ t) ∈ Vs n := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  intro n
  induction n with
  | zero =>
    intro ℓ k hℓ
    have hp : 0 < h + 1 := by omega
    have e : (fun t => U σ d wb s ξ ⟨ℓ, k⟩ t)
        = Graph.bias ξ ⟨ℓ, k⟩ • (fun _ : ℝ => (1 : ℝ))
          + ∑ j : Fin (d ⟨0, hp⟩), Graph.weight ξ ⟨⟨0, hp⟩, j⟩ ⟨ℓ, k⟩ • (fun x : ℝ => x) := by
      funext t
      rw [U_one hσd hd (ℓ' := ⟨0, hp⟩) rfl hℓ k ξ t]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_one]
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hV.one0)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ hV.id0)
  | succ n ih =>
    intro ℓ k hℓ
    have hp : n + 1 < h + 1 := by
      have := ℓ.2
      omega
    have hdn1 : dn d (n + 1) = d ⟨n + 1, hp⟩ := dn_val ⟨n + 1, hp⟩
    have e : (fun t => U σ d wb s ξ ⟨ℓ, k⟩ t)
        = Graph.bias ξ ⟨ℓ, k⟩ • (fun _ : ℝ => (1 : ℝ))
          + ∑ j : Fin (d ⟨n + 1, hp⟩),
            (Graph.weight ξ ⟨⟨n + 1, hp⟩, j⟩ ⟨ℓ, k⟩
                • (fun x => σ (s n j.val * (LT σ (dn d) s n).1 x))
              + s (n + 1) k.val
                • (fun x => deriv σ (s n j.val * (LT σ (dn d) s n).1 x)
                    * U σ d wb s ξ ⟨⟨n + 1, hp⟩, j⟩ x)) := by
      funext t
      rw [U_succ hσd hd hd0 (ℓ' := ⟨n + 1, hp⟩) rfl hℓ k ξ t]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hV.one n))
      (Submodule.sum_mem _ fun j _ => ?_)
    have hj : j.val < dn d (n + 1) := by
      rw [hdn1]
      exact j.2
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hV.comp n j.val hj))
      (Submodule.smul_mem _ _ (hV.mul n j.val hj _ (ih ⟨n + 1, hp⟩ j rfl)))

/-- **The descent step.** If the variation of a neuron of the layer `n + 2` vanishes on
`[0, 1]`, then so do its bias and incoming weights in `ξ` and the variations of all neurons of
the layer `n + 1`. -/
theorem descent_step' (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ)
    (hV : VarSpaces σ d s Vs)
    (hd0 : d 0 = 1) (ξ : (layered d wb).Param) {n : ℕ} {ℓ' ℓ : Fin (h + 1)}
    (hℓ' : ℓ'.val = n + 1) (hℓ : ℓ.val = n + 2) (k : Fin (d ℓ))
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, U σ d wb s ξ ⟨ℓ, k⟩ t = 0) :
    Graph.bias ξ ⟨ℓ, k⟩ = 0 ∧ (∀ j : Fin (d ℓ'), Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ = 0) ∧
      ∀ j : Fin (d ℓ'), ∀ t ∈ Set.Icc (0 : ℝ) 1, U σ d wb s ξ ⟨ℓ', j⟩ t = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have hsep := hV.sep n
  have hdn1 : dn d (n + 1) = d ℓ' := by
    rw [← hℓ']
    exact dn_val ℓ'
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j : Fin (d ℓ'), c j.val = Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ :=
    ⟨fun i => if hi : i < d ℓ' then Graph.weight ξ ⟨ℓ', ⟨i, hi⟩⟩ ⟨ℓ, k⟩ else 0,
      fun j => by simp [j.2]⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ → ℝ, ∀ j : Fin (d ℓ'),
      v j.val = s (n + 1) k.val • fun t => U σ d wb s ξ ⟨ℓ', j⟩ t :=
    ⟨fun i => if hi : i < d ℓ' then
        s (n + 1) k.val • fun t => U σ d wb s ξ ⟨ℓ', ⟨i, hi⟩⟩ t else 0,
      fun j => by simp [j.2]⟩
  have hvV : ∀ i < dn d (n + 1), v i ∈ Vs n := by
    intro i hi
    have hi' : i < d ℓ' := by
      rw [← hdn1]
      exact hi
    rw [hv ⟨i, hi'⟩]
    exact Submodule.smul_mem _ _ (mem_U' hσ hd hV hd0 ξ n ℓ' ⟨i, hi'⟩ hℓ')
  obtain ⟨h0, hcz, hvz⟩ := hsep.2 (Graph.bias ξ ⟨ℓ, k⟩) c v hvV (fun t ht => by
    rw [hdn1, Finset.sum_range, ← hU t ht, U_succ hσd hd hd0 hℓ' hℓ k ξ t]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j, hv j]
    rfl)
  refine ⟨h0, fun j => ?_, fun j t ht => ?_⟩
  · rw [← hc j]
    exact hcz j.val (by rw [hdn1]; exact j.2)
  · have h1 := hvz j.val (by rw [hdn1]; exact j.2) t ht
    rw [hv j] at h1
    have h2 : s (n + 1) k.val * U σ d wb s ξ ⟨ℓ', j⟩ t = 0 := h1
    exact (mul_eq_zero.mp h2).resolve_left ((hV.sep (n + 1)).1 k.val)

/-- **The tangent kernel at `θ0` is zero** (scalar input, with or without biases). -/
theorem kernel_θ0' (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ)
    (hV : VarSpaces σ d s Vs)
    (hd0 : d 0 = 1) (hh : 0 < h) :
    ((layered d wb).family σ ∅).kernel (θ0 d wb s) = ⊥ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  rw [Family.mem_kernel_iff_fderiv] at hξ
  -- all variations vanish
  have A : ∀ (m : ℕ) (ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ.val + m = h → 1 ≤ ℓ.val →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, U σ d wb s ξ ⟨ℓ, k⟩ t = 0 := by
    intro m
    induction m with
    | zero =>
      intro ℓ k hℓ _ t _
      exact hξ (fun _ => t) (fun _ _ => Set.notMem_empty _)
        ⟨⟨ℓ, k⟩, (layered.isOutput_iff hd hh _).mpr (by simpa using hℓ)⟩
    | succ m ih =>
      intro ℓ k hℓ h1
      have hp : ℓ.val + 1 < h + 1 := by omega
      have h2 := ih ⟨ℓ.val + 1, hp⟩ ⟨0, hd _⟩ (by simp; omega) (by simp)
      exact (descent_step' hσ hd hV hd0 ξ (n := ℓ.val - 1) (ℓ' := ℓ)
        (ℓ := ⟨ℓ.val + 1, hp⟩) (by omega) (by simp; omega) ⟨0, hd _⟩ h2).2.2 k
  have B : ∀ (ℓ' ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ'.val + 1 = ℓ.val →
      Graph.bias ξ ⟨ℓ, k⟩ = 0 ∧ ∀ j : Fin (d ℓ'), Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ = 0 := by
    intro ℓ' ℓ k hℓ
    have hA := A (h - ℓ.val) ℓ k (by have := ℓ.2; omega) (by omega)
    rcases Nat.eq_zero_or_pos ℓ'.val with h0 | hpos
    · have e0 := hA 0 ⟨le_rfl, zero_le_one⟩
      have e1 := hA 1 ⟨zero_le_one, le_rfl⟩
      rw [U_one hσd hd h0 (by omega) k ξ] at e0 e1
      simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_one] at e0 e1
      refine ⟨e0, fun j => ?_⟩
      have hℓ0 : ℓ' = 0 := Fin.ext h0
      subst hℓ0
      have : Subsingleton (Fin (d 0)) := by
        rw [hd0]
        infer_instance
      rw [e0, zero_add, Fintype.sum_subsingleton _ j] at e1
      exact e1
    · obtain ⟨hb, hw, -⟩ := descent_step' hσ hd hV hd0 ξ (n := ℓ'.val - 1) (ℓ' := ℓ')
        (ℓ := ℓ) (by omega) (by omega) k hA
      exact ⟨hb, hw⟩
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hav : (layered d wb).adj a v
    · obtain ⟨ℓ', j⟩ := a
      obtain ⟨ℓ, k⟩ := v
      exact (B ℓ' ℓ k hav).2 j
    · exact Graph.weight_of_not_adj ξ hav
  · rw [Graph.bias_zero]
    by_cases hv : (layered d wb).biased v
    · obtain ⟨-, ⟨ℓ', j⟩, ha⟩ := hv
      obtain ⟨ℓ, k⟩ := v
      exact (B ℓ' ℓ k ha).1
    · exact Graph.bias_of_not_biased ξ hv

/-- Full Lie rank at `θ0` if the scales separate the neurons of every layer. -/
theorem fullRank_of_varSpaces (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h)
    (hV : VarSpaces σ d s Vs) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  refine ⟨θ0 d wb s, ?_⟩
  have hk := kernel_θ0' (wb := wb) hσ hd hV hd0 hh
  have key := (layered d wb).finrank_le_lieRank_add_kernel σ (θ0 d wb s)
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end Net

end Dilation

end ConservationLaws
