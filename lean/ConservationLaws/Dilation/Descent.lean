/-
"Separating neurons" in Section `an-dilation` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex): if `1, σ, σ'` are independent over the polynomials, the
tangent kernel of a fully connected network with scalar input is zero at a suitable parameter,
with or without biases, and the Lie rank is full there.

The parameter: all biases zero, and all weights into the neuron `k` of the layer `ℓ` equal to a
scale `s_{ℓ,k} ≠ 0`. Then the pre-activations of the layer `ℓ` are `s_{ℓ,k} g_ℓ` with
`g_1 = x` and `g_{ℓ+1} = ∑_k σ(s_{ℓ,k} g_ℓ)`. The scales of a layer are chosen by
`Dilation.exists_scales` for the space `V_ℓ` of the possible variations `D u^ℓ[ξ]`, where
`V_1 = span{1, x}` and `V_{ℓ+1} = V_ℓ + span{σ(u_k)} + ∑_k σ'(u_k) V_ℓ`.
-/
import ConservationLaws.Dilation.Scales
import ConservationLaws.Complete
import ConservationLaws.AnalyticCases

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

/-- The conclusion of `exists_scales` on `[0, 1]`. -/
def Sep (σ : ℝ → ℝ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (m : ℕ) (s : ℕ → ℝ) : Prop :=
  (∀ k, s k ≠ 0) ∧ ∀ (c0 : ℝ) (c : ℕ → ℝ) (v : ℕ → ℝ → ℝ), (∀ k < m, v k ∈ V) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      c0 + ∑ k ∈ range m, (c k * σ (s k * g x) + v k x * deriv σ (s k * g x)) = 0) →
    c0 = 0 ∧ (∀ k < m, c k = 0) ∧ ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = 0

/-- The hypotheses of `exists_scales` on `[0, 1]`. -/
def Good (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) : Prop :=
  g ∈ An (Set.Icc (0 : ℝ) 1) ∧ (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) ∧
    Module.Finite ℝ V ∧ V ≤ An (Set.Icc (0 : ℝ) 1) ∧ (fun _ : ℝ => (1 : ℝ)) ∈ V

/-- The pair `(g, V)` of the next layer: `m` neurons with the scales `t`. -/
noncomputable def nextLT (σ : ℝ → ℝ) (p : (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ)) (t : ℕ → ℝ) (m : ℕ) :
    (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ) :=
  (fun x => ∑ k ∈ range m, σ (t k * p.1 x), layerSpace σ p.1 p.2 t m)

/-- The pair `(g_{n+1}, V_{n+1})` for the widths `dn` and the scales `s`. -/
noncomputable def LT (σ : ℝ → ℝ) (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) :
    ℕ → (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ)
  | 0 => (fun x => x, Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x})
  | n + 1 => nextLT σ (LT σ dn s n) (s n) (dn (n + 1))

theorem LT_succ_fst (σ : ℝ → ℝ) (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (LT σ dn s (n + 1)).1 x = ∑ k ∈ range (dn (n + 1)), σ (s n k * (LT σ dn s n).1 x) := rfl

theorem LT_succ_snd (σ : ℝ → ℝ) (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (n : ℕ) :
    (LT σ dn s (n + 1)).2
      = layerSpace σ (LT σ dn s n).1 (LT σ dn s n).2 (s n) (dn (n + 1)) := rfl

theorem good_zero :
    Good (fun x : ℝ => x) (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}) := by
  refine ⟨fun x _ => analyticAt_id, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    simp only at h0 h1
    linarith
  · exact Module.Finite.span_of_finite ℝ (Set.toFinite _)
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · exact fun x _ => analyticAt_const
    · exact fun x _ => analyticAt_id
  · exact Submodule.subset_span (Set.mem_insert _ _)

theorem good_next {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {g : ℝ → ℝ}
    {V : Submodule ℝ (ℝ → ℝ)} (hG : Good g V) {m : ℕ} (hm : 0 < m) {t : ℕ → ℝ}
    (hsep : Sep σ g V m t) : Good (nextLT σ (g, V) t m).1 (nextLT σ (g, V) t m).2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  have := h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (nextLT σ (g, V) t m).1 = ∑ k ∈ range m, fun x => σ (t k * g x) := by
      funext x
      simp only [nextLT, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun k _ => comp_mem_An hσ h1 _
  · rintro ⟨c, hc⟩
    have key := hsep.2 (-c) (fun _ => 1) (fun _ => 0) (fun _ _ => Submodule.zero_mem _)
      (fun x hx => by
        have h6 := hc x hx
        simp only [nextLT] at h6
        have e : ∑ k ∈ range m, ((fun _ : ℕ => (1 : ℝ)) k * σ (t k * g x)
              + (fun _ : ℕ => (0 : ℝ → ℝ)) k x * deriv σ (t k * g x)) = c := by
          rw [← h6]
          refine sum_congr rfl fun k _ => ?_
          simp only [Pi.zero_apply, zero_mul, add_zero, one_mul]
        rw [e]
        ring)
    have h7 := key.2.1 0 hm
    exact one_ne_zero h7
  · show Module.Finite ℝ (layerSpace σ g V t m)
    infer_instance
  · exact layerSpace_le_An hσ h1 h4 _ _
  · exact le_layerSpace _ _ _ _ _ h5

theorem good_LT {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {dn : ℕ → ℕ} {s : ℕ → ℕ → ℝ}
    (hdn : ∀ n, 0 < dn n)
    (hS : ∀ n, Sep σ (LT σ dn s n).1 (LT σ dn s n).2 (dn (n + 1)) (s n)) :
    ∀ n, Good (LT σ dn s n).1 (LT σ dn s n).2 := by
  intro n
  induction n with
  | zero => exact good_zero
  | succ n ih => exact good_next hσ ih (hdn (n + 1)) (hS n)

/-- Scales for all layers, chosen one layer after the other. `J n` is an additional property of
the pair `(g_n, V_n)` which the choice of the scales of a layer passes on to the next layer. -/
theorem exists_seq {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {dn : ℕ → ℕ}
    (hdn : ∀ n, 0 < dn n) (J : ℕ → (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ) → Prop)
    (h0 : J 0 (fun x : ℝ => x, Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}))
    (step : ∀ n (p : (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ)), Good p.1 p.2 → J n p →
      ∃ t : ℕ → ℝ, Sep σ p.1 p.2 (dn (n + 1)) t ∧ J (n + 1) (nextLT σ p t (dn (n + 1)))) :
    ∃ s : ℕ → ℕ → ℝ, ∀ n, Sep σ (LT σ dn s n).1 (LT σ dn s n).2 (dn (n + 1)) (s n) := by
  classical
  let pick : ℕ → (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ) → ℕ → ℝ := fun n p =>
    if H : ∃ t : ℕ → ℝ, Sep σ p.1 p.2 (dn (n + 1)) t ∧ J (n + 1) (nextLT σ p t (dn (n + 1)))
    then Classical.choose H else fun _ => 1
  let st : ℕ → (ℝ → ℝ) × Submodule ℝ (ℝ → ℝ) := fun n =>
    Nat.rec (fun x : ℝ => x, Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x})
      (fun n p => nextLT σ p (pick n p) (dn (n + 1))) n
  let s : ℕ → ℕ → ℝ := fun n => pick n (st n)
  have hst : ∀ n, LT σ dn s n = st n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show nextLT σ (LT σ dn s n) (s n) (dn (n + 1)) = nextLT σ (st n) (pick n (st n)) (dn (n + 1))
      rw [ih]
  have key : ∀ n, Good (st n).1 (st n).2 ∧ J n (st n) := by
    intro n
    induction n with
    | zero => exact ⟨good_zero, h0⟩
    | succ n ih =>
      have H := step n (st n) ih.1 ih.2
      have hp : pick n (st n) = Classical.choose H := dite_eq_left H
      have hspec := Classical.choose_spec H
      rw [← hp] at hspec
      exact ⟨good_next hσ ih.1 (hdn (n + 1)) hspec.1, hspec.2⟩
  refine ⟨s, fun n => ?_⟩
  rw [hst n]
  have H := step n (st n) (key n).1 (key n).2
  have hp : pick n (st n) = Classical.choose H := dite_eq_left H
  have hspec := Classical.choose_spec H
  rw [← hp] at hspec
  exact hspec.1


theorem LT_zero_fst (σ : ℝ → ℝ) (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (x : ℝ) :
    (LT σ dn s 0).1 x = x := rfl

theorem LT_zero_snd (σ : ℝ → ℝ) (dn : ℕ → ℕ) (s : ℕ → ℕ → ℝ) :
    (LT σ dn s 0).2 = Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x} := rfl

/-! ### The network -/

section Net

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop} {σ : ℝ → ℝ} {s : ℕ → ℕ → ℝ}

/-- The widths as a function on `ℕ` (one beyond the last layer). -/
def dn (d : Fin (h + 1) → ℕ) (n : ℕ) : ℕ := if hn : n < h + 1 then d ⟨n, hn⟩ else 1

theorem dn_val (ℓ : Fin (h + 1)) : dn d ℓ.val = d ℓ := by
  unfold dn
  rw [dite_eq_left ℓ.2]

theorem dn_pos (hd : ∀ ℓ, 0 < d ℓ) (n : ℕ) : 0 < dn d n := by
  unfold dn
  split_ifs
  · exact hd _
  · exact one_pos

/-- The parameter: biases zero, all weights into the neuron `k` of the layer `ℓ + 1` equal to
the scale `S ℓ k`. -/
noncomputable def θ0 (d : Fin (h + 1) → ℕ) (wb : Prop) (s : ℕ → ℕ → ℝ) :
    (layered d wb).Param :=
  Graph.paramOf (fun a v => s a.1.val v.2.val) (fun _ => 0)

theorem weight_θ0 {ℓ' ℓ : Fin (h + 1)} (hℓ : ℓ'.val + 1 = ℓ.val) (j : Fin (d ℓ'))
    (k : Fin (d ℓ)) :
    Graph.weight (θ0 d wb s) ⟨ℓ', j⟩ ⟨ℓ, k⟩ = s ℓ'.val k.val := by
  unfold θ0
  rw [Graph.weight_paramOf, ite_eq_left (show (layered d wb).adj ⟨ℓ', j⟩ ⟨ℓ, k⟩ from hℓ)]

theorem bias_θ0 (v : LayeredVertex d) : Graph.bias (θ0 d wb s) v = 0 := by
  unfold θ0
  rw [Graph.bias_paramOf]
  split_ifs <;> rfl

/-- The forward recursion for the derivative, for the layered architecture. -/
theorem fderiv_pre_layer (hσ : Differentiable ℝ σ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) {ℓ' ℓ : Fin (h + 1)} (hℓ : ℓ'.val + 1 = ℓ.val)
    (k : Fin (d ℓ)) (ξ : (layered d wb).Param) :
    fderiv ℝ (fun θ' : (layered d wb).Param => (layered d wb).pre σ θ' x ⟨ℓ, k⟩) θ ξ
      = ∑ j : Fin (d ℓ'), (Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (layered d wb).act σ θ x ⟨ℓ', j⟩
          + Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (if (layered d wb).IsInput ⟨ℓ', j⟩ then 0
              else deriv σ ((layered d wb).pre σ θ x ⟨ℓ', j⟩)
                * fderiv ℝ (fun θ' : (layered d wb).Param =>
                    (layered d wb).pre σ θ' x ⟨ℓ', j⟩) θ ξ))
        + Graph.bias ξ ⟨ℓ, k⟩ := by
  rw [Graph.fderiv_pre_eq hσ, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_eq_single ℓ' (fun m _ hm => ?_) (fun hm => absurd (Finset.mem_univ _) hm)
  refine Finset.sum_eq_zero fun j _ => ?_
  have hnadj : ¬ (layered d wb).adj ⟨m, j⟩ ⟨ℓ, k⟩ := by
    intro hadj
    have hadj' : m.val + 1 = ℓ.val := hadj
    exact hm (Fin.ext (by omega))
  rw [Graph.weight_of_not_adj ξ hnadj, Graph.weight_of_not_adj θ hnadj, zero_mul, zero_mul,
    add_zero]

/-- The pre-activations at `θ0` for the constant input `t`. -/
theorem pre0 (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (t : ℝ) :
    ∀ (n : ℕ) (ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ.val = n + 1 →
      (layered d wb).pre σ (θ0 d wb s) (fun _ => t) ⟨ℓ, k⟩
        = s n k.val * (LT σ (dn d) s n).1 t := by
  intro n
  induction n with
  | zero =>
    intro ℓ k hℓ
    have hp : 0 < h + 1 := by omega
    have hd0' : d ⟨0, hp⟩ = 1 := hd0
    rw [layered.pre_eq_layer σ _ _ (ℓ' := ⟨0, hp⟩) (by simp [hℓ]) k, bias_θ0, add_zero]
    have e : ∀ j : Fin (d ⟨0, hp⟩),
        Graph.weight (θ0 d wb s) ⟨⟨0, hp⟩, j⟩ ⟨ℓ, k⟩
          * (layered d wb).act σ (θ0 d wb s) (fun _ => t) ⟨⟨0, hp⟩, j⟩
        = s 0 k.val * t := by
      intro j
      rw [weight_θ0 (by simp [hℓ]),
        layered.act_layer_zero hd σ _ _ ⟨⟨0, hp⟩, j⟩ rfl]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hd0', one_smul, LT_zero_fst]
  | succ n ih =>
    intro ℓ k hℓ
    have hp : n + 1 < h + 1 := by
      have := ℓ.2
      omega
    rw [layered.pre_eq_layer σ _ _ (ℓ' := ⟨n + 1, hp⟩) (by simp [hℓ]) k, bias_θ0, add_zero]
    have e : ∀ j : Fin (d ⟨n + 1, hp⟩),
        Graph.weight (θ0 d wb s) ⟨⟨n + 1, hp⟩, j⟩ ⟨ℓ, k⟩
          * (layered d wb).act σ (θ0 d wb s) (fun _ => t) ⟨⟨n + 1, hp⟩, j⟩
        = s (n + 1) k.val
          * σ (s n j.val * (LT σ (dn d) s n).1 t) := by
      intro j
      rw [weight_θ0 (by simp [hℓ]),
        layered.act_layer_pos hd σ _ _ ⟨⟨n + 1, hp⟩, j⟩ (Nat.succ_pos n),
        ih ⟨n + 1, hp⟩ j rfl]
    have hdn1 : dn d (n + 1) = d ⟨n + 1, hp⟩ := dn_val ⟨n + 1, hp⟩
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, LT_succ_fst, hdn1,
      Finset.sum_range]

/-- The variation of the pre-activation of `v` at `θ0` in the direction `ξ`, as a function of
the constant input `t`. -/
noncomputable def U (σ : ℝ → ℝ) (d : Fin (h + 1) → ℕ) (wb : Prop) (s : ℕ → ℕ → ℝ)
    (ξ : (layered d wb).Param)
    (v : LayeredVertex d) (t : ℝ) : ℝ :=
  fderiv ℝ (fun θ' : (layered d wb).Param => (layered d wb).pre σ θ' (fun _ => t) v)
    (θ0 d wb s) ξ

theorem U_one (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {ℓ' ℓ : Fin (h + 1)}
    (hℓ' : ℓ'.val = 0) (hℓ : ℓ.val = 1) (k : Fin (d ℓ)) (ξ : (layered d wb).Param) (t : ℝ) :
    U σ d wb s ξ ⟨ℓ, k⟩ t
      = Graph.bias ξ ⟨ℓ, k⟩ + ∑ j : Fin (d ℓ'), Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * t := by
  unfold U
  rw [fderiv_pre_layer hσ _ _ (show ℓ'.val + 1 = ℓ.val by omega) k ξ, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hin : (layered d wb).IsInput ⟨ℓ', j⟩ := (layered.isInput_iff hd _).mpr hℓ'
  rw [ite_eq_left hin, mul_zero, add_zero, Graph.act_of_isInput σ _ _ hin]

theorem U_succ (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {n : ℕ}
    {ℓ' ℓ : Fin (h + 1)} (hℓ' : ℓ'.val = n + 1) (hℓ : ℓ.val = n + 2) (k : Fin (d ℓ))
    (ξ : (layered d wb).Param) (t : ℝ) :
    U σ d wb s ξ ⟨ℓ, k⟩ t
      = Graph.bias ξ ⟨ℓ, k⟩ + ∑ j : Fin (d ℓ'),
          (Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * σ (s n j.val * (LT σ (dn d) s n).1 t)
            + (s (n + 1) k.val * U σ d wb s ξ ⟨ℓ', j⟩ t)
              * deriv σ (s n j.val * (LT σ (dn d) s n).1 t)) := by
  unfold U
  rw [fderiv_pre_layer hσ _ _ (show ℓ'.val + 1 = ℓ.val by omega) k ξ, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hni : ¬ (layered d wb).IsInput ⟨ℓ', j⟩ := fun hin => by
    have h1 : ℓ'.val = 0 := (layered.isInput_iff hd _).mp hin
    omega
  rw [ite_eq_right hni, layered.act_layer_pos hd σ _ _ ⟨ℓ', j⟩ (show 0 < ℓ'.val by omega),
    pre0 hd hd0 t n ℓ' j hℓ', weight_θ0 (show ℓ'.val + 1 = ℓ.val by omega), hℓ']
  ring

/-- The variations of the layer `n + 1` lie in the space `V_{n+1}`. -/
theorem mem_U (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ)
    (hS : ∀ n, Sep σ (LT σ (dn d) s n).1 (LT σ (dn d) s n).2 (dn d (n + 1)) (s n))
    (hd0 : d 0 = 1) (ξ : (layered d wb).Param) :
    ∀ (n : ℕ) (ℓ : Fin (h + 1)) (k : Fin (d ℓ)), ℓ.val = n + 1 →
      (fun t => U σ d wb s ξ ⟨ℓ, k⟩ t) ∈ (LT σ (dn d) s n).2 := by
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
    rw [e, LT_zero_snd]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  | succ n ih =>
    intro ℓ k hℓ
    have hp : n + 1 < h + 1 := by
      have := ℓ.2
      omega
    have hdn1 : dn d (n + 1) = d ⟨n + 1, hp⟩ := dn_val ⟨n + 1, hp⟩
    have h1in := (good_LT hσ (dn_pos hd) hS n).2.2.2.2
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
    rw [e, LT_succ_snd]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (le_layerSpace _ _ _ _ _ h1in))
      (Submodule.sum_mem _ fun j _ => ?_)
    have hj : j.val < dn d (n + 1) := by
      rw [hdn1]
      exact j.2
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (comp_mem_layerSpace σ _ _ _ hj))
      (Submodule.smul_mem _ _ (mul_mem_layerSpace σ _ _ _ hj (ih ⟨n + 1, hp⟩ j rfl)))

/-- **The descent step.** If the variation of a neuron of the layer `n + 2` vanishes on
`[0, 1]`, then so do its bias and incoming weights in `ξ` and the variations of all neurons of
the layer `n + 1`. -/
theorem descent_step (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ)
    (hS : ∀ n, Sep σ (LT σ (dn d) s n).1 (LT σ (dn d) s n).2 (dn d (n + 1)) (s n))
    (hd0 : d 0 = 1) (ξ : (layered d wb).Param) {n : ℕ} {ℓ' ℓ : Fin (h + 1)}
    (hℓ' : ℓ'.val = n + 1) (hℓ : ℓ.val = n + 2) (k : Fin (d ℓ))
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, U σ d wb s ξ ⟨ℓ, k⟩ t = 0) :
    Graph.bias ξ ⟨ℓ, k⟩ = 0 ∧ (∀ j : Fin (d ℓ'), Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ = 0) ∧
      ∀ j : Fin (d ℓ'), ∀ t ∈ Set.Icc (0 : ℝ) 1, U σ d wb s ξ ⟨ℓ', j⟩ t = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  have hsep := hS n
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
  have hvV : ∀ i < dn d (n + 1), v i ∈ (LT σ (dn d) s n).2 := by
    intro i hi
    have hi' : i < d ℓ' := by
      rw [← hdn1]
      exact hi
    rw [hv ⟨i, hi'⟩]
    exact Submodule.smul_mem _ _ (mem_U hσ hd hS hd0 ξ n ℓ' ⟨i, hi'⟩ hℓ')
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
    exact (mul_eq_zero.mp h2).resolve_left ((hS (n + 1)).1 k.val)

/-- **The tangent kernel at `θ0` is zero** (scalar input, with or without biases). -/
theorem kernel_θ0 (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ)
    (hS : ∀ n, Sep σ (LT σ (dn d) s n).1 (LT σ (dn d) s n).2 (dn d (n + 1)) (s n))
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
      exact (descent_step hσ hd hS hd0 ξ (n := ℓ.val - 1) (ℓ' := ℓ)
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
    · obtain ⟨hb, hw, -⟩ := descent_step hσ hd hS hd0 ξ (n := ℓ'.val - 1) (ℓ' := ℓ')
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
theorem fullRank_of_sep (hσ : AnalyticOnNhd ℝ σ Set.univ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h)
    (hS : ∀ n, Sep σ (LT σ (dn d) s n).1 (LT σ (dn d) s n).2 (dn d (n + 1)) (s n)) :
    ∃ θ : (layered d wb).Param,
      ((layered d wb).family σ ∅).lieRank θ = finrank ℝ (layered d wb).Param := by
  refine ⟨θ0 d wb s, ?_⟩
  have hk := kernel_θ0 (wb := wb) hσ hd hS hd0 hh
  have key := (layered d wb).finrank_le_lieRank_add_kernel σ (θ0 d wb s)
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end Net

end Dilation

open _root_.ConservationLaws.Dilation in
/-- **Full Lie rank if `1, σ, σ'` are independent over the polynomials** (Section `an-dilation`
of `c2-analytic.tex`, "Separating neurons": "If `1, σ, σ'` are independent over `ℂ(z)`"), for
every architecture `(1, d_1, …, d_{h-1}, d_h)` with scalar input, with biases (`wb = True`) or
without (`wb = False`). The tangent kernel is zero at the parameter `Dilation.θ0`. This covers
`tanh`, the logistic sigmoid and `sin`. -/
theorem AnalyticStatement.fullRankScalar_of_indep3 {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep3 σ) (wb : Prop) :
    AnalyticStatement.FullRankScalar wb σ := by
  intro h d hh hd hd0 _
  obtain ⟨s, hS⟩ := exists_seq hσ (dn_pos hd) (fun _ _ => True) trivial
    (fun n p hp _ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hp
      have := h3
      obtain ⟨t, ht⟩ := exists_scales hσ hind zero_lt_one h1 h2 p.2 h4 h5 (dn d (n + 1))
      exact ⟨t, ht, trivial⟩)
  exact fullRank_of_sep hσ hd hd0 (by omega) hS

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation

/-- The part of `otherBiased` which is left after `fullRankScalar_of_indep3`: nonrational
activations with biases for which `1, σ, σ'` are dependent over the polynomials (Section
`an-dilation`, "Rational derivative" and the relation `R σ' = σ - q`; Section `an-minimal`).
Statement only. -/
def otherBiasedRem : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ IsPolyExp σ →
    (¬ ∃ p q r : ℝ, PropertyH σ p q r) → ¬ Indep3 σ → FullRankScalar True σ

/-- The part of `otherUnbiased` which is left after `fullRankScalar_of_indep3` (Sections
`an-dilation`, `an-minimal`, `an-rad`). Statement only. -/
def otherUnbiasedRem : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ → ¬ Indep3 σ → FullRankScalar False σ

theorem otherBiased_of_rem (h : otherBiasedRem) : otherBiased := fun σ hσ h1 h2 h3 => by
  by_cases hi : Indep3 σ
  · exact fullRankScalar_of_indep3 hσ hi True
  · exact h σ hσ h1 h2 h3 hi

theorem otherUnbiased_of_rem (h : otherUnbiasedRem) : otherUnbiased := fun σ hσ h1 => by
  by_cases hi : Indep3 σ
  · exact fullRankScalar_of_indep3 hσ hi False
  · exact h σ hσ h1 hi

/-- **Theorem `an-main` with biases**, given the statements for the polynomial, rational and
polynomial-plus-exponential classes and for the nonrational activations with `1, σ, σ'`
dependent. -/
theorem withBiases_of_cases' (h1 : polyBiased) (h2 : ratBiased) (h3 : polyExpBiased)
    (h4 : otherBiasedRem) : withBiases :=
  withBiases_of_cases h1 h2 h3 (otherBiased_of_rem h4)

/-- **Theorem `an-main` without biases**, in the same form. -/
theorem withoutBiases_of_cases' (h1 : polyTwoPowers) (h2 : onePower) (h3 : ratUnbiased)
    (h4 : otherUnbiasedRem) : withoutBiases :=
  withoutBiases_of_cases h1 h2 h3 (otherUnbiased_of_rem h4)

end AnalyticStatement

end ConservationLaws
