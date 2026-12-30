/-
Sections `an-dilation` ("The remaining linear dependence", (2), (3)) and `an-minimal` of
Appendix `sec:appendix-analytic` (sections/appendix/c2-analytic.tex), without biases: the
network part of the argument.

The activation satisfies `P₂ σ' + P₁ σ + P₀ = 0` with polynomials, `R = -P₂/P₁ = RN/RD` is not
proportional to `z`, and for finitely many powers `k` the one-neuron form of (5) is given
(`Alg.DataU`). At suitable parameters the tangent kernel is zero.
-/
import ConservationLaws.Algebraic.RowsU

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Alg

open scoped Topology Classical
open Finset Polynomial Filter Module ConservationLaws.Dilation ConservationLaws.PolyExp

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ}

/-! ### Changing one weight -/

section OneWeight

variable {wb : Prop}

/-- The coordinate direction of the weight of the edge `a → v` (any `wb`). -/
noncomputable def eWU (wb : Prop) (a v : LayeredVertex d) : (layered d wb).Param :=
  Graph.paramOf (fun a' v' => if a' = a ∧ v' = v then 1 else 0) (fun _ => 0)

theorem weight_eWU (a v a' v' : LayeredVertex d) :
    Graph.weight (eWU wb a v) a' v'
      = if (layered d wb).adj a' v' ∧ a' = a ∧ v' = v then 1 else 0 := by
  unfold eWU
  rw [Graph.weight_paramOf]
  by_cases h1 : (layered d wb).adj a' v' <;> by_cases h2 : (a' = a ∧ v' = v) <;>
    simp [h1, h2]

theorem bias_eWU (a v v' : LayeredVertex d) : Graph.bias (eWU wb a v) v' = 0 := by
  unfold eWU
  rw [Graph.bias_paramOf]
  simp

theorem weight_add_eWU (θ : (layered d wb).Param) (τ : ℝ) (a v0 a' v' : LayeredVertex d) :
    Graph.weight (θ + τ • eWU wb a v0) a' v' = Graph.weight θ a' v'
      + τ * (if (layered d wb).adj a' v' ∧ a' = a ∧ v' = v0 then 1 else 0) := by
  rw [Graph.weight_add, Graph.weight_smul, weight_eWU]

theorem bias_add_eWU (θ : (layered d wb).Param) (τ : ℝ) (a v0 v' : LayeredVertex d) :
    Graph.bias (θ + τ • eWU wb a v0) v' = Graph.bias θ v' := by
  rw [Graph.bias_add, Graph.bias_smul, bias_eWU, mul_zero, add_zero]

theorem pr_add_eWU_lt (θ : (layered d wb).Param) (τ : ℝ) (a v0 : LayeredVertex d)
    {v : LayeredVertex d} (hv : v.1.val < v0.1.val) :
    pr σ (θ + τ • eWU wb a v0) v = pr σ θ v := by
  funext t
  refine pre_congr_lt v0.1.val (fun a' v' hv' => ?_) (fun v' hv' => bias_add_eWU θ τ a v0 v') _
    v hv
  rw [weight_add_eWU, if_neg (fun h => by rw [h.2.2] at hv'; exact lt_irrefl _ hv'), mul_zero,
    add_zero]

theorem pr_add_eWU_ne (θ : (layered d wb).Param) (τ : ℝ) (a v0 : LayeredVertex d)
    {v : LayeredVertex d} (hv : v.1.val = v0.1.val) (hne : v ≠ v0) :
    pr σ (θ + τ • eWU wb a v0) v = pr σ θ v := by
  funext t
  rw [pr_eq, pr_eq, bias_add_eWU]
  congr 1
  refine sum_congr rfl fun a' _ => ?_
  rw [weight_add_eWU, if_neg (fun h => hne h.2.2), mul_zero, add_zero]
  by_cases hadj : (layered d wb).adj a' v
  · have h' : a'.1.val + 1 = v.1.val := hadj
    rw [act_congr (congrFun (pr_add_eWU_lt (σ := σ) θ τ a v0 (v := a') (by omega)) t)]
  · rw [Graph.weight_of_not_adj θ hadj, zero_mul, zero_mul]

theorem pr_add_eWU_self (θ : (layered d wb).Param) (τ : ℝ) {a v0 : LayeredVertex d}
    (hadj : (layered d wb).adj a v0) (t : ℝ) :
    pr σ (θ + τ • eWU wb a v0) v0 t
      = pr σ θ v0 t + τ * (layered d wb).act σ θ (fun _ => t) a := by
  rw [pr_eq, pr_eq, bias_add_eWU]
  have hterm : ∀ a' : LayeredVertex d,
      Graph.weight (θ + τ • eWU wb a v0) a' v0
          * (layered d wb).act σ (θ + τ • eWU wb a v0) (fun _ => t) a'
        = Graph.weight θ a' v0 * (layered d wb).act σ θ (fun _ => t) a'
          + τ * (if a' = a then (layered d wb).act σ θ (fun _ => t) a else 0) := by
    intro a'
    rw [weight_add_eWU]
    by_cases hadj' : (layered d wb).adj a' v0
    · have h' : a'.1.val + 1 = v0.1.val := hadj'
      rw [act_congr (congrFun (pr_add_eWU_lt (σ := σ) θ τ a v0 (v := a') (by omega)) t)]
      by_cases haa : a' = a
      · rw [if_pos ⟨hadj', haa, rfl⟩, if_pos haa, haa]
        ring
      · rw [if_neg (fun h => haa h.2.1), if_neg haa]
        ring
    · rw [Graph.weight_of_not_adj θ hadj', if_neg (fun h => hadj' h.1),
        if_neg (fun haa => hadj' (by rw [haa]; exact hadj))]
      ring
  rw [Finset.sum_congr rfl fun a' _ => hterm a', Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' univ a, if_pos (mem_univ _)]
  ring

end OneWeight

/-! ### The variation spans without constants -/

theorem VS0_congr {P P' : LayeredVertex d → ℝ → ℝ} :
    ∀ n, (∀ v, v.1.val ≤ n → P v = P' v) → VS0 σ P n = VS0 σ P' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hPP
    rw [VS0, VS0, ih (fun v hv => hPP v (by omega))]
    congr 1
    ext f
    constructor
    · rintro ⟨v, hv, hf⟩
      exact ⟨v, hv, by rw [← hPP v (by omega)]; exact hf⟩
    · rintro ⟨v, hv, hf⟩
      exact ⟨v, hv, by rw [hPP v (by omega)]; exact hf⟩

theorem VS0_finite (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) :
    Module.Finite ℝ (VS0 σ P n) := by
  haveI := VS_finite σ P n
  exact Submodule.finiteDimensional_of_le (VS0_le_VS σ P n)

theorem VS0_le_An (hσ : AnalyticOnNhd ℝ σ Set.univ) {P : LayeredVertex d → ℝ → ℝ} {S : Set ℝ}
    (hP : ∀ v, P v ∈ An S) (n : ℕ) : VS0 σ P n ≤ An S :=
  (VS0_le_VS σ P n).trans (VS_le_An hσ hP n)

/-! ### The properties of a layer -/

theorem powEq_nonneg {y r : ℝ} {k : ℤ} (hk : 0 ≤ k) : PowEq y k r ↔ y ^ k.toNat = r := by
  simp only [PowEq, if_pos hk]

theorem powEq_neg {y r : ℝ} {k : ℤ} (hk : ¬ 0 ≤ k) : PowEq y k r ↔ y ^ (-k).toNat * r = 1 := by
  simp only [PowEq, if_neg hk]

/-- **Descent without biases.** A relation `∑_a (c_a σ(u_a) + σ'(u_a) δ_a) = 0` with
`δ_a ∈ V_{n+1}` among the neurons of `T` is trivial. -/
def StarU (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d)) :
    Prop :=
  ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ), (∀ a, δ a ∈ VS0 σ P n) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x) = 0) →
    ∀ a ∈ T, c a = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, δ a x = 0

/-- Equation (5) of the paper without biases, for the power `k` of the activation of `a₁`, has
no solution among the neurons of `T`. -/
def KU1 (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d))
    (a₁ : LayeredVertex d) (k : ℤ) : Prop :=
  ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ), (∀ a, δ a ∈ VS0 σ P n) →
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      PowEq (σ (P a₁ x)) k (∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x))

/-- The mixed form of (5): `a₁^{K-m} - β a₁^{-m}`, with a free scalar `β`, is not a combination
of the neurons of `T` (written as `a₁^m · ∑ = a₁^K - β`). -/
def KM1 (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d))
    (a₁ : LayeredVertex d) (Km : ℕ × ℕ) : Prop :=
  ∀ (β : ℝ) (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
    (∀ a, δ a ∈ VS0 σ P n) →
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ (P a₁ x) ^ Km.2 * (∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x))
        = σ (P a₁ x) ^ Km.1 - β

/-- Some neuron of `T` has the property `KU1` for all powers of `ks` and the property `KM1` for
all pairs of `ms`. -/
def KUM (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d))
    (ks : Finset ℤ) (ms : Finset (ℕ × ℕ)) : Prop :=
  ∃ a₁ ∈ T, (∀ k ∈ ks, KU1 σ P n T a₁ k) ∧ ∀ Km ∈ ms, KM1 σ P n T a₁ Km

/-- Some neuron of `T` has the property `KU1` for all powers of `ks`. -/
def KU (σ : ℝ → ℝ) (P : LayeredVertex d → ℝ → ℝ) (n : ℕ) (T : Finset (LayeredVertex d))
    (ks : Finset ℤ) : Prop :=
  KUM σ P n T ks ∅

theorem StarU_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a) (H : StarU σ P n T) :
    StarU σ P' n T := by
  intro c δ hδ hrel
  have hVS : VS0 σ P n = VS0 σ P' n := VS0_congr n hlow
  refine H c δ (fun a => by rw [hVS]; exact hδ a) (fun x hx => ?_)
  rw [← hrel x hx]
  exact sum_congr rfl fun a ha => by rw [hT a ha]

theorem KUM_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    {ks : Finset ℤ} {ms : Finset (ℕ × ℕ)}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a)
    (H : KUM σ P n T ks ms) : KUM σ P' n T ks ms := by
  obtain ⟨a₁, ha₁, H, H2⟩ := H
  have hVS : VS0 σ P n = VS0 σ P' n := VS0_congr n hlow
  have e : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ) (x : ℝ),
      ∑ a ∈ T, (c a * σ (P a x) + deriv σ (P a x) * δ a x)
      = ∑ a ∈ T, (c a * σ (P' a x) + deriv σ (P' a x) * δ a x) := fun c δ x =>
    sum_congr rfl fun a ha => by rw [hT a ha]
  refine ⟨a₁, ha₁, fun k hk c δ hδ hall => ?_, fun Km hKm β c δ hδ hall => ?_⟩
  · refine H k hk c δ (fun a => by rw [hVS]; exact hδ a) (fun x hx => ?_)
    have h1 := hall x hx
    rw [hT a₁ ha₁, e]
    exact h1
  · refine H2 Km hKm β c δ (fun a => by rw [hVS]; exact hδ a) (fun x hx => ?_)
    have h1 := hall x hx
    rw [hT a₁ ha₁, e]
    exact h1

theorem KU_congr {P P' : LayeredVertex d → ℝ → ℝ} {n : ℕ} {T : Finset (LayeredVertex d)}
    {ks : Finset ℤ}
    (hlow : ∀ v, v.1.val ≤ n → P v = P' v) (hT : ∀ a ∈ T, P a = P' a) (H : KU σ P n T ks) :
    KU σ P' n T ks :=
  KUM_congr hlow hT H

/-- The one-neuron form of (5) for the power `k`: at a generic scale a solution gives
`(TN/TD)(s g) ∈ V`. -/
def BaseP (σ : ℝ → ℝ) (k : ℤ) (TN TD : ℝ[X]) : Prop :=
  ∀ g : ℝ → ℝ, g ∈ An (Set.Icc (0 : ℝ) 1) →
    (¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) →
    ∀ (V : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V], V ≤ An (Set.Icc (0 : ℝ) 1) →
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ c : ℝ, ∀ δ ∈ V,
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        PowEq (σ (s * g x)) k (c * σ (s * g x) + deriv σ (s * g x) * δ x)) →
      ∃ v ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, TN.eval (s * g x) = TD.eval (s * g x) * v x

/-- (5) for the power `k` and the one neuron `σ(s g)` has no solution in `V` at a generic
scale `s`. -/
def NoSol (σ : ℝ → ℝ) (k : ℤ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) : Prop :=
  ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ c : ℝ, ∀ δ ∈ V,
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      PowEq (σ (s * g x)) k (c * σ (s * g x) + deriv σ (s * g x) * δ x)

/-- The mixed form of (5) for the one neuron `σ(s g)` has no solution in `V` at a generic
scale `s`. -/
def NoSolM (σ : ℝ → ℝ) (Km : ℕ × ℕ) (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) : Prop :=
  ∀ᶠ s in 𝓝[≠] (1 : ℝ), ∀ β c : ℝ, ∀ δ ∈ V,
    ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
      σ (s * g x) ^ Km.2 * (c * σ (s * g x) + deriv σ (s * g x) * δ x)
        = σ (s * g x) ^ Km.1 - β

/-- The one-neuron property and finitely many bad scales give `NoSol`. -/
theorem noSol_of_baseP {k : ℤ} {TN TD : ℝ[X]} (hB : BaseP σ k TN TD) {g : ℝ → ℝ}
    (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] (hV : V ≤ An (Set.Icc (0 : ℝ) 1))
    (hfin : (BadS V TN TD g).Finite) : NoSol σ k g V := by
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hB g hg hgc V hV, eventually_notMem_of_finite hfin 1, hne0]
    with s hs hsB hs0 c δ hδ hall
  obtain ⟨v, hv, hveq⟩ := hs c δ hδ hall
  exact hsB ⟨hs0, v, hv, hveq⟩

/-- **Separation of one neuron at a generic scale** (the relation (3) of the paper for one
neuron, with a multiplier `φ^m`): the coefficients of the neuron vanish unless `R(s g) ∈ V`. -/
theorem elim_core (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hR : P1 * RN = -(P2 * RD)) {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c)
    (V E : Submodule ℝ (ℝ → ℝ)) [Module.Finite ℝ V] [Module.Finite ℝ E]
    (hV : V ≤ An (Set.Icc (0 : ℝ) 1)) (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) {φ : ℝ → ℝ}
    (hφ : φ ∈ An (Set.Icc (0 : ℝ) 1)) (hφ0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = 0) (M : ℕ) :
    ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 ∧ (s ∉ BadS V RN RD g → ∀ m ≤ M, ∀ A ∈ E, ∀ (c₀ : ℝ),
      ∀ δ₀ ∈ V, (∀ x ∈ Set.Icc (0 : ℝ) 1,
        A x + φ x ^ m * (c₀ * σ (s * g x) + deriv σ (s * g x) * δ₀ x) = 0) →
      c₀ = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, δ₀ x = 0) := by
  let W : Submodule ℝ (ℝ → ℝ) := V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}
  haveI : Module.Finite ℝ W := by
    show Module.Finite ℝ (V ⊔ Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} : Submodule ℝ (ℝ → ℝ))
    infer_instance
  let E' : Submodule ℝ (ℝ → ℝ) :=
    E ⊔ ⨆ m : Fin (M + 1), W.map (LinearMap.mulLeft ℝ (fun x => φ x ^ (m : ℕ)))
  haveI : Module.Finite ℝ E' := by
    show Module.Finite ℝ (E ⊔ ⨆ m : Fin (M + 1),
      W.map (LinearMap.mulLeft ℝ (fun x => φ x ^ (m : ℕ))) : Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hW : W ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hV (Submodule.span_le.mpr fun f hf => ?_)
    rw [Set.mem_singleton_iff.mp hf]
    exact analyticOnNhd_const
  have hφm : ∀ m : ℕ, (fun x => φ x ^ m) ∈ An (Set.Icc (0 : ℝ) 1) := fun m =>
    (mem_An.mp hφ).pow m
  have hE' : E' ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hE (iSup_le fun m => ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_An.mp (hφm m)).mul (hW hw)
  let D : ℕ := P0.natDegree + P1.natDegree + P2.natDegree
  have hsep := sep_dense hσ hind hg hgc (powSpace g E' D) (powSpace_le_An hg hE' D) 1
  have hne0 : ∀ᶠ s in 𝓝[≠] (1 : ℝ), s ≠ 0 :=
    (eventually_ne_nhds one_ne_zero).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsep, hne0] with s hs hs0
  refine ⟨hs0, fun hsR m hm A hA c₀ δ₀ hδ₀ hrel' => ?_⟩
  have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := AnalyticOnNhd.continuousOn hg
  have hφδ : (fun x => φ x ^ m * δ₀ x) ∈ E' :=
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (⟨m, by omega⟩ : Fin (M + 1))
      ⟨δ₀, Submodule.mem_sup_left hδ₀, rfl⟩)
  have hφc : (fun x => φ x ^ m * c₀) ∈ E' :=
    Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (⟨m, by omega⟩ : Fin (M + 1))
      ⟨fun _ => c₀, Submodule.mem_sup_right (by
        have e : (fun _ : ℝ => c₀) = c₀ • (fun _ : ℝ => (1 : ℝ)) := by
          funext x
          simp
        rw [e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)), rfl⟩)
  have hP2D : (scl P2 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
  have hP1D : (scl P1 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
  have hP0D : (scl P0 s).natDegree ≤ D := (natDegree_scl_le _ _).trans (by omega)
  have key := hs
    (fun x => (scl P2 s).eval (g x) * A x - (scl P0 s).eval (g x) * (φ x ^ m * δ₀ x))
    (Submodule.sub_mem _ (eval_mul_mem_powSpace _ hP2D (Submodule.mem_sup_left hA))
      (eval_mul_mem_powSpace _ hP0D hφδ))
    (fun x => (scl P2 s).eval (g x) * (φ x ^ m * c₀)
      - (scl P1 s).eval (g x) * (φ x ^ m * δ₀ x))
    (Submodule.sub_mem _ (eval_mul_mem_powSpace _ hP2D hφc)
      (eval_mul_mem_powSpace _ hP1D hφδ))
    (fun x hx => by
      have e1 := hrel' x hx
      have e2 := hrel (s * g x)
      simp only [eval_scl]
      linear_combination P2.eval (s * g x) * e1 - φ x ^ m * δ₀ x * e2)
  simp only [eval_scl] at key
  have hsg : (fun x => s * g x) ∈ An (Set.Icc (0 : ℝ) 1) := (An _).smul_mem s hg
  have hP1ne : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, P1.eval (s * g x) = 0 := fun h0 =>
    hP1 (poly_zero_of_vals hgcont hgc hs0 P1 h0)
  have hP1c : ContinuousOn (fun x => P1.eval (s * g x)) (Set.Icc (0 : ℝ) 1) :=
    AnalyticOnNhd.continuousOn (eval_comp_mem_An P1 hsg)
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₀ * P2.eval (s * g x) - P1.eval (s * g x) * δ₀ x = 0 :=
    cancel_An (f := fun x => c₀ * P2.eval (s * g x) - P1.eval (s * g x) * δ₀ x)
      (g := fun x => φ x ^ m)
      (Submodule.sub_mem _ ((An _).smul_mem c₀ (eval_comp_mem_An P2 hsg))
        ((mem_An.mp (eval_comp_mem_An P1 hsg)).mul (hV hδ₀)))
      (AnalyticOnNhd.continuousOn (hφm m))
      (fun x hx => by
        have := key x hx
        linear_combination this)
      (fun h0 => hφ0 fun x hx => by
        by_contra hx0
        exact pow_ne_zero m hx0 (h0 x hx))
  by_cases hc0 : c₀ = 0
  · refine ⟨hc0, cancel_An (hV hδ₀) hP1c (fun x hx => ?_) hP1ne⟩
    have := hB x hx
    rw [hc0, zero_mul] at this
    linarith
  · exfalso
    apply hsR
    refine ⟨hs0, (-1 / c₀) • δ₀, Submodule.smul_mem _ _ hδ₀, ?_⟩
    have hf : (fun x => RN.eval (s * g x)
        - RD.eval (s * g x) * ((-1 / c₀) • δ₀) x) ∈ An (Set.Icc (0 : ℝ) 1) :=
      Submodule.sub_mem _ (eval_comp_mem_An RN hsg)
        ((mem_An.mp (eval_comp_mem_An RD hsg)).mul (hV (Submodule.smul_mem _ _ hδ₀)))
    have hz := cancel_An hf hP1c (fun x hx => by
      have e1 := hB x hx
      have e2 := congrArg (eval (s * g x)) hR
      simp only [eval_mul, eval_neg] at e2
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination c₀ * e2 - RD.eval (s * g x) * e1) hP1ne
    intro x hx
    linarith [hz x hx]

/-- **One row, without biases.** Scaling the row of `v0` by a generic factor near `1` extends
the two properties of the layer from `T` to `T ∪ {v0}`. -/
theorem scale_stepU (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ)
    {P0 P1 P2 RN RD : ℝ[X]}
    (hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0) (hP1 : P1 ≠ 0)
    (hR : P1 * RN = -(P2 * RD)) {N : ℕ} {θ : (layered d False).Param} (ks : Finset ℤ)
    (ms : Finset (ℕ × ℕ))
    (hnz : Nz θ) {T : Finset (LayeredVertex d)} {v0 : LayeredVertex d}
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v0 x = c)
    (hv0 : v0.1.val = N + 1) (hv0T : v0 ∉ T) (hT : ∀ v ∈ T, v.1.val = N + 1)
    (hS : StarU σ (pr σ θ) N T) (hK : T.Nonempty → KUM σ (pr σ θ) N T ks ms)
    (hbadR : (BadS (VS0 σ (pr σ θ) N) RN RD (pr σ θ v0)).Finite)
    (hbase : ∀ k ∈ ks, NoSol σ k (pr σ θ v0) (VS0 σ (pr σ θ) N))
    (hbaseM : ∀ Km ∈ ms, NoSolM σ Km (pr σ θ v0) (VS0 σ (pr σ θ) N))
    {O : Set (layered d False).Param} (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, Nz θ' ∧ (∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ' v = pr σ θ v) ∧
      StarU σ (pr σ θ') N (insert v0 T) ∧ KUM σ (pr σ θ') N (insert v0 T) ks ms := by
  have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
  have hg := hPan v0
  have := VS0_finite σ (pr σ θ) N
  have hV : VS0 σ (pr σ θ) N ≤ An (Set.Icc (0 : ℝ) 1) := VS0_le_An hσ hPan N
  have hσP : ∀ a, (fun x => σ (pr σ θ a x)) ∈ An (Set.Icc (0 : ℝ) 1) := fun a =>
    by simpa using comp_mem_An hσ (hPan a) 1
  -- the multiplier
  obtain ⟨φ, hφ, hφ0, hφK⟩ : ∃ φ : ℝ → ℝ, φ ∈ An (Set.Icc (0 : ℝ) 1) ∧
      (¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = 0) ∧
      (T.Nonempty → ∃ a₁ ∈ T, ((∀ k ∈ ks, KU1 σ (pr σ θ) N T a₁ k) ∧
        ∀ Km ∈ ms, KM1 σ (pr σ θ) N T a₁ Km) ∧
        φ = fun x => σ (pr σ θ a₁ x)) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · exact ⟨fun _ => 1, analyticOnNhd_const,
        fun h0 => one_ne_zero (h0 0 ⟨le_rfl, zero_le_one⟩), fun hne => absurd hTe hne.ne_empty⟩
    · obtain ⟨a₁, ha₁, hk⟩ := hK hTne
      refine ⟨_, hσP a₁, fun h0 => ?_, fun _ => ⟨a₁, ha₁, hk, rfl⟩⟩
      have := hS (fun a => if a = a₁ then 1 else 0) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb])
            (fun hn => absurd ha₁ hn)]
          simpa using h0 x hx)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (this a₁ ha₁).1)
  -- the spaces
  let ET : Submodule ℝ (ℝ → ℝ) := ⨆ a : {a : LayeredVertex d // a ∈ T},
    (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
      ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x))))
  let E0 : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)} ⊔ ET
  let M : ℕ := ks.sup Int.natAbs + ms.sup (fun Km : ℕ × ℕ => Km.1 + Km.2)
  let E : Submodule ℝ (ℝ → ℝ) :=
    ⨆ m : Fin (M + 1), E0.map (LinearMap.mulLeft ℝ (fun x => φ x ^ (m : ℕ)))
  haveI : Module.Finite ℝ E0 := by
    show Module.Finite ℝ (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}
      ⊔ ⨆ a : {a : LayeredVertex d // a ∈ T},
      (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
        ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))) :
          Submodule ℝ (ℝ → ℝ))
    infer_instance
  haveI : Module.Finite ℝ E := by
    show Module.Finite ℝ (⨆ m : Fin (M + 1),
      E0.map (LinearMap.mulLeft ℝ (fun x => φ x ^ (m : ℕ))) : Submodule ℝ (ℝ → ℝ))
    infer_instance
  have hET : ET ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine iSup_le fun a => sup_le ?_ ?_
    · refine Submodule.span_le.mpr fun f hf => ?_
      rw [Set.mem_singleton_iff.mp hf]
      exact hσP a.1
    · rintro _ ⟨w, hw, rfl⟩
      exact (mem_An.mp (by simpa using deriv_comp_mem_An hσ (hPan a.1) 1)).mul (hV hw)
  have hE0 : E0 ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le (Submodule.span_le.mpr fun f hf => ?_) hET
    rw [Set.mem_singleton_iff.mp hf]
    exact analyticOnNhd_const
  have hφm : ∀ m : ℕ, (fun x => φ x ^ m) ∈ An (Set.Icc (0 : ℝ) 1) := fun m =>
    (mem_An.mp hφ).pow m
  have hE : E ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine iSup_le fun m => ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (mem_An.mp (hφm m)).mul (hE0 hw)
  have hmemE : ∀ m ≤ M, ∀ f ∈ E0, (fun x => φ x ^ m * f x) ∈ E := fun m hm f hf =>
    Submodule.mem_iSup_of_mem (⟨m, by omega⟩ : Fin (M + 1)) ⟨f, hf, rfl⟩
  have hE0E : ∀ f ∈ E0, f ∈ E := fun f hf => by
    have := hmemE 0 (Nat.zero_le _) f hf
    simpa using this
  have hone : (fun _ : ℝ => (1 : ℝ)) ∈ E0 :=
    Submodule.mem_sup_left (Submodule.subset_span rfl)
  have hmemT : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ),
      (∀ a, δ a ∈ VS0 σ (pr σ θ) N) →
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)) ∈ E0 := by
    intro c δ hδ
    have e : (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
        = ∑ a ∈ T.attach, (c a.1 • (fun x => σ (pr σ θ a.1 x))
            + (fun x => deriv σ (pr σ θ a.1 x)) * δ a.1) := by
      funext x
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
      exact (Finset.sum_attach T
        (fun a => c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)).symm
    rw [e]
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun a _ => ?_)
    refine Submodule.mem_iSup_of_mem
      (p := fun a : {a : LayeredVertex d // a ∈ T} =>
        (Submodule.span ℝ {fun x => σ (pr σ θ a.1 x)}
          ⊔ (VS0 σ (pr σ θ) N).map (LinearMap.mulLeft ℝ (fun x => deriv σ (pr σ θ a.1 x)))))
      a ?_
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right ⟨δ a.1, hδ a.1, rfl⟩)
  -- the scale
  have hel := elim_core hσ hind hrel hP1 hR hg hgc (VS0 σ (pr σ θ) N) E hV hE hφ hφ0 M
  have hb : ∀ᶠ s in 𝓝[≠] (1 : ℝ),
      (∀ k ∈ ks, ∀ c : ℝ, ∀ δ ∈ VS0 σ (pr σ θ) N,
        ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, PowEq (σ (s * pr σ θ v0 x)) k
          (c * σ (s * pr σ θ v0 x) + deriv σ (s * pr σ θ v0 x) * δ x)) ∧
      (∀ Km ∈ ms, ∀ β c : ℝ, ∀ δ ∈ VS0 σ (pr σ θ) N,
        ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1,
          σ (s * pr σ θ v0 x) ^ Km.2
            * (c * σ (s * pr σ θ v0 x) + deriv σ (s * pr σ θ v0 x) * δ x)
          = σ (s * pr σ θ v0 x) ^ Km.1 - β) :=
    ((eventually_all_finset _).mpr hbase).and ((eventually_all_finset _).mpr hbaseM)
  have hcont : Continuous fun s : ℝ => scaleRow θ v0 s := by
    unfold scaleRow
    exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
  have hO' : ∀ᶠ s in 𝓝[≠] (1 : ℝ), scaleRow θ v0 s ∈ O := by
    have h1 : scaleRow θ v0 1 ∈ O := by
      unfold scaleRow
      simpa using hθ
    exact ((hcont.tendsto 1).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
  have hnR := eventually_notMem_of_finite hbadR 1
  obtain ⟨s, ⟨⟨⟨⟨hs0, hs⟩, hbs⟩, hsO⟩, hsR⟩⟩ := (((hel.and hb).and hO').and hnR).exists
  have hs := hs hsR
  have h1 : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv => pr_scaleRow_lt θ v0 s (by omega)
  have h2 : ∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 →
      pr σ (scaleRow θ v0 s) v = pr σ θ v :=
    fun v hv hne => pr_scaleRow_ne θ v0 s (by omega) hne
  have h3 := pr_scaleRow_self (σ := σ) θ v0 s
  have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
  have hnz' : Nz (scaleRow θ v0 s) := by
    intro a v hadj
    rw [weight_scaleRow]
    split_ifs
    · exact mul_ne_zero hs0 (hnz a v hadj)
    · exact hnz a v hadj
  have hVS : VS0 σ (pr σ (scaleRow θ v0 s)) N = VS0 σ (pr σ θ) N := VS0_congr N h1
  have hS' : StarU σ (pr σ (scaleRow θ v0 s)) N T :=
    StarU_congr (fun v hv => (h1 v hv).symm) (fun a ha => (h2 a (hT a ha) (hTne a ha)).symm) hS
  have hrw : ∀ (c : LayeredVertex d → ℝ) (δ : LayeredVertex d → ℝ → ℝ) (x : ℝ),
      ∑ a ∈ T, (c a * σ (pr σ (scaleRow θ v0 s) a x)
        + deriv σ (pr σ (scaleRow θ v0 s) a x) * δ a x)
      = ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) := fun c δ x =>
    sum_congr rfl fun a ha => by rw [h2 a (hT a ha) (hTne a ha)]
  refine ⟨scaleRow θ v0 s, hsO, hnz', h1, ?_, ?_⟩
  · -- descent
    intro c δ hδ hrel'
    rw [hVS] at hδ
    have hel0 := hs 0 (Nat.zero_le _)
      (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x))
      (hE0E _ (hmemT c δ hδ)) (c v0) (δ v0) (hδ v0)
      (fun x hx => by
        have e1 := hrel' x hx
        rw [Finset.sum_insert hv0T, hrw] at e1
        simp only [h3] at e1
        rw [pow_zero, one_mul]
        linarith)
    have hrest := hS' c δ (fun a => by rw [hVS]; exact hδ a) (fun x hx => by
      have e1 := hrel' x hx
      rw [Finset.sum_insert hv0T, hel0.1, hel0.2 x hx] at e1
      linarith)
    intro a ha
    rcases mem_insert.mp ha with rfl | haT
    · exact hel0
    · exact hrest a haT
  · -- the powers
    rcases T.eq_empty_or_nonempty with hTe | hTne'
    · subst hTe
      refine ⟨v0, mem_insert_self _ _, fun k hk c δ hδ hall => ?_,
        fun Km hKm β c δ hδ hall => ?_⟩
      · rw [hVS] at hδ
        exact hbs.1 k hk (c v0) (δ v0) (hδ v0) (fun x hx => by
          have e1 := hall x hx
          rw [Finset.sum_insert hv0T, Finset.sum_empty, add_zero] at e1
          simp only [h3] at e1
          exact e1)
      · rw [hVS] at hδ
        exact hbs.2 Km hKm β (c v0) (δ v0) (hδ v0) (fun x hx => by
          have e1 := hall x hx
          rw [Finset.sum_insert hv0T, Finset.sum_empty, add_zero] at e1
          simp only [h3] at e1
          exact e1)
    · obtain ⟨a₁, ha₁, ⟨hk₁, hm₁⟩, rfl⟩ := hφK hTne'
      have h2a : pr σ (scaleRow θ v0 s) a₁ = pr σ θ a₁ := h2 a₁ (hT a₁ ha₁) (hTne a₁ ha₁)
      refine ⟨a₁, mem_insert_of_mem ha₁, fun k hk c δ hδ hall => ?_,
        fun Km hKm β c δ hδ hall => ?_⟩
      swap
      · rw [hVS] at hδ
        have hKmM : Km.1 + Km.2 ≤ M :=
          (Finset.le_sup (f := fun Km : ℕ × ℕ => Km.1 + Km.2) hKm).trans
            (Nat.le_add_left _ _)
        have hβ : (fun _ : ℝ => β) ∈ E0 :=
          Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨β, by
            funext x
            simp⟩)
        have hel0 := hs Km.2 (by omega)
          (fun x => σ (pr σ θ a₁ x) ^ Km.2
            * ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)
            - σ (pr σ θ a₁ x) ^ Km.1 * (fun _ : ℝ => (1 : ℝ)) x + (fun _ : ℝ => β) x)
          (Submodule.add_mem _ (Submodule.sub_mem _ (hmemE _ (by omega) _ (hmemT c δ hδ))
            (hmemE _ (by omega) _ hone)) (hE0E _ hβ))
          (c v0) (δ v0) (hδ v0)
          (fun x hx => by
            have e1 := hall x hx
            rw [Finset.sum_insert hv0T, hrw, h2a] at e1
            simp only [h3] at e1
            linear_combination e1)
        refine hm₁ Km hKm β c δ hδ (fun x hx => ?_)
        have e1 := hall x hx
        rw [Finset.sum_insert hv0T, hrw, h2a, hel0.1, hel0.2 x hx] at e1
        rw [← e1]
        ring
      rw [hVS] at hδ
      have hkM : k.natAbs ≤ M :=
        (Finset.le_sup (f := Int.natAbs) hk).trans (Nat.le_add_right _ _)
      by_cases hk0 : 0 ≤ k
      · have hel0 := hs 0 (Nat.zero_le _)
          (fun x => ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x)
            - σ (pr σ θ a₁ x) ^ k.toNat)
          (Submodule.sub_mem _ (hE0E _ (hmemT c δ hδ)) (by
            have := hmemE k.toNat (by omega) _ hone
            simpa using this)) (c v0) (δ v0) (hδ v0)
          (fun x hx => by
            have e1 := (powEq_nonneg hk0).mp (hall x hx)
            rw [Finset.sum_insert hv0T, hrw, h2a] at e1
            simp only [h3] at e1
            rw [pow_zero, one_mul]
            linarith)
        refine hk₁ k hk c δ hδ (fun x hx => ?_)
        have e1 := (powEq_nonneg hk0).mp (hall x hx)
        rw [Finset.sum_insert hv0T, hrw, h2a, hel0.1, hel0.2 x hx] at e1
        rw [powEq_nonneg hk0, e1]
        ring
      · have hel0 := hs (-k).toNat (by omega)
          (fun x => σ (pr σ θ a₁ x) ^ (-k).toNat
            * ∑ a ∈ T, (c a * σ (pr σ θ a x) + deriv σ (pr σ θ a x) * δ a x) - 1)
          (Submodule.sub_mem _ (hmemE _ (by omega) _ (hmemT c δ hδ)) (hE0E _ hone))
          (c v0) (δ v0) (hδ v0)
          (fun x hx => by
            have e1 := (powEq_neg hk0).mp (hall x hx)
            rw [Finset.sum_insert hv0T, hrw, h2a] at e1
            simp only [h3] at e1
            linear_combination e1)
        refine hk₁ k hk c δ hδ (fun x hx => ?_)
        have e1 := (powEq_neg hk0).mp (hall x hx)
        rw [Finset.sum_insert hv0T, hrw, h2a, hel0.1, hel0.2 x hx] at e1
        rw [powEq_neg hk0, ← e1]
        ring

/-! ### The data of the activation -/

/-- The data of the class without biases: a relation `P₂ σ' + P₁ σ + P₀ = 0` with
`R = -P₂/P₁ = RN/RD` not proportional to `z`; a sequence of powers `k_0, k_1, …`, where `k_0`
is an exponent of `R` if `R` is a Laurent polynomial; rational functions `T_i = TN_i/TD_i`,
not proportional to `z`, such that (5) for the power `k_i` and one neuron gives `T_i(u) ∈ V`,
and `k_{i+1}` is an exponent of `T_i` if `T_i` is a Laurent polynomial; (5) for the power `0`
gives `R(u) ∈ V`. -/
structure DataU (σ : ℝ → ℝ) where
  P0 : ℝ[X]
  P1 : ℝ[X]
  P2 : ℝ[X]
  RN : ℝ[X]
  RD : ℝ[X]
  kx : ℕ → ℤ
  TN : ℕ → ℝ[X]
  TD : ℕ → ℝ[X]
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0
  hP1 : P1 ≠ 0
  hR : P1 * RN = -(P2 * RD)
  hRcop : IsCoprime RN RD
  hRD : RD ≠ 0
  hRna : ∀ a : ℝ, RN ≠ C a * X * RD
  hRexp : ∀ (κ : ℝ) (e : ℕ), RD = C κ * X ^ e → ∃ j, RN.coeff j ≠ 0 ∧ (j : ℤ) - e = kx 0
  hR0 : BaseP σ 0 RN RD
  hTcop : ∀ i, IsCoprime (TN i) (TD i)
  hTD : ∀ i, TD i ≠ 0
  hTna : ∀ (i : ℕ) (a : ℝ), TN i ≠ C a * X * TD i
  hTexp : ∀ (i : ℕ) (κ : ℝ) (e : ℕ), TD i = C κ * X ^ e →
    ∃ j, (TN i).coeff j ≠ 0 ∧ (j : ℤ) - e = kx (i + 1)
  hbase : ∀ i, BaseP σ (kx i) (TN i) (TD i)

/-- The powers needed at the layer `n + 1` of a network of depth `H`. -/
noncomputable def ksAt (A : DataU σ) (H n : ℕ) : Finset ℤ :=
  insert 0 ((Finset.range (H + 1 - n)).image A.kx)

theorem zero_mem_ksAt (A : DataU σ) (H n : ℕ) : (0 : ℤ) ∈ ksAt A H n := mem_insert_self _ _

theorem kx_mem_ksAt (A : DataU σ) {H n i : ℕ} (hi : i + n ≤ H) : A.kx i ∈ ksAt A H n :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega)))

/-- All weights are nonzero and the layers `1, …, N` have the two properties. -/
def GoodU (A : DataU σ) (H N : ℕ) (θ : (layered d False).Param) : Prop :=
  Nz θ ∧ ∀ n < N, StarU σ (pr σ θ) n (lev d (n + 1))
    ∧ KU σ (pr σ θ) n (lev d (n + 1)) (ksAt A H n)

theorem GoodU_congr {A : DataU σ} {H : ℕ} {θ θ' : (layered d False).Param} {N : ℕ}
    (hw : Nz θ') (hpr : ∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ v = pr σ θ' v)
    (hG : GoodU A H N θ) : GoodU A H N θ' :=
  ⟨hw, fun n hn =>
    ⟨StarU_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (hG.2 n hn).1,
      KU_congr (fun v hv => hpr v (by omega))
        (fun a ha => hpr a (by have := mem_lev.mp ha; omega)) (hG.2 n hn).2⟩⟩

/-- At a good parameter the pre-activations of the layers `1, …, N + 1` are not constant. -/
theorem prU_nonconst (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {A : DataU σ} {H N : ℕ}
    {θ : (layered d False).Param} (hG : GoodU A H N θ) {v : LayeredVertex d}
    (hv1 : 0 < v.1.val) (hv : v.1.val ≤ N + 1) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, pr σ θ v x = c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
  have hb : Graph.bias θ v = 0 := Graph.bias_of_not_biased θ (layered.withoutBiases d v)
  cases n with
  | zero =>
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hc 1 ⟨zero_le_one, le_rfl⟩
    rw [pr_one hd hd0 hn] at h0 h1
    have hw : Graph.weight θ (a0 hd) v ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v.1.val
      rw [hn]
      rfl)
    apply hw
    linarith
  | succ n =>
    obtain ⟨hS, a₁, ha₁, hK⟩ := hG.2 n (by omega)
    have hsum : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ∑ a ∈ lev d (n + 1), Graph.weight θ a v * σ (pr σ θ a x) = c := fun x hx => by
      have h1 := hc x hx
      rw [pr_succ hd hn, hb, add_zero] at h1
      exact h1
    by_cases hc0 : c = 0
    · have key := hS (fun a => Graph.weight θ a v) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          have h1 := hsum x hx
          simp only [Pi.zero_apply, mul_zero, add_zero]
          rw [h1, hc0])
      have hlt := v.1.isLt
      let a : LayeredVertex d := ⟨⟨n + 1, by omega⟩, ⟨0, hd _⟩⟩
      have hw : Graph.weight θ a v ≠ 0 := hG.1 _ _ (by
        show n + 1 + 1 = v.1.val
        omega)
      exact hw (key a (mem_lev.mpr rfl)).1
    · refine hK.1 0 (zero_mem_ksAt A H n) (fun a => Graph.weight θ a v / c) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => ?_)
      rw [powEq_nonneg le_rfl]
      simp only [Int.toNat_zero, pow_zero, Pi.zero_apply, mul_zero, add_zero]
      have e : ∑ a ∈ lev d (n + 1), Graph.weight θ a v / c * σ (pr σ θ a x)
          = (∑ a ∈ lev d (n + 1), Graph.weight θ a v * σ (pr σ θ a x)) / c := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun a _ => by ring
      rw [e, hsum x hx, div_self hc0]

/-- **Preparation of a row**: after a change of one weight, the scales `s` with
`R(s u) ∈ V` or `T_i(s u) ∈ V` are finitely many. -/
theorem row_ready (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : DataU σ) (hd : ∀ ℓ, 0 < d ℓ)
    (hd0 : d 0 = 1) {H N : ℕ} (hNH : N ≤ H + 1) {θ : (layered d False).Param}
    (hG : GoodU A H N θ)
    {v0 : LayeredVertex d} (hv0 : v0.1.val = N + 1) {O : Set (layered d False).Param}
    (hO : IsOpen O) (hθ : θ ∈ O) :
    ∃ θ' ∈ O, Nz θ' ∧
      (∀ v : LayeredVertex d, v.1.val ≤ N → pr σ θ' v = pr σ θ v) ∧
      (∀ v : LayeredVertex d, v.1.val = N + 1 → v ≠ v0 → pr σ θ' v = pr σ θ v) ∧
      (BadS (VS0 σ (pr σ θ) N) A.RN A.RD (pr σ θ' v0)).Finite ∧
      ∀ i, i + N ≤ H → (BadS (VS0 σ (pr σ θ) N) (A.TN i) (A.TD i) (pr σ θ' v0)).Finite := by
  cases N with
  | zero =>
    have hw : Graph.weight θ (a0 hd) v0 ≠ 0 := hG.1 _ _ (by
      show (a0 hd).1.val + 1 = v0.1.val
      rw [hv0]
      rfl)
    have e : pr σ θ v0 = fun x => Graph.weight θ (a0 hd) v0 * x := by
      funext x
      rw [pr_one hd hd0 hv0, Graph.bias_of_not_biased θ (layered.withoutBiases d v0), add_zero]
    refine ⟨θ, hθ, hG.1, fun _ _ => rfl, fun _ _ _ => rfl, ?_, fun i _ => ?_⟩
    · rw [e]
      show (BadS (Submodule.span ℝ {fun x : ℝ => x}) _ _ _).Finite
      rw [badS_level_one0 A.hRna hw]
      exact Set.finite_empty
    · rw [e]
      show (BadS (Submodule.span ℝ {fun x : ℝ => x}) _ _ _).Finite
      rw [badS_level_one0 (A.hTna i) hw]
      exact Set.finite_empty
  | succ n =>
    have hPan : ∀ v, pr σ θ v ∈ An (Set.Icc (0 : ℝ) 1) := fun v => pr_mem_An hσ θ v _
    have := VS0_finite σ (pr σ θ) (n + 1)
    have hV : VS0 σ (pr σ θ) (n + 1) ≤ An (Set.Icc (0 : ℝ) 1) := VS0_le_An hσ hPan _
    obtain ⟨hS, a₁, ha₁, hK⟩ := hG.2 n (Nat.lt_succ_self n)
    have ha₁' : a₁.1.val = n + 1 := mem_lev.mp ha₁
    have hadj : (layered d False).adj a₁ v0 := by
      show a₁.1.val + 1 = v0.1.val
      omega
    have haAn : (fun x => σ (pr σ θ a₁ x)) ∈ An (Set.Icc (0 : ℝ) 1) := by
      simpa using comp_mem_An hσ (hPan a₁) 1
    have ha0 : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, σ (pr σ θ a₁ x) = 0 := by
      intro h0
      have := hS (fun a => if a = a₁ then 1 else 0) (fun _ => 0)
        (fun _ => Submodule.zero_mem _) (fun x hx => by
          rw [Finset.sum_eq_single a₁ (fun b _ hb => by simp [hb])
            (fun hn => absurd ha₁ hn)]
          simpa using h0 x hx)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using (this a₁ ha₁).1)
    have hKm : ∀ k ∈ ksAt A H n,
        ¬ PowMem (VS0 σ (pr σ θ) (n + 1)) (fun x => σ (pr σ θ a₁ x)) k := by
      rintro k hk ⟨v, hv, hveq⟩
      obtain ⟨c, w, hw, hrep⟩ := VS0_rep σ (pr σ θ) n hv
      exact hK.1 k hk c w hw (fun x hx => by
        rw [← hrep x]
        exact hveq x hx)
    have hcont1 : Continuous fun τ : ℝ => θ + τ • eWU False a₁ v0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hO1 : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ + τ • eWU False a₁ v0 ∈ O := by
      have h1 : θ + (0 : ℝ) • eWU False a₁ v0 ∈ O := by simpa using hθ
      exact ((hcont1.tendsto 0).eventually (hO.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    have hbad : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), ∀ k ∈ ksAt A H n,
        τ ∉ {τ : ℝ | PowMem (VS0 σ (pr σ θ) (n + 1))
          (fun x => pr σ θ v0 x + τ * σ (pr σ θ a₁ x)) k} :=
      (eventually_all_finset _).mpr fun k hk =>
        eventually_notMem_of_finite (finite_powMem_tau (hPan v0) haAn ha0 (hKm k hk)) 0
    have hbadw := eventually_notMem_of_finite
      (Set.finite_singleton (-Graph.weight θ a₁ v0)) 0
    obtain ⟨τ, ⟨hτO, hτk⟩, hτw⟩ := ((hO1.and hbad).and hbadw).exists
    have hpr1 : pr σ (θ + τ • eWU False a₁ v0) v0
        = fun x => pr σ θ v0 x + τ * σ (pr σ θ a₁ x) := by
      funext x
      rw [pr_add_eWU_self θ τ hadj, layered.act_layer_pos hd σ θ _ a₁ (by omega)]
      rfl
    have hnz1 : Nz (θ + τ • eWU False a₁ v0) := by
      intro a v hav
      rw [weight_add_eWU]
      by_cases hc : (layered d False).adj a v ∧ a = a₁ ∧ v = v0
      · rw [if_pos hc, mul_one, hc.2.1, hc.2.2]
        intro h0
        exact hτw (by rw [Set.mem_singleton_iff]; linarith)
      · rw [if_neg hc, mul_zero, add_zero]
        exact hG.1 a v hav
    have hlow1 : ∀ v : LayeredVertex d, v.1.val ≤ n + 1 →
        pr σ (θ + τ • eWU False a₁ v0) v = pr σ θ v := fun v hv =>
      pr_add_eWU_lt θ τ a₁ v0 (by omega)
    have hG1 : GoodU A H (n + 1) (θ + τ • eWU False a₁ v0) :=
      GoodU_congr hnz1 (fun v hv => (hlow1 v hv).symm) hG
    have hnc1 := prU_nonconst hd hd0 hG1 (v := v0) (by omega) (by omega)
    have hAn1 : pr σ (θ + τ • eWU False a₁ v0) v0 ∈ An (Set.Icc (0 : ℝ) 1) :=
      pr_mem_An hσ _ v0 _
    have hnot : ∀ k ∈ ksAt A H n,
        ¬ PowMem (VS0 σ (pr σ θ) (n + 1)) (pr σ (θ + τ • eWU False a₁ v0) v0) k := by
      intro k hk hm
      apply hτk k hk
      rw [hpr1] at hm
      exact hm
    refine ⟨_, hτO, hnz1, hlow1,
      fun v hv hne => pr_add_eWU_ne θ τ a₁ v0 (by omega) hne, ?_, fun i hi => ?_⟩
    · by_contra hinf
      exact hnot _ (kx_mem_ksAt A (i := 0) (by omega))
        (powMem_of_badS hV hAn1 hnc1 A.hRcop A.hRD A.hRexp (Set.not_finite.mp hinf))
    · by_contra hinf
      exact hnot _ (kx_mem_ksAt A (i := i + 1) (by omega))
        (powMem_of_badS hV hAn1 hnc1 (A.hTcop i) (A.hTD i) (A.hTexp i)
          (Set.not_finite.mp hinf))

/-- **Good parameters are dense**, layer by layer and row by row. -/
theorem exists_goodU (hσ : AnalyticOnNhd ℝ σ Set.univ) (hind : Indep2 σ) (A : DataU σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (H : ℕ) :
    ∀ N : ℕ, N ≤ h → N ≤ H + 1 → ∀ O : Set (layered d False).Param, IsOpen O → O.Nonempty →
      ∃ θ ∈ O, GoodU A H N θ := by
  intro N
  induction N with
  | zero =>
    intro _ _ O hO hne
    obtain ⟨θ, hθ, hnz⟩ := exists_nz hO hne
    exact ⟨θ, hθ, hnz, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    intro hN hNH O hO hne
    obtain ⟨θ, hθO, hG⟩ := ih (by omega) (by omega) O hO hne
    have key : ∀ T : Finset (LayeredVertex d), (∀ v ∈ T, v.1.val = N + 1) →
        ∃ θ ∈ O, GoodU A H N θ ∧ StarU σ (pr σ θ) N T
          ∧ (T.Nonempty → KU σ (pr σ θ) N T (ksAt A H N)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨θ, hθO, hG, fun c δ _ _ a ha => by simp at ha,
          fun hne => absurd rfl hne.ne_empty⟩
      | insert v0 T hv0T ihT =>
        intro hT
        have hT' : ∀ v ∈ T, v.1.val = N + 1 := fun v hv => hT v (mem_insert_of_mem hv)
        obtain ⟨θ1, h1O, h1G, h1S, h1K⟩ := ihT hT'
        have hv0 := hT v0 (mem_insert_self _ _)
        have hTne : ∀ a ∈ T, a ≠ v0 := fun a ha hav => hv0T (hav ▸ ha)
        obtain ⟨θ2, h2O, h2nz, h2low, h2ne, h2R, h2T⟩ :=
          row_ready hσ A hd hd0 (by omega) h1G hv0 hO h1O
        have h2G : GoodU A H N θ2 := GoodU_congr h2nz (fun v hv => (h2low v hv).symm) h1G
        have hVS : VS0 σ (pr σ θ2) N = VS0 σ (pr σ θ1) N := VS0_congr N h2low
        have h2S : StarU σ (pr σ θ2) N T :=
          StarU_congr (fun v hv => (h2low v hv).symm)
            (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) h1S
        have h2K : T.Nonempty → KU σ (pr σ θ2) N T (ksAt A H N) := fun hne =>
          KU_congr (fun v hv => (h2low v hv).symm)
            (fun a ha => (h2ne a (hT' a ha) (hTne a ha)).symm) (h1K hne)
        obtain ⟨θ3, h3O, h3nz, h3low, h3S, h3K⟩ :=
          scale_stepU hσ hind A.hrel A.hP1 A.hR (ksAt A H N) ∅ h2nz
            (prU_nonconst hd hd0 h2G (v := v0) (by omega) (by omega)) hv0 hv0T hT' h2S h2K
            (by rw [hVS]; exact h2R)
            (fun k hk => by
              have hnc := prU_nonconst hd hd0 h2G (v := v0) (by omega) (by omega)
              have hPan2 : pr σ θ2 v0 ∈ An (Set.Icc (0 : ℝ) 1) := pr_mem_An hσ θ2 v0 _
              have hV2 : VS0 σ (pr σ θ2) N ≤ An (Set.Icc (0 : ℝ) 1) :=
                VS0_le_An hσ (fun v => pr_mem_An hσ θ2 v _) N
              have := VS0_finite σ (pr σ θ2) N
              rcases mem_insert.mp hk with rfl | hk
              · exact noSol_of_baseP A.hR0 hPan2 hnc hV2 (by rw [hVS]; exact h2R)
              · obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
                exact noSol_of_baseP (A.hbase i) hPan2 hnc hV2 (by
                  rw [hVS]
                  exact h2T i (by have := mem_range.mp hi; omega)))
            (fun Km hKm => absurd hKm (Finset.notMem_empty _)) hO h2O
        exact ⟨θ3, h3O, GoodU_congr h3nz (fun v hv => (h3low v hv).symm) h2G, h3S,
          fun _ => h3K⟩
    obtain ⟨θ2, h2O, h2G, h2S, h2K⟩ := key (lev d (N + 1)) (fun v hv => mem_lev.mp hv)
    have hne' : (lev d (N + 1)).Nonempty :=
      ⟨⟨⟨N + 1, by omega⟩, ⟨0, hd _⟩⟩, mem_lev.mpr rfl⟩
    refine ⟨θ2, h2O, h2G.1, fun n hn => ?_⟩
    rcases Nat.lt_or_ge n N with hlt | hge
    · exact h2G.2 n hlt
    · obtain rfl : n = N := by omega
      exact ⟨h2S, h2K hne'⟩

/-- The tangent kernel is zero where (3) descends in all layers, without biases. -/
theorem kernel_eq_bot_of_starU (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h) {θ : (layered d False).Param} (hnz : Nz θ)
    (hstar : ∀ n < h, StarU σ (pr σ θ) n (lev d (n + 1))) :
    ((layered d False).family σ ∅).kernel θ = ⊥ := by
  have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  rw [Family.mem_kernel_iff_fderiv] at hξ
  have hb0 : ∀ v, Graph.bias ξ v = 0 := fun v =>
    Graph.bias_of_not_biased ξ (layered.withoutBiases d v)
  have hker : ∀ v : LayeredVertex d, v.1.val = h → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv t _ =>
    hξ (fun _ => t) (fun _ _ => Set.notMem_empty _)
      ⟨v, (layered.isOutput_iff hd hh _).mpr hv⟩
  have step : ∀ (n : ℕ) (w : LayeredVertex d), w.1.val = n + 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ w t = 0) →
      ∀ a ∈ lev d (n + 1), Graph.weight ξ a w = 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ a t = 0 := by
    intro n w hw hz
    have hlt := w.1.isLt
    have hmem := dpr_mem_VS0 hσ hd hd0 θ ξ n
    have hrel : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ a ∈ lev d (n + 1),
        (Graph.weight ξ a w * σ (pr σ θ a x) + deriv σ (pr σ θ a x)
          * (if a.1.val = n + 1 then Graph.weight θ a w • dpr σ θ ξ a else 0) x) = 0 := by
      intro x hx
      have e1 := hz x hx
      rw [dpr_succ hσ hd hw, hb0, add_zero] at e1
      rw [← e1]
      refine sum_congr rfl fun a ha => ?_
      rw [if_pos (mem_lev.mp ha)]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have key := hstar n (by omega) (fun a => Graph.weight ξ a w)
      (fun a => if a.1.val = n + 1 then Graph.weight θ a w • dpr σ θ ξ a else 0)
      (fun a => by
        split_ifs with ha
        · exact Submodule.smul_mem _ _ (hmem a ha)
        · exact Submodule.zero_mem _) hrel
    refine fun a ha => ⟨(key a ha).1, fun t ht => ?_⟩
    have e1 := (key a ha).2 t ht
    rw [if_pos (mem_lev.mp ha)] at e1
    simp only [Pi.smul_apply, smul_eq_mul] at e1
    have hW : Graph.weight θ a w ≠ 0 := hnz a w (by
      show a.1.val + 1 = w.1.val
      have := mem_lev.mp ha
      omega)
    exact (mul_eq_zero.mp e1).resolve_left hW
  have hall : ∀ (k : ℕ) (v : LayeredVertex d), v.1.val + k = h → 0 < v.1.val →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, dpr σ θ ξ v t = 0 := by
    intro k
    induction k with
    | zero =>
      intro v hv _ t ht
      exact hker v (by omega) t ht
    | succ k ih =>
      intro v hv hv0
      obtain ⟨n, hn⟩ : ∃ n, v.1.val = n + 1 := ⟨v.1.val - 1, by omega⟩
      let w : LayeredVertex d := ⟨⟨n + 2, by omega⟩, ⟨0, hd _⟩⟩
      have hw : w.1.val = n + 2 := rfl
      exact (step n w hw (ih w (by omega) (by omega)) v (mem_lev.mpr hn)).2
  have hz : ∀ v : LayeredVertex d, 0 < v.1.val → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dpr σ θ ξ v t = 0 := fun v hv =>
    hall (h - v.1.val) v (by have := v.1.isLt; omega) hv
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_zero]
    by_cases hadj : (layered d False).adj a v
    · have hadj' : a.1.val + 1 = v.1.val := hadj
      rcases Nat.eq_zero_or_pos a.1.val with ha0 | hapos
      · have e1 := hz v (by omega) 1 h1I
        rw [dpr_one hσ hd hd0 (by omega), hb0] at e1
        rw [eq_a0 hd hd0 a ha0]
        linarith
      · obtain ⟨n, hn⟩ : ∃ n, a.1.val = n + 1 := ⟨a.1.val - 1, by omega⟩
        exact (step n v (by omega) (hz v (by omega)) a (mem_lev.mpr hn)).1
    · exact Graph.weight_of_not_adj ξ hadj
  · rw [Graph.bias_zero]
    exact hb0 v

theorem kernel_eq_bot_of_goodU (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hh : 0 < h) {A : DataU σ} {H : ℕ} {θ : (layered d False).Param} (hG : GoodU A H h θ) :
    ((layered d False).family σ ∅).kernel θ = ⊥ :=
  kernel_eq_bot_of_starU hσ hd hd0 hh hG.1 fun n hn => (hG.2 n hn).1

end Alg

namespace AnalyticStatement

open _root_.ConservationLaws.Dilation _root_.ConservationLaws.PolyExp Module

/-- **Sections `an-dilation` and `an-minimal` without biases, network part**: given the data
`Alg.DataU` of a real-analytic activation with `1, σ` independent over the polynomials, the
tangent kernel is zero at a dense set of parameters, so the Lie rank is full (scalar input and
output, any widths). -/
theorem fullRankScalar_of_dataU {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Indep2 σ) (A : Alg.DataU σ) : FullRankScalar False σ := by
  intro h d hh hd hd0 _
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ, -, hG⟩ := Alg.exists_goodU hσ hind A hd hd0 h h le_rfl (by omega) Set.univ
    isOpen_univ Set.univ_nonempty
  refine ⟨θ, ?_⟩
  have hk := Alg.kernel_eq_bot_of_goodU hσd hd hd0 (by omega) hG
  have key := (layered d False).finrank_le_lieRank_add_kernel σ θ
  rw [hk, finrank_bot] at key
  exact le_antisymm (Submodule.finrank_le _) (by omega)

end AnalyticStatement

end ConservationLaws
