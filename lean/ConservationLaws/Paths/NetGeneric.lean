/-
**Generic parameters and the descent hypothesis** (Section `an-rad`, paragraph "Paths";
blueprint `paths`, Part C, Gap C').

* `Paths.exists_dense_good`: the parameters with nonzero weights and nonconstant
  pre-activations contain a dense open set (one analytic function of the parameter, nonzero at
  the parameter with all weights `1`).
* `Paths.MultiSep σ m b c`: **named hypothesis**, the step C2 (ii) (`MultiStep`) on a dense
  subset of a nonempty open set, at the parameters with nonzero weights and nonconstant
  pre-activations.
* `Paths.pathDescent_of_multiSep`: `MultiSep` gives `PathDescent`.
* `AnalyticStatement.algRadMobiusUnbiased_of_multiSep`: the path case of `an-rad` from the
  chain lemma in the case `b c ≠ 0` and `MultiSep`.
-/
import ConservationLaws.Paths.NetAssemble

namespace ConservationLaws

namespace Paths

open PolyExp Mobius Finset Set
open scoped RealInnerProductSpace Gradient Classical Topology

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {σ : ℝ → ℝ} {m : ℕ} {a b c δ : ℝ}

/-- The parameter with all weights `1`. -/
noncomputable def allOnes (d : Fin (h + 1) → ℕ) : (layered d False).Param :=
  Graph.paramOf (fun _ _ => 1) (fun _ => 0)

theorem weight_allOnes {a v : LayeredVertex d} (hav : (layered d False).adj a v) :
    Graph.weight (allOnes d) a v = 1 := by
  rw [allOnes, Graph.weight_paramOf, if_pos hav]

theorem pr_allOnes_layer (σ : ℝ → ℝ) {v w : LayeredVertex d} (hvw : v.1 = w.1) :
    pr σ (allOnes d) v = pr σ (allOnes d) w := by
  funext t
  simp only [pr]
  rw [Graph.pre_eq_sum_ite, Graph.pre_eq_sum_ite, bias_zero, bias_zero]
  congr 1
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hiff : (layered d False).adj a' v ↔ (layered d False).adj a' w := by
    show a'.1.val + 1 = v.1.val ↔ a'.1.val + 1 = w.1.val
    rw [hvw]
  by_cases hv : (layered d False).adj a' v
  · rw [if_pos hv, if_pos (hiff.mp hv), allOnes, Graph.weight_paramOf, Graph.weight_paramOf,
      if_pos hv, if_pos (hiff.mp hv)]
  · rw [if_neg hv, if_neg (fun h' => hv (hiff.mpr h'))]

theorem nonConst_allOnes (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) : NonConst σ (allOnes d) := by
  have hc : Continuous σ := continuousOn_univ.mp hσ.continuousOn
  have key : ∀ k, ∀ v : LayeredVertex d, v.1.val = k + 1 →
      ∃ t₁ t₂, pr σ (allOnes d) v t₁ ≠ pr σ (allOnes d) v t₂ := by
    intro k
    induction k with
    | zero =>
      intro v hv
      refine ⟨0, 1, ?_⟩
      have hadj : (layered d False).adj (a0 hd) v := show (0 : ℕ) + 1 = v.1.val by omega
      rw [pr_one hd hd0 hv, pr_one hd hd0 hv, bias_zero, weight_allOnes hadj]
      norm_num
    | succ k ih =>
      intro v hv
      have hk : k + 1 < h + 1 := by have := v.1.isLt; omega
      let i0 : LayeredVertex d := ⟨⟨k + 1, hk⟩, ⟨0, hd _⟩⟩
      have hi0 : i0 ∈ lev d (k + 1) := mem_lev.mpr rfl
      obtain ⟨t₁, t₂, ht⟩ := ih i0 rfl
      obtain ⟨y₁, y₂, hy⟩ := nonconst_comp hσ hσc
        (continuousOn_univ.mp (analytic_pr hσ (allOnes d) i0).continuousOn) ht
      have hform : ∀ t, pr σ (allOnes d) v t
          = (lev d (k + 1)).card * σ (pr σ (allOnes d) i0 t) := fun t => by
        rw [pr_succ hd hv, bias_zero, add_zero, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiv : (layered d False).adj i v := adj_of_lev hi hv
        rw [weight_allOnes hiv, one_mul,
          pr_allOnes_layer σ (show i.1 = i0.1 from Fin.ext (by rw [mem_lev.mp hi]))]
      have hcard : ((lev d (k + 1)).card : ℝ) ≠ 0 := by
        have := Finset.card_pos.mpr ⟨i0, hi0⟩
        positivity
      refine ⟨y₁, y₂, fun he => hy ?_⟩
      rw [hform, hform] at he
      exact mul_left_cancel₀ hcard he
  intro v hv
  exact key (v.1.val - 1) v (by omega)

/-- **Good parameters are generic**: there is a dense open set of parameters with nonzero
weights and nonconstant pre-activations. -/
theorem exists_dense_good (hσ : AnalyticOnNhd ℝ σ univ) (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) :
    ∃ G : Set (layered d False).Param, IsOpen G ∧ Dense G ∧ ∀ θ ∈ G, Nz θ ∧ NonConst σ θ := by
  have hNC1 := nonConst_allOnes hσ hσc hd hd0
  choose t₁ t₂ ht using fun v : {v : LayeredVertex d // 1 ≤ v.1.val} => hNC1 v.1 v.2
  let F : (layered d False).Param → ℝ := fun θ =>
    (∏ a : LayeredVertex d, ∏ v : LayeredVertex d,
        if (layered d False).adj a v then Graph.weight θ a v else 1)
      * ∏ v : {v : LayeredVertex d // 1 ≤ v.1.val},
        (pr σ θ v.1 (t₁ v) - pr σ θ v.1 (t₂ v))
  have hwan : ∀ a v : LayeredVertex d,
      AnalyticOnNhd ℝ (fun θ : (layered d False).Param => Graph.weight θ a v) univ := by
    intro a v θ _
    rw [show (fun θ : (layered d False).Param => Graph.weight θ a v) = ⇑(Graph.weightL a v)
      from funext fun θ => (Graph.weightL_apply a v θ).symm]
    exact (Graph.weightL a v).analyticAt θ
  have hFan : AnalyticOnNhd ℝ F univ := by
    intro θ _
    refine AnalyticAt.mul ?_ ?_
    · refine Finset.analyticAt_fun_prod _ fun a _ => Finset.analyticAt_fun_prod _ fun v _ => ?_
      by_cases hav : (layered d False).adj a v
      · simp only [hav, if_true]; exact hwan a v θ (mem_univ _)
      · simp only [hav, if_false]; exact analyticAt_const
    · refine Finset.analyticAt_fun_prod _ fun v _ => ?_
      exact (Graph.analyticAt_pre hσ _ v.1 θ).sub (Graph.analyticAt_pre hσ _ v.1 θ)
  have hF1 : F (allOnes d) ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Finset.prod_ne_zero_iff.mpr fun v _ => ?_) (Finset.prod_ne_zero_iff.mpr fun v _ =>
        sub_ne_zero.mpr (ht v))
    by_cases hav : (layered d False).adj a v
    · rw [if_pos hav, weight_allOnes hav]; exact one_ne_zero
    · rw [if_neg hav]; exact one_ne_zero
  refine ⟨{θ | F θ ≠ 0}, isOpen_ne_fun (continuousOn_univ.mp hFan.continuousOn)
    continuous_const, Family.dense_ne_zero_of_analytic hFan hF1, fun θ hθ => ⟨?_, ?_⟩⟩
  · intro a v hav
    have h1 := (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hθ)) a (mem_univ _)
    have h2 := (Finset.prod_ne_zero_iff.mp h1) v (mem_univ _)
    rwa [if_pos hav] at h2
  · intro v hv
    exact ⟨t₁ ⟨v, hv⟩, t₂ ⟨v, hv⟩, sub_ne_zero.mp
      ((Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hθ)) ⟨v, hv⟩ (mem_univ _))⟩

theorem subset_closure_inter {X : Type*} [TopologicalSpace X] {U S G : Set X}
    (hS : U ⊆ closure S) (hG : IsOpen G) (hGd : Dense G) (hU : IsOpen U) :
    U ⊆ closure (S ∩ G) := by
  intro x hx
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨y, ⟨hyo, hyU⟩, hyG⟩ := hGd.inter_open_nonempty (o ∩ U) (ho.inter hU) ⟨x, hxo, hx⟩
  obtain ⟨z, ⟨⟨hzo, -⟩, hzG⟩, hzS⟩ := mem_closure_iff.mp (hS hyU) ((o ∩ U) ∩ G)
    ((ho.inter hU).inter hG) ⟨⟨hyo, hyU⟩, hyG⟩
  exact ⟨z, hzo, hzS, hzG⟩

/-- **C2 (ii) on a dense subset of an open set, as a named hypothesis** (Section `an-rad`,
paragraph "Paths": the "two-predecessor moving-pole argument", the argument for `β₊ = 0` and the
separation of the neurons, read at generic parameters as in Gap C'). For every bias-free
architecture `(1, d₁, …, d_{h-1}, 1)` with `h ≥ 2` there are a nonempty open `U` and `S` dense in
`U` such that `MultiStep` holds at every `θ ∈ S ∩ U` with nonzero weights and nonconstant
pre-activations. -/
def MultiSep (σ : ℝ → ℝ) (m : ℕ) (b c : ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    ∃ U S : Set (layered d False).Param, IsOpen U ∧ U.Nonempty ∧ U ⊆ closure S ∧
      ∀ θ ∈ S, θ ∈ U → Nz θ → NonConst σ θ → MultiStep σ m b c θ

/-- **The descent to paths from C2 (ii)** (C1, C2 (i), C3 proved). -/
theorem pathDescent_of_multiSep (hM : MobiusNormal σ m a b c δ) (hσ : AnalyticOnNhd ℝ σ univ)
    (hσc : ∃ z₁ z₂, σ z₁ ≠ σ z₂) (hMS : MultiSep σ m b c) : PathDescent σ := by
  intro h d hh hd hd0 hdl
  obtain ⟨U, S, hU, hUne, hS, hstep⟩ := hMS h d hh hd hd0 hdl
  obtain ⟨G, hG, hGd, hgood⟩ := exists_dense_good hσ hσc hd hd0
  refine ⟨U, S ∩ G, hU, hUne, subset_closure_inter hS hG hGd hU, ?_⟩
  rintro θ ⟨hθS, hθG⟩ hθU ξ hξ π x' o'
  obtain ⟨hNz, hNC⟩ := hgood θ hθG
  exact restr_orth_of_good hM hσ hσc hd hd0 (by omega) hNz hNC (hstep θ hθS hθU hNz hNC) hξ π
    x' o'

end Paths

namespace AnalyticStatement

/-- **C2 (ii)** (`Paths.MultiSep`) for the activations of `algRadMobiusUnbiased`. Statement
only. -/
def multiSepMobius : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ Set.univ → ¬ IsRat σ →
    ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
      d ≠ 0 → a * d - b * c ≠ 0 → (b ≠ 0 ∨ c ≠ 0) →
      (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → Paths.MultiSep σ m b c

theorem nonconst_of_not_isRat {σ : ℝ → ℝ} (hnr : ¬ IsRat σ) : ∃ z₁ z₂, σ z₁ ≠ σ z₂ := by
  by_contra hcon
  push Not at hcon
  exact hnr ⟨Polynomial.C (σ 0), 1, fun z => by simp, funext fun z => by simp [hcon z 0]⟩

/-- **`pathDescentMobius` from C2 (ii).** -/
theorem pathDescentMobius_of_multiSep (hS : multiSepMobius) : pathDescentMobius := by
  intro σ hσ hnr m a b c d hm hmin hd hdet hbc hE
  exact Paths.pathDescent_of_multiSep (Paths.MobiusNormal.of_eq (by omega) hdet hE) hσ
    (nonconst_of_not_isRat hnr) (hS σ hσ hnr m a b c d hm hmin hd hdet hbc hE)

/-- **The paper's path case** (`algRadMobiusUnbiased`) from the chain lemma in the case
`b c ≠ 0` and C2 (ii). -/
theorem algRadMobiusUnbiased_of_multiSep (hC : chainMobius) (hS : multiSepMobius) :
    algRadMobiusUnbiased :=
  algRadMobiusUnbiased_of_descent hC (pathDescentMobius_of_multiSep hS)

end AnalyticStatement

end ConservationLaws
