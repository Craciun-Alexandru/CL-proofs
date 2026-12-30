/-
**Theorem `app-s-thm:two` (i), kernel part, on the network** (sections/appendix/c-no-laws.tex):
the two-layer network `layered d wb` with `d = (d_0, m, 1)`.

* `TwoLayer.rel`: the relation `app-s-eq:rel2` attached to a variation `ξ`, and
  `TwoLayer.rel_Phi`: it holds off the hyperplanes if `ξ ∈ N(θ)`.
* `TwoLayer.kernel_eq_bot`: `N(θ) = 0`.
-/
import ConservationLaws.TwoLayer.Network

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoLayer

open scoped Classical
open Finset Polynomial Set

/-- **The non-resonance hypothesis** of `app-s-thm:two` (i) (Definition `app-s-def:res`):
`α σ + (β z + γ) σ' = q` on `z ≠ 0` with a polynomial `q` forces `α = β = γ = 0`; without biases
(`¬ wb`) only for `γ = 0`. -/
def NotResonantFor (wb : Prop) (σ : ℝ → ℝ) : Prop :=
  ∀ (A B Γ : ℝ) (q : ℝ[X]), (wb ∨ Γ = 0) →
    (∀ z, z ≠ 0 → A * σ z + (B * z + Γ) * deriv σ z = q.eval z) → A = 0 ∧ B = 0 ∧ Γ = 0

/-- The linear functional `x ↦ ∑_i W_i x_i`. -/
noncomputable def lin {I : Type*} [Fintype I] (W : I → ℝ) : Module.Dual ℝ (I → ℝ) :=
  ∑ i, W i • LinearMap.proj i

theorem lin_apply {I : Type*} [Fintype I] (W : I → ℝ) (x : I → ℝ) :
    lin W x = ∑ i, W i * x i := by
  simp [lin]

theorem lin_single {I : Type*} [Fintype I] [DecidableEq I] (W : I → ℝ) (i0 : I) :
    lin W (Pi.single i0 1) = W i0 := by
  simp [lin_apply, Pi.single_apply]

variable {d : Fin 3 → ℕ} {wb : Prop}

/-- The input `i` of the layer `0`. -/
def inp (hd : ∀ ℓ, 0 < d ℓ) (i : Fin (d 0)) : (layered d wb).Input :=
  ⟨⟨0, i⟩, (layered.isInput_iff hd _).mpr rfl⟩

/-- The (first) output neuron. -/
def outV (hd : ∀ ℓ, 0 < d ℓ) : LayeredVertex d := ⟨2, ⟨0, hd 2⟩⟩

theorem sum_input (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (k : Fin (d 1)) (F : LayeredVertex d → ℝ) :
    ∑ a, (if (layered d wb).adj a ⟨1, k⟩ then F a * (layered d wb).act σ θ x a else 0)
      = ∑ i : (layered d wb).Input, F i.1 * x i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (layered d wb).IsInput]
  have hz : ∑ a : {a // ¬ (layered d wb).IsInput a},
      (if (layered d wb).adj a.1 ⟨1, k⟩ then F a.1 * (layered d wb).act σ θ x a.1 else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      rw [if_neg]
      intro hadj
      refine a.2 ((layered.isInput_iff hd _).mpr ?_)
      have := (layered.adj_iff (withBias := wb)).mp hadj
      simp at this
      omega
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := (layered.isInput_iff hd i.1).mp i.2
  rw [if_pos (by show i.1.1.val + 1 = (1 : Fin 3).val; simp [h0]),
    Graph.act_of_isInput σ θ x i.2]

theorem sum_hidden (hd : ∀ ℓ, 0 < d ℓ) (F : LayeredVertex d → ℝ) :
    ∑ a, (if (layered d wb).adj a (outV hd) then F a else 0) = ∑ k : Fin (d 1), F ⟨1, k⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp [layered.adj_iff, outV]

theorem pre_one (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (k : Fin (d 1)) :
    (layered d wb).pre σ θ x ⟨1, k⟩
      = lin (fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩) x
        + Graph.bias θ ⟨1, k⟩ := by
  rw [Graph.pre_eq_sum_ite, sum_input hd σ θ x k (fun a => Graph.weight θ a ⟨1, k⟩), lin_apply]

theorem dpre_one (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (ξ : (layered d wb).Param) (k : Fin (d 1)) :
    (layered d wb).dpre σ θ x ξ ⟨1, k⟩
      = lin (fun i : (layered d wb).Input => Graph.weight ξ i.1 ⟨1, k⟩) x
        + Graph.bias ξ ⟨1, k⟩ := by
  rw [Graph.dpre_eq_of_parents_input σ θ x ξ _ fun a hadj => (layered.isInput_iff hd a).mpr (by
      have := (layered.adj_iff (withBias := wb)).mp hadj; simp at this; omega),
    sum_input hd σ θ x k (fun a => Graph.weight ξ a ⟨1, k⟩), lin_apply]

/-- The relation `app-s-eq:rel2` of a variation `ξ` at `θ`. -/
noncomputable def rel (hd : ∀ ℓ, 0 < d ℓ) (θ ξ : (layered d wb).Param) :
    Rel ((layered d wb).Input → ℝ) (Fin (d 1)) where
  φ k := lin fun i : (layered d wb).Input => Graph.weight θ i.1 ⟨1, k⟩
  ψ k := lin fun i : (layered d wb).Input => Graph.weight ξ i.1 ⟨1, k⟩
  c k := Graph.bias θ ⟨1, k⟩
  γ k := Graph.bias ξ ⟨1, k⟩
  α k := Graph.weight ξ ⟨1, k⟩ (outV hd)
  a k := Graph.weight θ ⟨1, k⟩ (outV hd)
  γ0 := Graph.bias ξ (outV hd)

/-- **The relation `app-s-eq:rel2`** holds off the hyperplanes for every `ξ ∈ N(θ)`. -/
theorem rel_Phi (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y)
    {θ ξ : (layered d wb).Param} (hξ : ξ ∈ ((layered d wb).family σ {0}).kernel θ)
    (x : (layered d wb).Input → ℝ) (hx : (rel hd θ ξ).Good x) : (rel hd θ ξ).Phi σ x = 0 := by
  have hK : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ σ z := fun z hz =>
    (hσ z (by simpa using hz)).differentiableAt
  have hadm : x ∈ (layered d wb).admissible σ {0} θ := by
    intro v hv
    obtain ⟨ℓ, k⟩ := v
    have h1 := (layered.isHidden_iff hd _).mp hv
    have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
    subst hℓ
    rw [pre_one hd, Set.mem_singleton_iff]
    exact hx k
  have hout : (layered d wb).IsOutput (outV hd) :=
    (layered.isOutput_iff hd (by norm_num) _).mpr rfl
  have h0 : (layered d wb).dpre σ θ x ξ (outV hd) = 0 :=
    (Family.mem_kernel_iff_fderiv _).mp hξ x hadm ⟨outV hd, hout⟩
  rw [Graph.dpre_eq_of_admissible hK hadm, sum_hidden hd] at h0
  rw [← h0]
  simp only [Rel.Phi, Rel.term, rel]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered d wb).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [if_neg hnin, Graph.act_of_not_isInput σ θ x hnin, pre_one hd, dpre_one hd]
  ring

/-- **Theorem `app-s-thm:two` (i), kernel part.** Two-layer network `(d_0, m, 1)`, with biases
(`wb`) or without. Let `σ` be analytic on `ℝ \ {0}`, not a polynomial on one of the half-lines,
and not resonant (`NotResonantFor wb σ`). If all `a_k ≠ 0`, all `w_k ≠ 0` and the `w_k` are
pairwise non-parallel, then `N(θ) = 0`. -/
theorem kernel_eq_bot (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ}
    (hσ : ∀ y, y ≠ 0 → AnalyticAt ℝ σ y) (hnp : ¬ PolyOn σ (Ioi 0) ∨ ¬ PolyOn σ (Iio 0))
    (hres : NotResonantFor wb σ) (θ : (layered d wb).Param)
    (ha : ∀ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ (outV hd) ≠ 0)
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0)
    (hpar : ∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
      ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) :
    ((layered d wb).family σ {0}).kernel θ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  set R := rel hd θ ξ with hR
  have hφ : ∀ k, R.φ k ≠ 0 := by
    intro k h
    obtain ⟨i, hi⟩ := hw k
    have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
    simp only [hR, rel, lin_single, LinearMap.zero_apply] at this
    exact hi this
  have hpar' : ∀ j k, j ≠ k → ∀ s : ℝ, R.φ j ≠ s • R.φ k := by
    intro j k hjk s h
    obtain ⟨i, hi⟩ := hpar j k hjk s
    have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
    simp only [hR, rel, lin_single, LinearMap.smul_apply, smul_eq_mul] at this
    exact hi this
  have hrel : ∀ x, R.Good x → R.Phi σ x = 0 := rel_Phi hd hσ hξ
  -- every neuron: `α_k = 0`, `ψ_k = 0`, `γ_k = 0`
  have hk : ∀ k, R.α k = 0 ∧ R.ψ k = 0 ∧ R.γ k = 0 := by
    intro k
    obtain ⟨β, hψ, q, hq⟩ := Rel.core hσ hnp hpar' hφ ha hrel k
    have hΓ : wb ∨ R.a k * (R.γ k - β * R.c k) = 0 := by
      by_cases hwb : wb
      · exact Or.inl hwb
      · right
        have hnb : ¬ (layered d wb).biased ⟨1, k⟩ := fun h => hwb h.1
        simp only [hR, rel, Graph.bias_of_not_biased _ hnb]
        ring
    obtain ⟨h1, h2, h3⟩ := hres (R.α k) (R.a k * β) (R.a k * (R.γ k - β * R.c k)) q hΓ
      fun z hz => by rw [← hq z hz]; simp only [Rel.g]; ring
    have hβ : β = 0 := (mul_eq_zero.mp h2).resolve_left (ha k)
    have hγ : R.γ k = 0 := by
      have := (mul_eq_zero.mp h3).resolve_left (ha k)
      rw [hβ] at this; linarith
    exact ⟨h1, by rw [hψ, hβ, zero_smul], hγ⟩
  -- the output bias
  have hγ0 : R.γ0 = 0 := by
    obtain ⟨x0, hx0k, hx0j⟩ := exists_generic R.φ R.c ⟨0, hd 1⟩ (hφ _)
      (fun j hj => hpar' j _ hj) 1
    have h := hrel x0 (Rel.good_of_generic one_ne_zero hx0k hx0j)
    simp only [Rel.Phi, Rel.term] at h
    rw [Finset.sum_eq_zero fun k _ => by
      rw [(hk k).1, (hk k).2.1, (hk k).2.2]; simp] at h
    linarith
  -- hence `ξ = 0`
  have hW0 : ∀ a v, Graph.weight (0 : (layered d wb).Param) a v = 0 := fun a v => by
    rw [← Graph.weightL_apply, map_zero]
  have hB0 : ∀ v, Graph.bias (0 : (layered d wb).Param) v = 0 := fun v => by
    rw [← Graph.biasL_apply, map_zero]
  have hvout : ∀ k : Fin (d 2), (⟨2, k⟩ : LayeredVertex d) = outV hd := fun k => by
    simp only [outV]
    congr
    ext
    have := k.isLt
    omega
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [hW0]
    by_cases hav : (layered d wb).adj a v
    · obtain ⟨ℓ, i⟩ := a
      obtain ⟨ℓ', k⟩ := v
      have hadj := (layered.adj_iff (withBias := wb)).mp hav
      rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
      · have hℓ' : ℓ' = 1 := Fin.ext (by simp at hadj ⊢; omega)
        subst hℓ'
        have := LinearMap.congr_fun (hk k).2.1 (Pi.single (inp hd i) 1)
        simp only [hR, rel, lin_single, LinearMap.zero_apply] at this
        exact this
      · have hℓ' : ℓ' = 2 := Fin.ext (by simp at hadj ⊢; omega)
        subst hℓ'
        rw [hvout k]
        exact (hk i).1
      · exfalso
        have := ℓ'.isLt
        simp at hadj
        omega
    · exact Graph.weight_of_not_adj _ hav
  · rw [hB0]
    obtain ⟨ℓ, k⟩ := v
    rcases (show ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 by fin_cases ℓ <;> simp) with rfl | rfl | rfl
    · refine Graph.bias_of_not_biased _ fun hb => ?_
      obtain ⟨a, ha'⟩ := hb.2
      simp at ha'
    · exact (hk k).2.2
    · rw [hvout k]
      exact hγ0

end TwoLayer

end ConservationLaws
