/-
Existence part of Lemma `app-lem:goodopen` (sections/appendix/g-other.tex), the first level.

* `replaceLayer θ H W B`: the parameter `θ` with the weights into the layer `H` replaced by `W`
  and the biases of the layer `H` by `B`; its pre-activations below `H` are those of `θ`
  (`pre_replaceLayer_of_lt`), and at the layer `H` they are computed from the activations of
  `θ` (`pre_replaceLayer`).
* The line: `e = e_{i₀}`, and `x₀ = 0` with biases, `x₀ = e_{i₁}` (`i₁ ≠ i₀`, `d₀ ≥ 2`)
  without biases (the paper: "`x₀` and `ξ` linearly independent, possible because `d₀ ≥ 2`").
* `level_one`: the neurons `j` of the first layer get `s (u^1_j - z₀) = t - (j + 1)` along the
  line, so they switch on at `t = j + 1`.
-/
import ConservationLaws.Power.Extend
import ConservationLaws.Power.Kernel

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The parameter `θ` with the weights into the layer `H` replaced by `W` and the biases of the
layer `H` replaced by `B`. -/
noncomputable def replaceLayer (θ : (layered d wb).Param) (H : ℕ)
    (W : LayeredVertex d → LayeredVertex d → ℝ) (B : LayeredVertex d → ℝ) :
    (layered d wb).Param :=
  Graph.ofWeightsBiases (fun a v => if v.1.val = H then W a v else Graph.weight θ a v)
    (fun v => if v.1.val = H then B v else Graph.bias θ v)

theorem weight_replaceLayer_of_ne (θ : (layered d wb).Param) {H : ℕ} (W B)
    (a v : LayeredVertex d) (hv : v.1.val ≠ H) :
    Graph.weight (replaceLayer θ H W B) a v = Graph.weight θ a v := by
  rw [replaceLayer, Graph.weight_ofWeightsBiases]
  split_ifs with hadj
  · simp [hv]
  · rw [Graph.weight_of_not_adj _ hadj]

theorem bias_replaceLayer_of_ne (θ : (layered d wb).Param) {H : ℕ} (W B)
    (v : LayeredVertex d) (hv : v.1.val ≠ H) :
    Graph.bias (replaceLayer θ H W B) v = Graph.bias θ v := by
  rw [replaceLayer, Graph.bias_ofWeightsBiases]
  split_ifs with hb
  · simp [hv]
  · rw [Graph.bias_of_not_biased _ hb]

theorem pre_replaceLayer_of_lt (σ : ℝ → ℝ) (θ : (layered d wb).Param) {H : ℕ} (hH : 0 < H)
    (W B) (x : (layered d wb).Input → ℝ) (v : LayeredVertex d) (hv : v.1.val < H) :
    (layered d wb).pre σ (replaceLayer θ H W B) x v = (layered d wb).pre σ θ x v :=
  layered.pre_congr_of_le σ (H - 1)
    (fun a v hv => weight_replaceLayer_of_ne θ W B a v (by omega))
    (fun v hv => bias_replaceLayer_of_ne θ W B v (by omega)) x v (by omega)

theorem weight_replaceLayer_of_eq (θ : (layered d wb).Param) {H : ℕ} (W B)
    (a v : LayeredVertex d) (hv : v.1.val = H) (hadj : (layered d wb).adj a v) :
    Graph.weight (replaceLayer θ H W B) a v = W a v := by
  rw [replaceLayer, Graph.weight_ofWeightsBiases, if_pos hadj]
  simp [hv]

theorem bias_replaceLayer_of_eq (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d wb).Param) {H : ℕ} (W B)
    (v : LayeredVertex d) (hv : v.1.val = H) (hH : 0 < H) :
    Graph.bias (replaceLayer θ H W B) v = if wb then B v else 0 := by
  rw [replaceLayer, Graph.bias_ofWeightsBiases]
  by_cases hwb : wb
  · have hb : (layered d wb).biased v :=
      ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    rw [if_pos hb, if_pos hv, if_pos hwb]
  · have hb : ¬ (layered d wb).biased v := fun hb => hwb hb.1
    rw [if_neg hb, if_neg hwb]

/-- The pre-activation of a neuron of the layer `H` after replacing the layer `H`. -/
theorem pre_replaceLayer (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param) {H : ℕ}
    (hH : 0 < H) (W B) (x : (layered d wb).Input → ℝ) (Lf Hf : Fin (h + 1))
    (hL : Lf.val + 1 = Hf.val) (hHf : Hf.val = H) (j : Fin (d Hf)) :
    (layered d wb).pre σ (replaceLayer θ H W B) x ⟨Hf, j⟩
      = ∑ k : Fin (d Lf), W ⟨Lf, k⟩ ⟨Hf, j⟩ * (layered d wb).act σ θ x ⟨Lf, k⟩
        + (if wb then B ⟨Hf, j⟩ else 0) := by
  rw [layered.pre_eq_layer σ _ x hL j, bias_replaceLayer_of_eq hd θ W B _ hHf hH]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_replaceLayer_of_eq θ W B ⟨Lf, k⟩ ⟨Hf, j⟩ hHf
    (show (layered d wb).adj ⟨Lf, k⟩ ⟨Hf, j⟩ from hL)]
  congr 1
  by_cases hin : Lf.val = 0
  · rw [Graph.act_of_isInput σ _ x ((layered.isInput_iff hd _).mpr hin),
      Graph.act_of_isInput σ _ x ((layered.isInput_iff hd _).mpr hin)]
  · have h0 : 0 < (⟨Lf, k⟩ : LayeredVertex d).1.val := Nat.pos_of_ne_zero hin
    have h1 : (⟨Lf, k⟩ : LayeredVertex d).1.val < H := by show Lf.val < H; omega
    rw [layered.act_layer_pos hd σ _ x _ h0, layered.act_layer_pos hd σ _ x _ h0,
      pre_replaceLayer_of_lt σ θ hH W B x _ h1]

/-- The input vertex `i` of the layer `0`. -/
def inV (hd : ∀ ℓ, 0 < d ℓ) (i : Fin (d 0)) : (layered d wb).Input :=
  ⟨⟨0, i⟩, (layered.isInput_iff hd _).mpr rfl⟩

theorem inV_inj (hd : ∀ ℓ, 0 < d ℓ) {i j : Fin (d 0)} :
    inV (wb := wb) hd i = inV hd j ↔ i = j := by
  constructor
  · intro h1
    have h2 := congrArg (fun v : (layered d wb).Input => v.1) h1
    simp only [inV] at h2
    exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
  · rintro rfl; rfl

/-- The first input coordinate. -/
def i0 (hd : ∀ ℓ, 0 < d ℓ) : Fin (d 0) := ⟨0, hd 0⟩

/-- A second input coordinate (if `d₀ ≥ 2`). -/
noncomputable def i1 (hd : ∀ ℓ, 0 < d ℓ) : Fin (d 0) :=
  if h2 : 2 ≤ d 0 then ⟨1, h2⟩ else i0 hd

theorem i1_ne (hd : ∀ ℓ, 0 < d ℓ) (h2 : 2 ≤ d 0) : i1 hd ≠ i0 hd := by
  simp [i1, h2, i0, Fin.ext_iff]

/-- The direction `e = e_{i₀}` of the line. -/
noncomputable def lineE (hd : ∀ ℓ, 0 < d ℓ) : (layered d wb).Input → ℝ :=
  Pi.single (inV hd (i0 hd)) 1

/-- The base point: `0` with biases, `e_{i₁}` without biases. -/
noncomputable def lineX (hd : ∀ ℓ, 0 < d ℓ) : (layered d wb).Input → ℝ :=
  if wb then 0 else Pi.single (inV hd (i1 hd)) 1

/-- The weights of the first layer: `W_1[j, i₀] = s`, and without biases
`W_1[j, i₁] = -s (j + 1)`. -/
noncomputable def W1 (hd : ∀ ℓ, 0 < d ℓ) (s : ℝ) (a v : LayeredVertex d) : ℝ :=
  (if a = ⟨0, i0 hd⟩ then s else 0) +
    (if wb then 0 else if a = ⟨0, i1 hd⟩ then -s * ((v.2.val : ℝ) + 1) else 0)

/-- The biases of the first layer: `b_{1,j} = z₀ - s (j + 1)` with biases. -/
noncomputable def B1 (z0 s : ℝ) (v : LayeredVertex d) : ℝ := z0 - s * ((v.2.val : ℝ) + 1)

theorem W1_apply (hd : ∀ ℓ, 0 < d ℓ) (s : ℝ) (k : Fin (d 0)) (v : LayeredVertex d) :
    W1 (wb := wb) hd s ⟨0, k⟩ v = (if k = i0 hd then s else 0) +
      (if wb then 0 else if k = i1 hd then -s * ((v.2.val : ℝ) + 1) else 0) := by
  simp [W1]

/-- Along the line, `s (u^1_j - z₀) = t - (j + 1)`. -/
theorem level_one_line (hd : ∀ ℓ, 0 < d ℓ) (hh : 1 < h) {σ : ℝ → ℝ} {z0 s : ℝ}
    (hss : s * s = 1) (hcase : wb ∨ (z0 = 0 ∧ 2 ≤ d 0)) (θ : (layered d wb).Param)
    (v : LayeredVertex d) (hv : v.1.val = 1) (t : ℝ) :
    s * ((layered d wb).pre σ (replaceLayer θ 1 (W1 (wb := wb) hd s) (B1 z0 s))
        (lineX hd + t • lineE hd) v - z0) = t - ((v.2.val : ℝ) + 1) := by
  obtain ⟨⟨hf, hlt⟩, j⟩ := v
  simp only at hv
  subst hv
  rw [pre_replaceLayer hd σ θ one_pos _ _ _ 0 ⟨1, hlt⟩ (by simp) rfl j]
  set y : (layered d wb).Input → ℝ := lineX hd + t • lineE hd with hy
  have hact : ∀ k : Fin (d 0), (layered d wb).act σ θ y ⟨0, k⟩ = y (inV hd k) :=
    fun k => Graph.act_of_isInput σ θ _ _
  simp only [hact, W1_apply]
  by_cases hwb : wb
  · have hterm : ∀ k : Fin (d 0), ((if k = i0 hd then s else 0) +
        (if wb then 0 else if k = i1 hd then -s * ((j.val : ℝ) + 1) else 0)) *
        y (inV hd k) = if k = i0 hd then s * t else 0 := by
      intro k
      by_cases hk : k = i0 hd
      · subst hk; simp [hy, hwb, lineX, lineE]
      · simp [hy, hk, hwb, lineX, lineE, Pi.single_apply, inV_inj]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hwb, B1]
    linear_combination (t - (j.val + 1)) * hss
  · obtain ⟨hz, h2⟩ := hcase.resolve_left hwb
    have hne := i1_ne hd h2
    have hterm : ∀ k : Fin (d 0), ((if k = i0 hd then s else 0) +
        (if wb then 0 else if k = i1 hd then -s * ((j.val : ℝ) + 1) else 0)) *
        y (inV hd k)
          = (if k = i0 hd then s * t else 0) +
            (if k = i1 hd then -s * ((j.val : ℝ) + 1) else 0) := by
      intro k
      by_cases hk : k = i0 hd
      · subst hk
        simp [hy, hwb, lineX, lineE, Pi.single_apply, inV_inj, Ne.symm hne]
      · by_cases hk1 : k = i1 hd
        · subst hk1; simp [hy, hwb, lineX, lineE, Pi.single_apply, inV_inj, hne]
        · simp [hy, hk, hk1, hwb, lineX, lineE, Pi.single_apply, inV_inj]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hwb, hz]
    linear_combination (t - (j.val + 1)) * hss

theorem layeredVertex_eq_of_val {a v : LayeredVertex d} (h1 : a.1 = v.1)
    (h2 : a.2.val = v.2.val) : a = v := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨v1, v2⟩ := v
  simp only at h1
  subst h1
  simp only at h2
  rw [Fin.ext h2]

/-- A tuple is good up to the level `0` for any data (there is nothing to check). -/
theorem isGoodUpTo_one (σ : ℝ → ℝ) (z0 s : ℝ) (θ : (layered d wb).Param)
    (x0 e : (layered d wb).Input → ℝ) (ω : ℝ) (τ : LayeredVertex d → ℝ) :
    IsGoodUpTo 1 σ z0 s θ x0 e ω τ :=
  ⟨fun _ h1 h2 => by omega, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega,
    fun _ h1 h2 => by omega, fun _ _ h1 _ h3 => by omega, fun _ _ _ h1 h2 => by omega⟩

/-- **The first level** of the construction: some parameter makes the first hidden layer good
along the line `lineX + t lineE`. -/
theorem level_one (hd : ∀ ℓ, 0 < d ℓ) (hh : 1 < h) {σ : ℝ → ℝ} {z0 s : ℝ}
    (hss : s * s = 1) (hcase : wb ∨ (z0 = 0 ∧ 2 ≤ d 0)) (θ : (layered d wb).Param) :
    ∃ θ' : (layered d wb).Param, ∃ ω : ℝ, ∃ τ : LayeredVertex d → ℝ,
      IsGoodUpTo 2 σ z0 s θ' (lineX hd) (lineE hd) ω τ := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, mul_zero] at hss; exact zero_ne_one hss
  set θ' := replaceLayer θ 1 (W1 (wb := wb) hd s) (B1 z0 s) with hθ'
  set ω : ℝ := (d ⟨1, by omega⟩ : ℝ) + 1 with hω
  have hline := level_one_line (σ := σ) hd hh hss hcase θ
  refine ⟨θ', ω, _, (isGoodUpTo_one σ z0 s θ (lineX hd) (lineE hd) ω fun _ => 0).extend
    (θ' := θ') (ω' := ω) (fun x v hv => pre_replaceLayer_of_lt σ θ one_pos _ _ x v hv) le_rfl
    (fun v h1 h2 => by omega) (fun v => (v.2.val : ℝ) + 1) (fun v hv => ?_)
    (fun a v h1 h2 h3 => by omega) (fun a v h1 h2 h3 => ?_)⟩
  · have hpre : ∀ t, (layered d wb).pre σ θ' (lineX hd + t • lineE hd) v
        = z0 + s * (t - ((v.2.val : ℝ) + 1)) := fun t => by
      have := hline v hv t
      linear_combination s * this - ((layered d wb).pre σ θ' (lineX hd + t • lineE hd) v - z0) * hss
    refine ⟨?_, ?_, ?_, fun t ht _ => ?_⟩
    · obtain ⟨⟨hf, hlt⟩, j⟩ := v
      simp only at hv
      subst hv
      have := j.isLt
      simp only [hω]
      have : (j.val : ℝ) < (d ⟨1, hlt⟩ : ℝ) := by exact_mod_cast this
      linarith
    · rw [hpre]; ring
    · have hf : (fun t => (layered d wb).pre σ θ' (lineX hd + t • lineE hd) v)
          = fun t => z0 + s * (t - ((v.2.val : ℝ) + 1)) := funext hpre
      rw [hf]
      have hd' : HasDerivAt (fun t => z0 + s * (t - ((v.2.val : ℝ) + 1))) (s * 1) ((v.2.val : ℝ) + 1) :=
        (((hasDerivAt_id _).sub_const _).const_mul s).const_add z0
      rw [hd'.deriv, mul_one, hss]
      exact one_pos
    · rw [hline v hv t]; linarith
  · intro heq
    exact h3 (layeredVertex_eq_of_val h1 (by exact_mod_cast (add_right_cancel heq)))

end Power

end ConservationLaws
