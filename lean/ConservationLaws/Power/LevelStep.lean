/-
Existence part of Lemma `app-lem:goodopen` (sections/appendix/g-other.tex), the levels
`H ≥ 2`.

Given a tuple good up to the level `H - 1`, let `k*` be the neuron of the layer `H - 1` which
switches on last, at `α = α_{H-1}`, and `F = s (u^{H-1}_{k*} - z₀)`. With biases put `F₂ = 1`;
without biases (`z₀ = 0`, `d_{H-1} ≥ 2`) let `F₂ = s (u^{H-1}_{k₂} - z₀)` for a second neuron
`k₂ ≠ k*`, which switched on before `α`. The neuron `j` of the layer `H` gets the weight `s/c_s`
from `k*` and the bias `z₀ - s ρ_j` (with biases), respectively the weight `-(s/c_s) ρ_j` from
`k₂` (without biases), with `ρ_j = (F(c_j)/F₂(c_j))^r`; then
`s (u^H_j - z₀) = F^r - ρ_j F₂^r` after `α`, which by `exists_level` switches on at `c_j`,
`c_j = α + (j + 1) δ / (d_H + 1)`. The end point `ω` shrinks to `α + δ`.

This is where the hypothesis `d_{H-1} ≥ 2` of case (b) is used (the paper's `Q = A_1/A_2`).
-/
import ConservationLaws.Power.Level1

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

theorem sigma_mk_eq_iff {ℓ : Fin (h + 1)} {k k' : Fin (d ℓ)} :
    (⟨ℓ, k⟩ : LayeredVertex d) = ⟨ℓ, k'⟩ ↔ k = k' := by
  simp

/-- **The levels `H ≥ 2`** of the construction of a good point. -/
theorem level_step (hd : ∀ ℓ, 0 < d ℓ) {cp cm z0 r s cs : ℝ} (hr0 : 0 < r)
    (hsc : Side cp cm s cs) (hcs : cs ≠ 0) {H : ℕ} (hH2 : 2 ≤ H) (hHh : H < h)
    (hcase : wb ∨ (z0 = 0 ∧ ∀ ℓ : Fin (h + 1), ℓ.val = H - 1 → 2 ≤ d ℓ))
    {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ} {ω : ℝ}
    {τ : LayeredVertex d → ℝ} (hG : IsGoodUpTo H (powerAbout cp cm z0 r) z0 s θ x0 e ω τ) :
    ∃ θ' : (layered d wb).Param, ∃ ω' : ℝ, ∃ τ' : LayeredVertex d → ℝ,
      IsGoodUpTo (H + 1) (powerAbout cp cm z0 r) z0 s θ' x0 e ω' τ' := by
  set σ := powerAbout cp cm z0 r with hσ
  have han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z := analyticAt_powerAbout'
  have hss := hsc.sq
  have hs0 := hsc.ne_zero
  let Lf : Fin (h + 1) := ⟨H - 1, by omega⟩
  let Hf : Fin (h + 1) := ⟨H, by omega⟩
  have hLH : Lf.val + 1 = Hf.val := by simp [Lf, Hf]; omega
  -- the neuron of the layer `H - 1` switching on last
  obtain ⟨ks, -, hks⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d Lf)))
    (fun k => τ ⟨Lf, k⟩) ⟨⟨0, hd _⟩, Finset.mem_univ _⟩
  set α := τ ⟨Lf, ks⟩ with hα
  have hLpos' : ∀ k : Fin (d Lf), 0 < (⟨Lf, k⟩ : LayeredVertex d).1.val :=
    fun k => by simp [Lf]; omega
  have hLlt' : ∀ k : Fin (d Lf), (⟨Lf, k⟩ : LayeredVertex d).1.val < H :=
    fun k => by simp [Lf]; omega
  have hLpos := hLpos' ks
  have hLlt := hLlt' ks
  have hαω : α < ω := hG.lt_omega _ hLpos hLlt
  -- a second neuron (without biases)
  obtain ⟨k2, hk2⟩ : ∃ k2 : Fin (d Lf), ¬ wb → k2 ≠ ks := by
    by_cases hwb : wb
    · exact ⟨ks, fun h' => absurd hwb h'⟩
    · obtain ⟨-, h2⟩ := hcase.resolve_left hwb
      have h2' := h2 Lf rfl
      refine ⟨⟨if ks.val = 0 then 1 else 0, by split_ifs <;> omega⟩, fun _ h' => ?_⟩
      have := congrArg Fin.val h'
      split_ifs at this with h0 <;> simp at this <;> omega
  -- the zeros of the layers below `H` come before `α`
  have hbelow : ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val < H → τ a ≤ α := by
    intro a h1 h2
    by_cases ha : a.1.val = H - 1
    · obtain ⟨⟨af, hlt⟩, k⟩ := a
      simp only at ha
      subst ha
      exact hks k (Finset.mem_univ _)
    · exact (hG.tau_lt hd a ⟨Lf, ks⟩ h1 (by simp [Lf]; omega) hLlt).le
  have hk2α : ¬ wb → τ ⟨Lf, k2⟩ < α := fun hwb =>
    lt_of_le_of_ne (hks k2 (Finset.mem_univ _))
      (hG.inj _ _ rfl (hLpos' k2) (hLlt' k2) (fun h' => hk2 hwb (sigma_mk_eq_iff.mp h')))
  set P : LayeredVertex d → ℝ → ℝ := fun v t => (layered d wb).pre σ θ (x0 + t • e) v with hP
  set F : ℝ → ℝ := fun t => s * (P ⟨Lf, ks⟩ t - z0) with hF
  set F2 : ℝ → ℝ := fun t => if wb then 1 else s * (P ⟨Lf, k2⟩ t - z0) with hF2
  have hPan : ∀ k : Fin (d Lf), AnalyticAt ℝ (P ⟨Lf, k⟩) α := fun k =>
    hG.analyticAt_pre_of_lt han hd ⟨Lf, k⟩ (hLlt' k).le
      (fun a h1 h2 => lt_of_lt_of_le (hG.tau_lt hd a ⟨Lf, ks⟩ h1 h2 hLlt) le_rfl) hαω.le
  have hFan : AnalyticAt ℝ F α := analyticAt_const.mul ((hPan ks).sub analyticAt_const)
  have hF2an : AnalyticAt ℝ F2 α := by
    by_cases hwb : wb
    · simp only [hF2, hwb, ↓reduceIte]; exact analyticAt_const
    · simp only [hF2, hwb, ↓reduceIte]
      exact analyticAt_const.mul ((hPan k2).sub analyticAt_const)
  have hF0 : F α = 0 := by
    show s * (P ⟨Lf, ks⟩ α - z0) = 0
    rw [show P ⟨Lf, ks⟩ α = z0 from hG.zero ⟨Lf, ks⟩ hLpos hLlt, sub_self, mul_zero]
  have hFd : 0 < deriv F α := by
    simp only [hF]
    rw [deriv_const_mul_field, deriv_sub_const]
    exact hG.deriv_pos _ hLpos hLlt
  have hF2pos : ∀ t, α ≤ t → t ≤ ω → 0 < F2 t := by
    intro t ht htω
    by_cases hwb : wb
    · simp [hF2, hwb]
    · simp only [hF2, hwb, ↓reduceIte]
      exact hG.pos _ (hLpos' k2) (hLlt' k2) t (lt_of_lt_of_le (hk2α hwb) ht) htω
  obtain ⟨δ, hδ, hδω, hlev⟩ := exists_level hr0 hαω hFan hF2an hF0 hFd (hF2pos α le_rfl hαω.le)
  -- the zeros of the new neurons
  set c : LayeredVertex d → ℝ := fun v => α + ((v.2.val : ℝ) + 1) * δ / ((d Hf : ℝ) + 1)
    with hc
  have hcI : ∀ v : LayeredVertex d, v.1.val = H → c v ∈ Ioo α (α + δ) := by
    intro v hv
    obtain ⟨⟨vf, hlt⟩, j⟩ := v
    simp only at hv
    subst hv
    have hj : (j.val : ℝ) + 1 ≤ (d Hf : ℝ) := by exact_mod_cast j.isLt
    have hn : (0 : ℝ) < (d Hf : ℝ) + 1 := by positivity
    simp only [hc]
    constructor
    · have : 0 < ((j.val : ℝ) + 1) * δ / ((d Hf : ℝ) + 1) := by positivity
      linarith
    · have : ((j.val : ℝ) + 1) * δ / ((d Hf : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ hn]; nlinarith
      linarith
  set ρ : LayeredVertex d → ℝ := fun v => (F (c v) / F2 (c v)) ^ r with hρ
  set W : LayeredVertex d → LayeredVertex d → ℝ := fun a v =>
    (if a = ⟨Lf, ks⟩ then s / cs else 0) +
      (if wb then 0 else if a = ⟨Lf, k2⟩ then -(s / cs) * ρ v else 0) with hW
  set B : LayeredVertex d → ℝ := fun v => z0 - s * ρ v with hB
  set θ' := replaceLayer θ H W B with hθ'
  -- the new neurons along the line
  have hid : ∀ v : LayeredVertex d, v.1.val = H → ∀ t, α < t → t ≤ ω →
      s * ((layered d wb).pre σ θ' (x0 + t • e) v - z0) = F t ^ r - ρ v * F2 t ^ r := by
    intro v hv t ht htω
    obtain ⟨⟨vf, hlt⟩, j⟩ := v
    simp only at hv
    subst hv
    rw [pre_replaceLayer hd σ θ (by omega) W B _ Lf ⟨vf, hlt⟩ hLH rfl j]
    have hact : ∀ k : Fin (d Lf), 0 < s * (P ⟨Lf, k⟩ t - z0) →
        (layered d wb).act σ θ (x0 + t • e) ⟨Lf, k⟩ = cs * (s * (P ⟨Lf, k⟩ t - z0)) ^ r := by
      intro k hk
      rw [layered.act_layer_pos hd σ θ _ _ (hLpos' k)]
      exact (powerAbout_eventually_side hsc _ hk).eq_of_nhds
    have hFt : 0 < F t := hG.pos _ hLpos hLlt t ht htω
    have hterm : ∀ k : Fin (d Lf), W ⟨Lf, k⟩ ⟨⟨vf, hlt⟩, j⟩ *
        (layered d wb).act σ θ (x0 + t • e) ⟨Lf, k⟩
          = (if k = ks then s / cs * (cs * F t ^ r) else 0) +
            (if wb then 0 else if k = k2 then -(s / cs) * ρ ⟨⟨vf, hlt⟩, j⟩ *
              (layered d wb).act σ θ (x0 + t • e) ⟨Lf, k2⟩ else 0) := by
      intro k
      simp only [hW, sigma_mk_eq_iff]
      by_cases hk : k = ks
      · subst hk
        have hFk : s * (P ⟨Lf, k⟩ t - z0) = F t := rfl
        rw [hact k hFt, hFk]
        by_cases hwb : wb
        · simp [hwb]
        · simp [hwb, Ne.symm (hk2 hwb)]
      · by_cases hwb : wb
        · simp [hk, hwb]
        · by_cases hk' : k = k2
          · subst hk'; simp [hk, hwb]
          · simp [hk, hk', hwb]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ ks, if_pos (Finset.mem_univ _)]
    by_cases hwb : wb
    · simp only [hwb, ↓reduceIte, Finset.sum_const_zero, add_zero, hB, hF2, Real.one_rpow]
      field_simp
      linear_combination (F t ^ r - ρ ⟨⟨vf, hlt⟩, j⟩) * hss
    · obtain ⟨hz, -⟩ := hcase.resolve_left hwb
      have hk2t : 0 < s * (P ⟨Lf, k2⟩ t - z0) :=
        hG.pos _ (hLpos' k2) (hLlt' k2) t (lt_trans (hk2α hwb) ht) htω
      simp only [hwb, ↓reduceIte, Finset.sum_ite_eq' Finset.univ k2, Finset.mem_univ, hF2,
        hact k2 hk2t, add_zero, hz]
      field_simp
      simp only [hz, sub_zero] at *
      linear_combination (F t ^ r - ρ ⟨⟨vf, hlt⟩, j⟩ * (s * P ⟨Lf, k2⟩ t) ^ r) * hss
  refine ⟨θ', α + δ, _, hG.extend (θ' := θ') (ω' := α + δ)
    (fun x v hv => pre_replaceLayer_of_lt σ θ (by omega) W B x v hv) hδω
    (fun v h1 h2 => lt_of_le_of_lt (hbelow v h1 h2) (by linarith)) c (fun v hv => ?_)
    (fun a v h1 h2 h3 => ?_) (fun a v h1 h2 h3 => ?_)⟩
  · have hcv := hcI v hv
    have hcω : c v ≤ ω := by linarith [hcv.2]
    obtain ⟨hl0, hl1, hl2⟩ := hlev (c v) hcv
    refine ⟨hcv.2, ?_, ?_, fun t ht htω => ?_⟩
    · have := hid v hv (c v) hcv.1 hcω
      rw [hl0] at this
      linear_combination s * this - ((layered d wb).pre σ θ' (x0 + c v • e) v - z0) * hss
    · have heq : (fun t => s * ((layered d wb).pre σ θ' (x0 + t • e) v - z0))
          =ᶠ[𝓝 (c v)] fun t => F t ^ r - (F (c v) / F2 (c v)) ^ r * F2 t ^ r := by
        filter_upwards [Ioo_mem_nhds hcv.1 (lt_of_lt_of_le hcv.2 hδω)] with t ht
        exact hid v hv t ht.1 ht.2.le
      have := heq.deriv_eq
      rw [deriv_const_mul_field, deriv_sub_const] at this
      rw [this]
      exact hl1
    · rw [hid v hv t (lt_trans hcv.1 ht) (le_trans htω hδω)]
      exact hl2 t ⟨ht, htω⟩
  · exact lt_of_le_of_lt (hbelow a h1 (by omega)) (hcI v h3).1
  · intro heq
    have h' : (a.2.val : ℝ) = v.2.val := by
      simp only [hc] at heq
      have hn : (0 : ℝ) < (d Hf : ℝ) + 1 := by positivity
      have : ((a.2.val : ℝ) + 1) * δ = ((v.2.val : ℝ) + 1) * δ := by
        have := heq
        field_simp at this
        linarith
      have := mul_right_cancel₀ hδ.ne' this
      linarith
    exact h3 (layeredVertex_eq_of_val h1 (by exact_mod_cast h'))

end Power

end ConservationLaws
