/-
**Definition `app-def:good`** (sections/appendix/g-other.tex, "Powers of non-integer degree"):
good tuples `(θ, x₀, ξ, ω)` for the layered network `layered d wb`, and the intervals
`I_m = (α_{m-1}, ω)`.

Formalization.
* The activation `σ` is arbitrary here; the lemmas assume what is needed: on the active side
  `s (z - z₀) > 0` (`s = ±1`) it equals `c_s (s (z - z₀))^r` near every point, and it is
  analytic off `z₀`. The paper assumes `c₊ ≠ 0` and works on the side `z > z₀`, after the
  reflection `z ↦ 2z₀ - z`; the sign `s` replaces that reflection.
* The direction of the line is `e` (the paper's `ξ`).
* The largest zeros `τ^m_k` are given as a function `τ` on the vertices; the conditions say that
  `τ v` is a zero of `s (u_v - z₀)` with positive derivative, after which `s (u_v - z₀)` stays
  positive up to `ω`, that the zeros of one layer lie after those of the layer below, and that
  they are pairwise distinct within a layer. Then `τ v` is the largest zero in
  `(α_{m-1}, ω)`, and `α_m = max_k τ^m_k`; the maximum is never formed: `t > α_m` is written
  `∀ k, τ^m_k < t` (`Ival`).
-/
import ConservationLaws.Power.LineAnalytic
import ConservationLaws.Power.BranchStep
import ConservationLaws.Peel

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Power

open scoped Topology Classical
open Finset Set Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

local notation "𝓖" => layered d wb

/-- **Good tuples up to the level `H - 1`** (Definition `app-def:good`), on the side `s` of the
kink `z₀`: the zeros `τ v` of the hidden neurons `v` of the layers `1, …, H - 1` along the line
`x₀ + t e` (see the module docstring). `IsGood` is the case `H = h`. -/
structure IsGoodUpTo (H : ℕ) (σ : ℝ → ℝ) (z0 s : ℝ) (θ : (𝓖).Param) (x0 e : (𝓖).Input → ℝ)
    (ω : ℝ) (τ : LayeredVertex d → ℝ) : Prop where
  lt_omega : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < H → τ v < ω
  zero : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < H →
    (𝓖).pre σ θ (x0 + τ v • e) v = z0
  deriv_pos : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < H →
    0 < s * deriv (fun t => (𝓖).pre σ θ (x0 + t • e) v) (τ v)
  pos : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < H → ∀ t, τ v < t → t ≤ ω →
    0 < s * ((𝓖).pre σ θ (x0 + t • e) v - z0)
  mono : ∀ a v : LayeredVertex d, 0 < a.1.val → a.1.val + 1 = v.1.val → v.1.val < H →
    τ a < τ v
  inj : ∀ a v : LayeredVertex d, a.1 = v.1 → 0 < a.1.val → a.1.val < H → a ≠ v → τ a ≠ τ v

/-- **Good tuples** (Definition `app-def:good`): all levels `1, …, h - 1` are good. -/
abbrev IsGood (σ : ℝ → ℝ) (z0 s : ℝ) (θ : (𝓖).Param) (x0 e : (𝓖).Input → ℝ) (ω : ℝ)
    (τ : LayeredVertex d → ℝ) : Prop :=
  IsGoodUpTo h σ z0 s θ x0 e ω τ

/-- The interval `I_m = (α_{m-1}, ω)`: the `t < ω` after all zeros of the layer `m - 1`
(`I_1 = (-∞, ω)`). -/
def Ival (τ : LayeredVertex d → ℝ) (ω : ℝ) (m : ℕ) : Set ℝ :=
  {t | t < ω ∧ ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val + 1 = m → τ a < t}

section Ival

variable {τ : LayeredVertex d → ℝ} {ω : ℝ}

theorem isOpen_Ival (m : ℕ) : IsOpen (Ival τ ω m) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have h1 : ∀ᶠ t' in 𝓝 t, t' < ω := Iio_mem_nhds ht.1
  have h2 : ∀ᶠ t' in 𝓝 t, ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val + 1 = m → τ a < t' := by
    refine Filter.eventually_all.mpr fun a => ?_
    by_cases ha : 0 < a.1.val ∧ a.1.val + 1 = m
    · filter_upwards [Ioi_mem_nhds (ht.2 a ha.1 ha.2)] with t' ht' using fun _ _ => ht'
    · exact Filter.Eventually.of_forall fun t' h1 h2 => absurd ⟨h1, h2⟩ ha
  exact h1.and h2

theorem ordConnected_Ival (m : ℕ) : (Ival τ ω m).OrdConnected := by
  refine ⟨fun x hx y hy t ht => ⟨lt_of_le_of_lt ht.2 hy.1, fun a h1 h2 => ?_⟩⟩
  exact lt_of_lt_of_le (hx.2 a h1 h2) ht.1

theorem isPreconnected_Ival (m : ℕ) : IsPreconnected (Ival τ ω m) :=
  (ordConnected_Ival m).isPreconnected

variable {σ : ℝ → ℝ} {z0 s : ℝ} {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ}

/-- On `I_m`, every hidden neuron below `m` has switched on. -/
theorem IsGood.lt_of_mem_Ival (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGood σ z0 s θ x0 e ω τ) {m : ℕ}
    (hm : m ≤ h) {t : ℝ} (ht : t ∈ Ival τ ω m) :
    ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val < m → τ a < t := by
  -- induction on the distance `m - 1 - a`
  suffices H : ∀ n, ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val + 1 + n = m → τ a < t by
    intro a h1 h2
    exact H (m - 1 - a.1.val) a h1 (by omega)
  intro n
  induction n with
  | zero => intro a h1 h2; exact ht.2 a h1 (by omega)
  | succ n ih =>
    intro a h1 h2
    let b : LayeredVertex d := ⟨⟨a.1.val + 1, by omega⟩, ⟨0, hd _⟩⟩
    have hab : τ a < τ b := hG.mono a b h1 rfl (by simp [b]; omega)
    exact lt_trans hab (ih b (by simp [b]) (by simp [b]; omega))

/-- On `I_m`, every hidden neuron below `m` is active. -/
theorem IsGood.pos_of_mem_Ival (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGood σ z0 s θ x0 e ω τ) {m : ℕ}
    (hm : m ≤ h) {t : ℝ} (ht : t ∈ Ival τ ω m) (a : LayeredVertex d) (h1 : 0 < a.1.val)
    (h2 : a.1.val < m) : 0 < s * ((𝓖).pre σ θ (x0 + t • e) a - z0) :=
  hG.pos a h1 (by omega) t (hG.lt_of_mem_Ival hd hm ht a h1 h2) ht.1.le

/-- On `I_m`, the hidden layers below `m` avoid the kink. -/
theorem IsGood.kink_of_mem_Ival (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGood σ z0 s θ x0 e ω τ) {m : ℕ}
    (hm : m ≤ h) {t : ℝ} (ht : t ∈ Ival τ ω m) :
    ∀ a : LayeredVertex d, (𝓖).IsHidden a → a.1.val < m →
      (𝓖).pre σ θ (x0 + t • e) a ∉ ({z0} : Set ℝ) := by
  intro a ha ham hz
  have := hG.pos_of_mem_Ival hd hm ht a ((layered.isHidden_iff hd a).mp ha).1 ham
  rw [Set.mem_singleton_iff.mp hz, sub_self, mul_zero] at this
  exact lt_irrefl _ this

theorem IsGood.Ival_succ_subset (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGood σ z0 s θ x0 e ω τ) {m : ℕ}
    (hm : m < h) : Ival τ ω (m + 1) ⊆ Ival τ ω m := fun t ht =>
  ⟨ht.1, fun a h1 h2 => hG.lt_of_mem_Ival hd (by omega) ht a h1 (by omega)⟩

/-- A hidden neuron of the layer `m` switches on inside `I_m`. -/
theorem IsGood.tau_mem_Ival (hG : IsGood σ z0 s θ x0 e ω τ)
    (v : LayeredVertex d) (h2 : v.1.val < h) {t : ℝ} (ht : τ v ≤ t)
    (htω : t < ω) : t ∈ Ival τ ω v.1.val :=
  ⟨htω, fun a ha1 ha2 => lt_of_lt_of_le (hG.mono a v ha1 ha2 h2) ht⟩

/-- `I_m` is not empty. -/
theorem IsGood.exists_mem_Ival (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGood σ z0 s θ x0 e ω τ) {m : ℕ}
    (hm1 : 0 < m) (hm : m ≤ h) : ∃ t, t ∈ Ival τ ω m := by
  by_cases hm2 : m = 1
  · exact ⟨ω - 1, by linarith, fun a h1 h2 => by omega⟩
  · let mf : Fin (h + 1) := ⟨m - 1, by omega⟩
    have hne : (Finset.univ : Finset (Fin (d mf))).Nonempty := ⟨⟨0, hd _⟩, Finset.mem_univ _⟩
    set M := Finset.univ.sup' hne fun k => τ ⟨mf, k⟩ with hM
    have hMω : M < ω := by
      rw [hM, Finset.sup'_lt_iff]
      intro k _
      exact hG.lt_omega _ (by simp [mf]; omega) (by simp [mf]; omega)
    refine ⟨(M + ω) / 2, by linarith, fun a h1 h2 => ?_⟩
    obtain ⟨ℓ, k⟩ := a
    have hℓ : ℓ = mf := Fin.ext (by simp [mf] at h2 ⊢; omega)
    subst hℓ
    have : τ ⟨mf, k⟩ ≤ M := Finset.le_sup' (fun k => τ ⟨mf, k⟩) (Finset.mem_univ k)
    linarith

end Ival

/-! ### Analyticity on `I_m` -/

section Analytic

variable {σ : ℝ → ℝ} {z0 s : ℝ} {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ} {ω : ℝ}
  {τ : LayeredVertex d → ℝ}

theorem IsGood.analyticAt_pre (hd : ∀ ℓ, 0 < d ℓ)
    (han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z) (hG : IsGood σ z0 s θ x0 e ω τ)
    {m : ℕ} (hm : m ≤ h) {t : ℝ} (ht : t ∈ Ival τ ω m) (v : LayeredVertex d)
    (hv : v.1.val ≤ m) : AnalyticAt ℝ (fun t => (𝓖).pre σ θ (x0 + t • e) v) t :=
  Graph.analyticAt_pre_line han (fun a : LayeredVertex d => a.1.val < m)
    (fun a b hab hb => by have := (layered.adj_iff (withBias := wb)).mp hab; omega)
    (fun a ha hQ => hG.kink_of_mem_Ival hd hm ht a ha hQ) v
    (fun a hav => by have := (layered.adj_iff (withBias := wb)).mp hav; omega)

theorem IsGood.analyticAt_dpre (hd : ∀ ℓ, 0 < d ℓ)
    (han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z) (hG : IsGood σ z0 s θ x0 e ω τ)
    {m : ℕ} (hm : m ≤ h) {t : ℝ} (ht : t ∈ Ival τ ω m) (ξ : (𝓖).Param) (v : LayeredVertex d)
    (hv : v.1.val ≤ m) : AnalyticAt ℝ (fun t => (𝓖).dpre σ θ (x0 + t • e) ξ v) t :=
  Graph.analyticAt_dpre_line han ξ (fun a : LayeredVertex d => a.1.val < m)
    (fun a b hab hb => by have := (layered.adj_iff (withBias := wb)).mp hab; omega)
    (fun a ha hQ => hG.kink_of_mem_Ival hd hm ht a ha hQ) v
    (fun a hav => by have := (layered.adj_iff (withBias := wb)).mp hav; omega)

end Analytic

/-- A sum over the antecedents of a vertex of the layer `m + 1` is a sum over the layer `m`. -/
theorem sum_adj_layer (w : LayeredVertex d) (mf : Fin (h + 1)) (hw : mf.val + 1 = w.1.val)
    (f : LayeredVertex d → ℝ) :
    ∑ a, (if (𝓖).adj a w then f a else 0) = ∑ k : Fin (d mf), f ⟨mf, k⟩ := by
  rw [Fintype.sum_sigma]
  refine (Finset.sum_eq_single mf (fun m' _ hm => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hadj
    have : m'.val + 1 = w.1.val := hadj
    exact hm (Fin.ext (by omega))
  · rw [if_pos (show (𝓖).adj ⟨mf, k⟩ w from hw)]

end Power

end ConservationLaws
