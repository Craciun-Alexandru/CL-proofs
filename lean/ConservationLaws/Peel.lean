/-
**Lemma `app-lem:peel` (Peeling)** (sections/appendix/g-other.tex): on a layered network, the
kernel `N(θ)` is spanned by the vectors `ζ_{ℓ,k}(θ)` as soon as the "Step ℓ" implications hold
along a set of lines, the functions `p u^ℓ_k + q` do not vanish identically, and the points of
the lines span the input space affinely (with biases) or linearly (without biases).

Formalization. A *variation* `ξ` acts on the pre-activations by
`dpre σ θ x ξ v = d/dθ (u_v)(θ)[ξ]` (the paper's `\dot u^ℓ_k`). The lines `x(t) = x_0 + t ξ` and
their intervals `I_ℓ` are abstracted to a family of input sets `S l ℓ` (one family per line `l`,
`S l ℓ = {x(t) : t ∈ I_ℓ}` in the paper); nothing in the proof uses that they are lines. The
hypotheses of the lemma are bundled in `layered.PeelHyp`; the hypothesis (i) is required for
*some* line only, and the cleared form `Ẇ[j,k](p u_k + q) + r W[j,k] \dot u_k` of
`(p u_k + q) Φ_{j,k}` is used in Step `ℓ`, as in the paper.

* `Graph.dpre`, `Graph.dpre_zeta_of_below`, `Graph.dpre_eq_of_parents_input`.
* `layered.PeelHyp`, `layered.peel_step` (the inductive step), `layered.kernel_eq_span_zeta`
  (the lemma).
-/
import ConservationLaws.PeelLocal
import ConservationLaws.Layered

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- **The variation of a pre-activation** (`\dot u` in `app-eq:var`): the derivative of
`θ ↦ u_v(θ, x)` at `θ` in the direction `ξ`. -/
noncomputable def dpre (G : Graph V) (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (ξ : G.Param)
    (v : V) : ℝ :=
  fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ ξ

theorem dpre_sub (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (ξ η : G.Param) (v : V) :
    G.dpre σ θ x (ξ - η) v = G.dpre σ θ x ξ v - G.dpre σ θ x η v :=
  map_sub _ _ _

theorem dpre_sum_smul {ι : Type*} (s : Finset ι) (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ)
    (c : ι → ℝ) (η : ι → G.Param) (v : V) :
    G.dpre σ θ x (∑ i ∈ s, c i • η i) v = ∑ i ∈ s, c i * G.dpre σ θ x (η i) v := by
  simp only [dpre, map_sum, map_smul, smul_eq_mul]

/-- The variation along `ζ_w(θ)`, under the local kink assumption of
`hasDerivAt_pre_line_of_below`: `\dot u_t = p u_w + q` if `t = w` and `0` otherwise. -/
theorem dpre_zeta_of_below {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {w : V} (hw : ∃ a, G.adj a w)
    (hbias : G.biased w ∨ q = 0) {θ : G.Param} {x : G.Input → ℝ}
    (Q : V → Prop) (hQ : ∀ a t, G.adj a t → Q t → Q a)
    (hx : ∀ a, G.IsHidden a → Q a → G.pre σ θ x a ∉ K) (t : V) (ht : ∀ a, G.adj a t → Q a) :
    G.dpre σ θ x (zeta p q r w θ) t = if t = w then p * G.pre σ θ x w + q else 0 := by
  unfold dpre
  rw [← inner_gradient_eq_fderiv]
  exact inner_gradient_eq_of_hasDerivAt_line (differentiableAt_pre_of_below hK Q hQ hx t ht)
    (hasDerivAt_pre_line_of_below hσ hK hw hbias Q hQ hx t ht)

/-- The variation of a pre-activation all of whose antecedents are inputs (`\dot u^1 =
\dot W_1 x + \dot b_1` in `app-eq:var`). -/
theorem dpre_eq_of_parents_input (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (ξ : G.Param)
    (v : V) (hv : ∀ a, G.adj a v → G.IsInput a) :
    G.dpre σ θ x ξ v
      = ∑ a, (if G.adj a v then weight ξ a v * G.act σ θ x a else 0) + bias ξ v := by
  let L : G.Param →L[ℝ] ℝ :=
    ∑ a, (if G.adj a v then G.act σ θ x a • weightL a v else 0) + biasL v
  have hL : ∀ θ', L θ'
      = ∑ a, (if G.adj a v then weight θ' a v * G.act σ θ x a else 0) + bias θ' v := by
    intro θ'
    have hterm : ∀ a, (if G.adj a v then G.act σ θ x a • weightL a v
        else (0 : G.Param →L[ℝ] ℝ)) θ' = if G.adj a v then weight θ' a v * G.act σ θ x a else 0 := by
      intro a
      split_ifs <;> simp [mul_comm]
    simp [L, hterm]
  have hfun : (fun θ' : G.Param => G.pre σ θ' x v) = L := by
    funext θ'
    rw [hL, pre_eq_sum_ite]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte, act_of_isInput σ _ x (hv a h)]
    · simp only [h, ↓reduceIte]
  unfold dpre
  rw [hfun, ContinuousLinearMap.fderiv, hL]

theorem weight_sum_smul_zeta (p q r : ℝ) (θ : G.Param) (s : V → ℝ) (a t : V) :
    weight (∑ w, s w • zeta p q r w θ) a t = s t * (p * weight θ a t) - s a * (r * weight θ a t) := by
  rw [← weightL_apply]
  simp only [map_sum, map_smul, weightL_apply, weight_zeta, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

theorem bias_sum_smul_zeta (p q r : ℝ) (θ : G.Param) (s : V → ℝ) (t : V) :
    bias (∑ w, s w • zeta p q r w θ) t
      = s t * (if G.biased t then p * bias θ t + q else 0) := by
  rw [← biasL_apply]
  simp only [map_sum, map_smul, biasL_apply, bias_zeta, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end Graph

universe u

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

local notation "𝓖" => layered d wb

/-- **The hypotheses of Lemma `app-lem:peel`** for a layered network `layered d wb` with
activation `σ`, property (H) with `(p, q, r)`, kink set `K`, parameter `θ`, and input sets
`S l ℓ` (`l` a line, `S l ℓ = {x(t) : t ∈ I_ℓ}`).
* `col`: all columns of `W_2, …, W_h` are nonzero;
* `kink`: on `S l ℓ` all hidden layers strictly below `ℓ` avoid kinks;
* `nonvan` (i): `p u^ℓ_k + q` does not vanish identically on `S l ℓ` (for some line `l`);
* `step` (ii): Step `ℓ` for `1 ≤ ℓ ≤ h - 1`, in the cleared form;
* `span` (iii): the points of `S l 1` lie in no affine (with biases), respectively linear
  (without biases), hyperplane. -/
structure PeelHyp (σ : ℝ → ℝ) (p q r : ℝ) (K : Set ℝ) (θ : (𝓖).Param) {L : Type u}
    (S : L → ℕ → Set ((𝓖).Input → ℝ)) : Prop where
  col : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
    ∃ t, (𝓖).adj v t ∧ Graph.weight θ v t ≠ 0
  kink : ∀ l ℓ, ∀ x ∈ S l ℓ, ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val < ℓ →
    (𝓖).pre σ θ x a ∉ K
  nonvan : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
    ∃ l, ∃ x ∈ S l v.1.val, p * (𝓖).pre σ θ x v + q ≠ 0
  step : ∀ ℓ, 0 < ℓ → ℓ < h → ∀ (ξ : (𝓖).Param) (l : L),
    (∀ x ∈ S l (ℓ + 1), ∀ v : LayeredVertex d, v.1.val = ℓ + 1 → (𝓖).dpre σ θ x ξ v = 0) →
    (∀ v : LayeredVertex d, v.1.val = ℓ + 1 → Graph.bias ξ v = 0) ∧
    ∀ x ∈ S l ℓ, ∀ a t : LayeredVertex d, a.1.val = ℓ → t.1.val = ℓ + 1 →
      Graph.weight ξ a t * (p * (𝓖).pre σ θ x a + q)
        + r * Graph.weight θ a t * (𝓖).dpre σ θ x ξ a = 0
  span : ∀ (c : (𝓖).Input → ℝ) (c0 : ℝ), (wb ∨ c0 = 0) →
    (∀ l, ∀ x ∈ S l 1, ∑ i, c i * x i + c0 = 0) → (∀ i, c i = 0) ∧ c0 = 0

/-- The span of the vectors `ζ_v(θ)`, `v` hidden. -/
noncomputable def zetaSpan (p q r : ℝ) (θ : (𝓖).Param) : Submodule ℝ (𝓖).Param :=
  Submodule.span ℝ {ξ | ∃ v, (𝓖).IsHidden v ∧ ξ = Graph.zeta p q r v θ}

/-- The inductive statement `app-eq:peel-ind` for the layer `n`. -/
def PeelInd (σ : ℝ → ℝ) (θ : (𝓖).Param) {L : Type u} (S : L → ℕ → Set ((𝓖).Input → ℝ))
    (n : ℕ) (ξ : (𝓖).Param) : Prop :=
  (∀ a t : LayeredVertex d, n < t.1.val → Graph.weight ξ a t = 0) ∧
  (∀ t : LayeredVertex d, n < t.1.val → Graph.bias ξ t = 0) ∧
  ∀ l, ∀ x ∈ S l n, ∀ v : LayeredVertex d, v.1.val = n → (𝓖).dpre σ θ x ξ v = 0

variable {σ : ℝ → ℝ} {p q r : ℝ} {K : Set ℝ} {θ : (layered d wb).Param} {L : Type u}
  {S : L → ℕ → Set ((layered d wb).Input → ℝ)}

/-- **The inductive step of the proof of `app-lem:peel`**: from `ξ` satisfying
`app-eq:peel-ind` for `n + 1`, subtracting `∑_k s_k ζ_{n,k}(θ)` gives `app-eq:peel-ind` for
`n`. -/
theorem peel_step (hd : ∀ ℓ, 0 < d ℓ) (hσ : PropertyH σ p q r)
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hbias : wb ∨ q = 0)
    (H : PeelHyp σ p q r K θ S) {n : ℕ} (hn1 : 0 < n) (hnh : n < h) {ξ : (𝓖).Param}
    (hξ : PeelInd σ θ S (n + 1) ξ) :
    ∃ ξ', ξ - ξ' ∈ zetaSpan p q r θ ∧ PeelInd σ θ S n ξ' := by
  obtain ⟨hw, hb, hu⟩ := hξ
  have hr := hσ.r_ne
  have hstep := fun l => H.step n hn1 hnh ξ l (hu l)
  -- the chosen nonzero entry of each column
  let T : LayeredVertex d → LayeredVertex d := fun v =>
    if hv : 0 < v.1.val ∧ v.1.val < h then (H.col v hv.1 hv.2).choose else v
  have hT : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
      (𝓖).adj v (T v) ∧ Graph.weight θ v (T v) ≠ 0 := by
    intro v h1 h2
    simp only [T, dif_pos (And.intro h1 h2)]
    exact (H.col v h1 h2).choose_spec
  let s : LayeredVertex d → ℝ := fun v =>
    if v.1.val = n then -(Graph.weight ξ v (T v)) / (r * Graph.weight θ v (T v)) else 0
  have hs0 : ∀ v : LayeredVertex d, v.1.val ≠ n → s v = 0 := fun v hv => by
    simp only [s, hv, ↓reduceIte]
  -- `\dot u^n_k = s_k (p u^n_k + q)` on every line
  have hrel : ∀ l, ∀ x ∈ S l n, ∀ v : LayeredVertex d, v.1.val = n →
      (𝓖).dpre σ θ x ξ v = s v * (p * (𝓖).pre σ θ x v + q) := by
    intro l x hx v hv
    obtain ⟨hadj, hW⟩ := hT v (by omega) (by omega)
    have hTv : (T v).1.val = n + 1 := by have := (adj_iff (withBias := wb)).mp hadj; omega
    have e := (hstep l).2 x hx v (T v) hv hTv
    simp only [s, hv, ↓reduceIte]
    field_simp
    linear_combination e
  -- the columns: `Ẇ[:, k] = -r s_k W[:, k]`
  have hcol : ∀ a t : LayeredVertex d, a.1.val = n →
      Graph.weight ξ a t + s a * (r * Graph.weight θ a t) = 0 := by
    intro a t ha
    by_cases hat : (𝓖).adj a t
    · have hta : t.1.val = n + 1 := by have := (adj_iff (withBias := wb)).mp hat; omega
      obtain ⟨l, x, hx, hne⟩ := H.nonvan a (by omega) (by omega)
      rw [ha] at hx
      have e := (hstep l).2 x hx a t ha hta
      rw [hrel l x hx a ha] at e
      have : (Graph.weight ξ a t + s a * (r * Graph.weight θ a t))
          * (p * (𝓖).pre σ θ x a + q) = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_right hne
    · simp only [Graph.weight_of_not_adj _ hat, mul_zero, add_zero]
  -- a neuron of the layer `n`, and a line on which the Step hypothesis is used for the biases
  obtain ⟨l0, -⟩ : ∃ l0 : L, True := by
    obtain ⟨l, -⟩ := H.nonvan ⟨⟨n, by omega⟩, ⟨0, hd _⟩⟩ (by simpa using hn1) (by simpa using hnh)
    exact ⟨l, trivial⟩
  refine ⟨ξ - ∑ v, s v • Graph.zeta p q r v θ, ?_, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel]
    refine Submodule.sum_mem _ fun v _ => ?_
    by_cases hv : v.1.val = n
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, ?_, rfl⟩)
      exact (isHidden_iff hd v).mpr ⟨by omega, by omega⟩
    · rw [hs0 v hv, zero_smul]
      exact Submodule.zero_mem _
  · intro a t ht
    rw [← Graph.weightL_apply, map_sub, Graph.weightL_apply, Graph.weightL_apply,
      Graph.weight_sum_smul_zeta, hs0 t (by omega), zero_mul, zero_sub, sub_neg_eq_add]
    by_cases ha : a.1.val = n
    · exact hcol a t ha
    · rw [hs0 a ha, zero_mul, add_zero]
      by_cases ht' : n + 1 < t.1.val
      · exact hw a t ht'
      · refine Graph.weight_of_not_adj _ fun hat => ha ?_
        have := (adj_iff (withBias := wb)).mp hat
        omega
  · intro t ht
    rw [← Graph.biasL_apply, map_sub, Graph.biasL_apply, Graph.biasL_apply,
      Graph.bias_sum_smul_zeta, hs0 t (by omega), zero_mul, sub_zero]
    by_cases ht' : n + 1 < t.1.val
    · exact hb t ht'
    · exact (hstep l0).1 t (by omega)
  · intro l x hx v hv
    rw [Graph.dpre_sub, Graph.dpre_sum_smul, hrel l x hx v hv]
    have hterm : ∀ w : LayeredVertex d, s w * (𝓖).dpre σ θ x (Graph.zeta p q r w θ) v
        = if v = w then s v * (p * (𝓖).pre σ θ x v + q) else 0 := by
      intro w
      by_cases hw' : w.1.val = n
      · have hpar : ∃ a, (𝓖).adj a w :=
          ⟨⟨⟨n - 1, by omega⟩, ⟨0, hd _⟩⟩, by show n - 1 + 1 = w.1.val; omega⟩
        have hbw : (𝓖).biased w ∨ q = 0 := by
          rcases hbias with hwb | hq
          · exact Or.inl ⟨hwb, hpar⟩
          · exact Or.inr hq
        rw [Graph.dpre_zeta_of_below hσ hK hpar hbw (fun a : LayeredVertex d => a.1.val < n)
          (fun a t hat hQ => by have := (adj_iff (withBias := wb)).mp hat; omega)
          (fun a ha hQ => H.kink l n x hx a ((isHidden_iff hd a).mp ha).1 hQ) v
          (fun a hav => by have := (adj_iff (withBias := wb)).mp hav; omega)]
        by_cases hvw : v = w
        · subst hvw; simp
        · simp [hvw]
      · have hvw : v ≠ w := fun e => hw' (e ▸ hv)
        rw [hs0 w hw', zero_mul, if_neg hvw]
    rw [Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      sub_self]

/-- **Lemma `app-lem:peel` (Peeling).** Let `σ` have property (H) with `(p, q, r)`, and consider
the layered network `layered d wb` with biases (`wb`), or without biases and `q = 0`. Under the
hypotheses `PeelHyp` (all columns of `W_2, …, W_h` nonzero; (i), (ii) Step `ℓ`, (iii) along the
input sets `S l ℓ`), `N(θ) = span{ζ_{ℓ,k}(θ) : 1 ≤ ℓ ≤ h - 1, k}`. -/
theorem kernel_eq_span_zeta (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (hσ : PropertyH σ p q r)
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hbias : wb ∨ q = 0)
    (H : PeelHyp σ p q r K θ S) :
    ((𝓖).family σ K).kernel θ = zetaSpan p q r θ := by
  apply le_antisymm
  · intro ξ hξ
    -- the induction, downwards from `n = h`
    have key : ∀ m, m + 1 ≤ h → ∃ ξ', ξ - ξ' ∈ zetaSpan p q r θ ∧ PeelInd σ θ S (h - m) ξ' := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨ξ, by rw [sub_self]; exact Submodule.zero_mem _, ?_, ?_, ?_⟩
        · intro a t ht; have := t.1.isLt; omega
        · intro t ht; have := t.1.isLt; omega
        · intro l x hx v hv
          have hadm : x ∈ (𝓖).admissible σ K θ := fun a ha =>
            H.kink l (h - 0) x hx a ((isHidden_iff hd a).mp ha).1
              (by have := ((isHidden_iff hd a).mp ha).2; omega)
          have := ((Family.mem_kernel_iff_fderiv _).mp hξ) x hadm
            ⟨v, (isOutput_iff hd hh v).mpr (by omega)⟩
          exact this
      | succ m ih =>
        intro hm
        obtain ⟨ξ1, h1, hind⟩ := ih (by omega)
        have hn : h - m = h - (m + 1) + 1 := by omega
        rw [hn] at hind
        obtain ⟨ξ2, h2, hind2⟩ :=
          peel_step hd hσ hK hbias H (n := h - (m + 1)) (by omega) (by omega) hind
        refine ⟨ξ2, ?_, hind2⟩
        have : ξ - ξ2 = (ξ - ξ1) + (ξ1 - ξ2) := by abel
        rw [this]
        exact Submodule.add_mem _ h1 h2
    obtain ⟨ξ', hmem, hw, hb, hu⟩ := key (h - 1) (by omega)
    have h1 : h - (h - 1) = 1 := by omega
    rw [h1] at hw hb hu
    -- the first layer: `\dot W_1 x + \dot b_1 = 0` on `S l 1` forces `\dot W_1 = 0`, `\dot b_1 = 0`
    have hlay1 : ∀ t : LayeredVertex d, t.1.val = 1 →
        (∀ a, Graph.weight ξ' a t = 0) ∧ Graph.bias ξ' t = 0 := by
      intro t ht
      have hpar : ∀ a, (𝓖).adj a t → (𝓖).IsInput a := fun a hat =>
        (isInput_iff hd a).mpr (by have := (adj_iff (withBias := wb)).mp hat; omega)
      have hc0 : wb ∨ Graph.bias ξ' t = 0 := by
        by_cases hwb : wb
        · exact Or.inl hwb
        · exact Or.inr (Graph.bias_of_not_biased _ fun hbt => hwb hbt.1)
      obtain ⟨hc, hc0'⟩ := H.span (fun i => Graph.weight ξ' i.1 t) (Graph.bias ξ' t) hc0
        (fun l x hx => by
          have e := hu l x hx t ht
          rw [Graph.dpre_eq_of_parents_input σ θ x ξ' t hpar,
            ← Fintype.sum_subtype_add_sum_subtype (𝓖).IsInput] at e
          have hz : ∑ a : {a // ¬ (𝓖).IsInput a},
              (if (𝓖).adj a.1 t then Graph.weight ξ' a.1 t * (𝓖).act σ θ x a.1 else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by
              rw [if_neg fun hat => a.2 (hpar _ hat)]
          rw [hz, add_zero] at e
          rw [← e]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hat : (𝓖).adj i.1 t
          · rw [if_pos hat, Graph.act_of_isInput σ θ x i.2]
          · rw [if_neg hat, Graph.weight_of_not_adj _ hat, zero_mul])
      refine ⟨fun a => ?_, hc0'⟩
      by_cases hat : (𝓖).adj a t
      · exact hc ⟨a, hpar a hat⟩
      · exact Graph.weight_of_not_adj _ hat
    have hzero : ξ' = 0 := by
      refine Graph.ext_weight_bias (fun a t => ?_) (fun t => ?_)
      · rw [show Graph.weight (0 : (𝓖).Param) a t = 0 by
          rw [← Graph.weightL_apply, map_zero]]
        by_cases ht : 1 < t.1.val
        · exact hw a t ht
        · by_cases ht1 : t.1.val = 1
          · exact (hlay1 t ht1).1 a
          · exact Graph.weight_of_not_adj _ fun hat => by
              have := (adj_iff (withBias := wb)).mp hat; omega
      · rw [show Graph.bias (0 : (𝓖).Param) t = 0 by
          rw [← Graph.biasL_apply, map_zero]]
        by_cases ht : 1 < t.1.val
        · exact hb t ht
        · by_cases ht1 : t.1.val = 1
          · exact (hlay1 t ht1).2
          · exact Graph.bias_of_not_biased _ fun hbt => by
              obtain ⟨a, ha⟩ := hbt.2; omega
    rw [hzero, sub_zero] at hmem
    exact hmem
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    have hbv : (𝓖).biased v ∨ q = 0 := by
      rcases hbias with hwb | hq
      · exact Or.inl ⟨hwb, hv.1⟩
      · exact Or.inr hq
    exact Graph.zeta_mem_kernel hσ hK hv hbv θ

end layered

end ConservationLaws
