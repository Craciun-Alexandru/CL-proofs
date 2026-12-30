/-
The network `(1, d_1, …, d_{h+1})` as the tail network `(d_1, …, d_{h+1})` applied to the first
hidden layer: `f_θ(x) = G(σ(x w + b); ϑ)` (blueprint `polynomial`, §2 and §8, file 5).

No equivalence of parameter spaces is used: the tail parameter is the restriction
`ϑ = restrB ι θ` along the embedding `ι` of the tail graph (layer `ℓ` of the tail is layer
`ℓ + 1` of the network), and the forward and backward passes of the network at the layers
`≥ 1` are those of the tail at the input `A = σ(x w + b)` (`act_ι`, `pre_ι`, `back_ι`).
-/
import ConservationLaws.ScalarReduction
import ConservationLaws.Poly.PolyLine

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ConservationLaws

namespace PolySplit

open Graph Graph.Bi Finset
open scoped Classical

variable {h : ℕ}

/-- The widths of the tail network. -/
def dt (d : Fin (h + 2) → ℕ) : Fin (h + 1) → ℕ := fun ℓ => d ℓ.succ

/-- The embedding of the tail graph: layer `ℓ` of the tail is layer `ℓ + 1`. -/
def ι (d : Fin (h + 2) → ℕ) : LayeredVertex (dt d) → LayeredVertex d := fun v => ⟨v.1.succ, v.2⟩

theorem vx_ext {m : ℕ} {e : Fin (m + 1) → ℕ} {v w : LayeredVertex e} (h1 : v.1 = w.1)
    (h2 : v.2.val = w.2.val) : v = w := by
  obtain ⟨ℓ, k⟩ := v
  obtain ⟨ℓ', k'⟩ := w
  simp only at h1
  subst h1
  simp only at h2
  rw [Fin.ext h2]

variable {d : Fin (h + 2) → ℕ} {wb : Prop}

theorem ι_injective : Function.Injective (ι d) := by
  intro a b e
  have h1 : a.1.succ = b.1.succ := congrArg Sigma.fst e
  have h2 : (ι d a).2.val = (ι d b).2.val := by rw [e]
  exact vx_ext (Fin.succ_injective _ h1) h2

theorem hadj (a v : LayeredVertex (dt d)) :
    (layered (dt d) wb).adj a v ↔ (layered d wb).adj (ι d a) (ι d v) := by
  simp only [layered.adj_iff, ι, Fin.val_succ]
  omega

theorem mem_range_ι {v : LayeredVertex d} : v ∈ Set.range (ι d) ↔ v.1 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact Fin.succ_ne_zero _
  · obtain ⟨ℓ, k⟩ := v
    intro hℓ
    induction ℓ using Fin.cases with
    | zero => exact absurd rfl hℓ
    | succ ℓ' => exact ⟨⟨ℓ', k⟩, rfl⟩

theorem dt_pos (hd : ∀ ℓ, 0 < d ℓ) (ℓ : Fin (h + 1)) : 0 < dt d ℓ := hd _

/-- The tail input made of the numbers `A j`. -/
noncomputable def tin (A : Fin (dt d 0) → ℝ) : (layered (dt d) wb).Input → ℝ := fun u =>
  if h0 : u.1.1 = 0 then A (Fin.cast (congrArg (dt d) h0) u.1.2) else 0

theorem tin_apply (A : Fin (dt d 0) → ℝ) (j : Fin (dt d 0)) (hu) :
    tin (wb := wb) A ⟨⟨0, j⟩, hu⟩ = A j := by
  simp [tin]

theorem biased_ι_iff (hd : ∀ ℓ, 0 < d ℓ) {v : LayeredVertex (dt d)} (hv : v.1 ≠ 0) :
    (layered (dt d) wb).biased v ↔ (layered d wb).biased (ι d v) := by
  have hv' : 0 < v.1.val := Nat.pos_of_ne_zero fun e => hv (Fin.ext e)
  constructor
  · rintro ⟨hw, -⟩
    exact ⟨hw, ⟨⟨v.1.castSucc, ⟨0, hd _⟩⟩, by simp [ι]⟩⟩
  · rintro ⟨hw, -⟩
    exact ⟨hw, ⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by simp; omega⟩⟩

/-- Sums over the vertices of the network of terms vanishing outside the image of `ι`. -/
theorem sum_ι {f : LayeredVertex d → ℝ} (hf : ∀ v : LayeredVertex d, v.1 = 0 → f v = 0) :
    ∑ v, f v = ∑ u, f (ι d u) := by
  rw [← Finset.sum_image (fun a _ b _ e => ι_injective e)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hf v ?_).symm
  by_contra hne
  obtain ⟨u, rfl⟩ := mem_range_ι.mpr hne
  exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ u))

/-! ### The tail parameter and the bridge -/

/-- The tail parameter `ϑ`: the restriction to the layers `≥ 1`. -/
noncomputable def tP (θ : (layered d wb).Param) : (layered (dt d) wb).Param :=
  restrB (G' := layered (dt d) wb) (ι d) θ

theorem weight_tP (θ : (layered d wb).Param) (a v : LayeredVertex (dt d)) :
    weight (tP θ) a v = weight θ (ι d a) (ι d v) := weight_restrB hadj θ a v

theorem bias_tP (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d wb).Param) {v : LayeredVertex (dt d)}
    (hv : v.1 ≠ 0) : bias (tP θ) v = bias θ (ι d v) := by
  unfold tP restrB
  rw [bias_paramOf]
  split_ifs with hb
  · rfl
  · rw [bias_of_not_biased θ fun h' => hb ((biased_ι_iff hd hv).mpr h')]

/-- The activations of the first hidden layer. -/
noncomputable def Aof (σ : ℝ → ℝ) (θ : (layered d wb).Param) (x : (layered d wb).Input → ℝ) :
    Fin (dt d 0) → ℝ := fun j => (layered d wb).act σ θ x (ι d ⟨0, j⟩)

/-- **The bridge, forward**: at the layers `≥ 1` the network computes the tail at the input
`A = σ(u¹)`. -/
theorem act_pre_ι (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (n : ℕ) : ∀ v : LayeredVertex (dt d), v.1.val = n →
    (layered d wb).act σ θ x (ι d v)
        = (layered (dt d) wb).act σ (tP θ) (tin (Aof σ θ x)) v ∧
      (n ≠ 0 → (layered d wb).pre σ θ x (ι d v)
        = (layered (dt d) wb).pre σ (tP θ) (tin (Aof σ θ x)) v) := by
  induction n with
  | zero =>
    rintro ⟨ℓ, k⟩ hv
    have hℓ : ℓ = 0 := Fin.ext hv
    subst hℓ
    refine ⟨?_, fun h => absurd rfl h⟩
    rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff (dt_pos hd) _).mpr rfl), tin_apply]
    rfl
  | succ n ih =>
    rintro ⟨ℓ, k⟩ hv
    have hv' : ℓ.val = n + 1 := hv
    have hv0 : ℓ ≠ 0 := fun e => by rw [e] at hv'; simp at hv'
    have hn : n < h + 1 := by have := ℓ.isLt; omega
    set ℓ' : Fin (h + 1) := ⟨n, hn⟩ with hℓ'
    have hpre : (layered d wb).pre σ θ x (ι d ⟨ℓ, k⟩)
        = (layered (dt d) wb).pre σ (tP θ) (tin (Aof σ θ x)) ⟨ℓ, k⟩ := by
      have h1 : ℓ'.val + 1 = ℓ.val := by simp [hℓ', hv']
      have h2 : ℓ'.succ.val + 1 = ℓ.succ.val := by simp [h1]
      show (layered d wb).pre σ θ x ⟨ℓ.succ, k⟩ = _
      rw [layered.pre_eq_layer σ (tP θ) _ h1 k, layered.pre_eq_layer σ θ x h2 k,
        bias_tP hd θ hv0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [weight_tP]
      exact congrArg _ (ih ⟨ℓ', j⟩ rfl).1
    refine ⟨?_, fun _ => hpre⟩
    rw [layered.act_layer_pos (dt_pos hd) _ _ _ _ (Nat.pos_of_ne_zero fun e => hv0 (Fin.ext e)),
      ← hpre, layered.act_layer_pos hd _ _ _ _ (by simp [ι])]

theorem act_ι (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (v : LayeredVertex (dt d)) :
    (layered d wb).act σ θ x (ι d v)
      = (layered (dt d) wb).act σ (tP θ) (tin (Aof σ θ x)) v :=
  (act_pre_ι hd σ θ x _ v rfl).1

theorem pre_ι (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) {v : LayeredVertex (dt d)} (hv : v.1 ≠ 0) :
    (layered d wb).pre σ θ x (ι d v)
      = (layered (dt d) wb).pre σ (tP θ) (tin (Aof σ θ x)) v :=
  (act_pre_ι hd σ θ x _ v rfl).2 fun e => hv (Fin.ext e)

/-- The output neuron of the tail. -/
def oT (hd : ∀ ℓ, 0 < d ℓ) : LayeredVertex (dt d) := ⟨Fin.last h, ⟨0, hd _⟩⟩

/-- **The bridge, backward**: at the layers `≥ 2` the backward values of the network are those
of the tail. -/
theorem back_ι (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (v : LayeredVertex (dt d)) (hv : v.1 ≠ 0) :
    (layered d wb).back σ θ x (ι d (oT hd)) (ι d v)
      = (layered (dt d) wb).back σ (tP θ) (tin (Aof σ θ x)) (oT hd) v := by
  induction v using (layered (dt d) wb).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = oT hd
    · subst hvo; simp
    rw [Graph.back_eq _ _ _ (fun e => hvo (ι_injective e)), Graph.back_eq _ _ _ hvo,
      pre_ι hd σ θ x hv]
    congr 1
    rw [sum_ι (f := fun t => weight θ (ι d v) t * (layered d wb).back σ θ x (ι d (oT hd)) t)
      fun t ht => by
        rw [weight_of_not_adj θ (fun ha => by
          have : (ι d v).1.val + 1 = t.1.val := ha
          rw [ht] at this; simp at this), zero_mul]]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← weight_tP]
    by_cases ha : (layered (dt d) wb).adj v t
    · rw [ih t ha fun e => by
        have : v.1.val + 1 = t.1.val := ha
        rw [e] at this; simp at this]
    · rw [weight_of_not_adj _ ha, zero_mul, zero_mul]

/-- `G_i(A) = ∑_k W_{ik} g_k(A)`: the derivative of the tail output in its input `A_i`,
in the form given by the backward pass. -/
noncomputable def Gi (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered (dt d) wb).Param)
    (xt : (layered (dt d) wb).Input → ℝ) (i : Fin (dt d 0)) : ℝ :=
  ∑ t, weight ϑ ⟨0, i⟩ t * (layered (dt d) wb).back σ ϑ xt (oT hd) t

/-- The backward value of the first hidden layer: `g_{1,i} = σ'(u_i) G_i(A)`. -/
theorem back_one (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (σ : ℝ → ℝ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (i : Fin (dt d 0)) :
    (layered d wb).back σ θ x (ι d (oT hd)) (ι d ⟨0, i⟩)
      = deriv σ ((layered d wb).pre σ θ x (ι d ⟨0, i⟩)) * Gi hd σ (tP θ) (tin (Aof σ θ x)) i := by
  have hne : (⟨0, i⟩ : LayeredVertex (dt d)) ≠ oT hd := fun e => by
    have := congrArg (fun v : LayeredVertex (dt d) => v.1.val) e
    simp [oT] at this; omega
  rw [Graph.back_eq _ _ _ (fun e => hne (ι_injective e))]
  congr 1
  rw [sum_ι (f := fun t => weight θ (ι d ⟨0, i⟩) t * (layered d wb).back σ θ x (ι d (oT hd)) t)
    fun t ht => by
      rw [weight_of_not_adj θ (fun ha => by
        have : (ι d ⟨0, i⟩).1.val + 1 = t.1.val := ha
        rw [ht] at this; simp at this), zero_mul]]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← weight_tP]
  by_cases ha : (layered (dt d) wb).adj ⟨0, i⟩ t
  · rw [back_ι hd σ θ x t fun e => by
      have : (0 : ℕ) + 1 = t.1.val := ha
      rw [e] at this; simp at this]
  · rw [weight_of_not_adj _ ha, zero_mul, zero_mul]

/-! ### Scalar input: the first layer and the gradient -/

section scalar

variable (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)

/-- The input neuron. -/
def inp : LayeredVertex d := ⟨0, ⟨0, by omega⟩⟩

theorem eq_inp {a : LayeredVertex d} (ha : a.1 = 0) : a = inp hd0 := by
  refine vx_ext ha ?_
  obtain ⟨ℓ, k⟩ := a
  simp only at ha
  subst ha
  have := k.isLt
  simp [inp]; omega

theorem eq_ι0 {v : LayeredVertex d} (hv : v.1 = (0 : Fin (h + 1)).succ) :
    ∃ i, v = ι d ⟨0, i⟩ := by
  obtain ⟨u, rfl⟩ := mem_range_ι.mpr (show v.1 ≠ 0 by rw [hv]; exact Fin.succ_ne_zero _)
  obtain ⟨ℓ, k⟩ := u
  have : ℓ = 0 := Fin.succ_injective _ hv
  subst this
  exact ⟨k, rfl⟩

/-- The scalar input `x = s`. -/
def xs (s : ℝ) : (layered d wb).Input → ℝ := fun _ => s

/-- The first weights `w_i`. -/
noncomputable def wt (θ : (layered d wb).Param) : Fin (dt d 0) → ℝ :=
  fun i => weight θ (inp hd0) (ι d ⟨0, i⟩)

/-- The first biases `b_i` (zero without biases). -/
noncomputable def bt (θ : (layered d wb).Param) : Fin (dt d 0) → ℝ :=
  fun i => bias θ (ι d ⟨0, i⟩)

include hd in
/-- The pre-activations of the first layer at the scalar input `s`: `u_i = w_i s + b_i`. -/
theorem pre_one (σ : ℝ → ℝ) (θ : (layered d wb).Param) (s : ℝ) (i : Fin (dt d 0)) :
    (layered d wb).pre σ θ (xs s) (ι d ⟨0, i⟩) = wt hd0 θ i * s + bt θ i := by
  have h1 : (0 : Fin (h + 2)).val + 1 = (ι d ⟨0, i⟩).1.val := by simp [ι]
  show (layered d wb).pre σ θ (xs s) ⟨(ι d ⟨0, i⟩).1, i⟩ = _
  rw [layered.pre_eq_layer σ θ _ h1 i]
  congr 1
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff hd _).mpr rfl)]
    rfl
  · intro j _ hj
    exact absurd (Fin.ext (by have := j.isLt; omega)) hj
  · intro h; exact absurd (Finset.mem_univ _) h

include hd in
theorem Aof_xs (σ : ℝ → ℝ) (θ : (layered d wb).Param) (s : ℝ) :
    Aof σ θ (xs s) = fun j => σ (wt hd0 θ j * s + bt θ j) := by
  funext j
  rw [Aof, layered.act_layer_pos hd _ _ _ _ (by simp [ι]), pre_one hd hd0]

variable (hh : 0 < h)

/-- The output of the network. -/
def outF : (layered d wb).Output :=
  ⟨ι d (oT hd), (layered.isOutput_iff hd (by omega) _).mpr (by simp [ι, oT])⟩

/-- The output of the tail. -/
def outT : (layered (dt d) wb).Output :=
  ⟨oT hd, (layered.isOutput_iff (dt_pos hd) hh _).mpr (by simp [oT])⟩

/-- `g_i(u; ϑ) = σ'(u_i) G_i(σ(u); ϑ)`. -/
noncomputable def gf (σ : ℝ → ℝ) (u : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) :
    Fin (dt d 0) → ℝ :=
  fun i => deriv σ (u i) * Gi hd σ ϑ (tin fun j => σ (u j)) i

/-- The tail field at the tail input `σ(u)`. -/
noncomputable def tfield (σ : ℝ → ℝ) (u : Fin (dt d 0) → ℝ) (ϑ : (layered (dt d) wb).Param) :
    (layered (dt d) wb).Param :=
  ((layered (dt d) wb).family σ ∅).field ϑ (tin fun j => σ (u j)) (outT hd hh)

variable {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)

/-- The pre-activations of the first layer. -/
noncomputable def u1 (θ : (layered d wb).Param) (s : ℝ) : Fin (dt d 0) → ℝ :=
  fun i => wt hd0 θ i * s + bt θ i

include hσ in
/-- **The gradient at a first weight**: `∂f/∂w_i = s σ'(u_i) G_i(A)`. -/
theorem wt_field (θ : (layered d wb).Param) (s : ℝ) :
    wt hd0 (((layered d wb).family σ ∅).field θ (xs s) (outF hd hh)) = fun i =>
      s * gf hd σ (u1 hd0 θ s) (tP θ) i := by
  funext i
  rw [wt, Graph.weight_field hσ, if_pos (by simp [layered.adj_iff, inp, ι]),
    Graph.act_of_isInput _ _ _ ((layered.isInput_iff hd _).mpr rfl)]
  show (layered d wb).back σ θ (xs s) (ι d (oT hd)) (ι d ⟨0, i⟩) * s = _
  rw [back_one hd hh, Aof_xs hd hd0, pre_one hd hd0, mul_comm]
  rfl

include hσ in
/-- **The gradient at a first bias**: `∂f/∂b_i = σ'(u_i) G_i(A)` (zero without biases). -/
theorem bt_field (θ : (layered d wb).Param) (s : ℝ) :
    bt (((layered d wb).family σ ∅).field θ (xs s) (outF hd hh)) = fun i =>
      if wb then gf hd σ (u1 hd0 θ s) (tP θ) i else 0 := by
  funext i
  rw [bt, Graph.bias_field hσ]
  by_cases hw : wb
  · rw [if_pos ⟨hw, ⟨inp hd0, by simp [inp, ι]⟩⟩, if_pos hw]
    show (layered d wb).back σ θ (xs s) (ι d (oT hd)) (ι d ⟨0, i⟩) = _
    rw [back_one hd hh, Aof_xs hd hd0, pre_one hd hd0]
    rfl
  · rw [if_neg fun h => hw h.1, if_neg hw]

include hσ in
/-- **The gradient at the tail parameters is the gradient of the tail** at the input
`A = σ(u)`. -/
theorem tP_field (θ : (layered d wb).Param) (s : ℝ) :
    tP (((layered d wb).family σ ∅).field θ (xs s) (outF hd hh))
      = tfield hd hh σ (u1 hd0 θ s) (tP θ) := by
  have hA : (tin (Aof σ θ (xs s)) : (layered (dt d) wb).Input → ℝ)
      = tin fun j => σ (u1 hd0 θ s j) := by rw [Aof_xs hd hd0]; rfl
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_tP, Graph.weight_field hσ, tfield, Graph.weight_field hσ, ← hA]
    by_cases ha : (layered (dt d) wb).adj a v
    · have hv : v.1 ≠ 0 := fun e => by
        have : a.1.val + 1 = v.1.val := ha
        rw [e] at this; simp at this
      rw [if_pos ((hadj a v).mp ha), if_pos ha, act_ι hd]
      exact congrArg (· * _) (back_ι hd σ θ _ v hv)
    · rw [if_neg (fun h' => ha ((hadj a v).mpr h')), if_neg ha]
  · rw [tfield, Graph.bias_field hσ, ← hA]
    by_cases hv : v.1 = 0
    · have hnb : ¬ (layered (dt d) wb).biased v := fun hb => by
        obtain ⟨a, ha⟩ := hb.2
        rw [hv] at ha; simp at ha
      rw [if_neg hnb]
      unfold tP restrB
      rw [bias_paramOf, if_neg hnb]
    · rw [bias_tP hd _ hv, Graph.bias_field hσ]
      by_cases hb : (layered (dt d) wb).biased v
      · rw [if_pos ((biased_ι_iff hd hv).mp hb), if_pos hb]
        exact back_ι hd σ θ _ v hv
      · rw [if_neg (fun h' => hb ((biased_ι_iff hd hv).mpr h')), if_neg hb]

end scalar

end PolySplit

end ConservationLaws
