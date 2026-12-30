/-
Part (B) of Theorem `app-thm:monomial` for layered networks: layers of width one.
Paper: Proposition `app-prop:bottleneck` and Corollary `app-cor:bottleneck`
(sections/appendix/d-monomial.tex, subsection "Layers of width one").

`σ(z) = z^r`, `r ≥ 2`, no biases, architecture `d = (d_0, …, d_h)` with positive widths and
`d_h = 1`. Let `1 ≤ q < h` with `d_q = 1`. The *head* is the network `(d_0, …, d_q)`
(`headArch`), embedded by `embHead`.

* Stage A: the embedding of the head (`embHead_injective`, `embHead_isInput`, `embHead_closed`,
  the unique outputs).
* Stage B (`exists_le_lieRank_head`): every value of `K` of the head is attained or exceeded by
  `K` of the network. The output is `T(θ) z^R`, where `z` is the pre-activation of the neuron
  `⟨q, 0⟩`: for `q + 1 < h` the neurons of the layers `q + 1, …, h - 1` form a private module
  (`isPrivateModule_tail`) and `T` is its polynomial; for `q + 1 = h`, `T` is a weight.
* Stage C (`lieRank_add_card_hidden_head_le`): `K(θ) + S_head ≤ D_head` at every `θ`.
* Stage D (`monomial_partB_head`, `monomial_partB`): if moreover `d_ℓ ≥ 2` for `ℓ < q`, then
  `K(θ) = D_head - S_head = 1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)` outside of the zero set of a
  real-analytic function which is not identically zero.
-/
import ConservationLaws.BottleneckGraph
import ConservationLaws.DagRank
import ConservationLaws.MonomialCount
import ConservationLaws.Generic
import ConservationLaws.Complete
import ConservationLaws.LayeredLaw

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Module Finset

/-! ### General graphs -/

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-- Adding the extension of a parameter of the sub-network changes no weight of an edge with an
end outside of the sub-network. -/
theorem weight_add_ext_of_notMem {ι : V' → V} (θ : G.Param) (η : G'.Param) {a v : V}
    (hav : a ∉ Set.range ι ∨ v ∉ Set.range ι) :
    weight (θ + ext (G := G) ι η) a v = weight θ a v := by
  have h0 : weight (ext (G := G) ι η) a v = 0 := by
    rcases hav with ha | hv
    · exact weight_ext_of_notMem_left η ha v
    · exact weight_ext_of_notMem_right η a hv
  rw [weight_add, h0, add_zero]

/-- The map `θ ↦ P θ + c (θ - P θ)` multiplies by `c` the weights of the edges with an end
outside of the sub-network. -/
theorem weight_scale_of_notMem {ι : V' → V} (θ : G.Param) (c : ℝ) {a v : V}
    (hav : a ∉ Set.range ι ∨ v ∉ Set.range ι) :
    weight (ext (G := G) ι (restr (G' := G') ι θ)
        + c • (θ - ext (G := G) ι (restr (G' := G') ι θ))) a v = c * weight θ a v := by
  have h0 : weight (ext (G := G) ι (restr (G' := G') ι θ)) a v = 0 := by
    rcases hav with ha | hv
    · exact weight_ext_of_notMem_left _ ha v
    · exact weight_ext_of_notMem_right _ a hv
  rw [weight_add, weight_smul, weight_sub, h0]
  ring

/-- `D` is the number of edges, for a graph without biases. -/
theorem finrank_param_of_withoutBiases (hG : G.WithoutBiases) :
    finrank ℝ G.Param = (univ.filter fun p : V × V => G.adj p.1 p.2).card := by
  have hb : Fintype.card G.Bias = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun v => hG v.1 v.2⟩
  rw [finrank_param, hb, add_zero, Fintype.card_subtype]

/-- `S` is the number of hidden vertices. -/
theorem card_hidden_eq_filter (G : Graph V) :
    Fintype.card G.Hidden = (univ.filter fun v : V => G.IsHidden v).card := by
  rw [Fintype.card_subtype]

/-- **A network without biases in which every edge starts at an input** (a linear network
without hidden neurons): the fields `X_x` span the parameter space, `K(θ) = D`, at every
parameter. (Paper, `app-sec:bottleneck`: "for `q = 1` the fields `Y_x = x` are constant, so
`K_head = d_0`".) -/
theorem finrank_le_lieRank_of_edges_from_inputs (G : Graph V) (hnb : ∀ v, ¬ G.biased v)
    (hlin : ∀ a v, G.adj a v → G.IsInput a) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ : G.Param) : finrank ℝ G.Param ≤ (G.family σ ∅).lieRank θ := by
  have hk : (G.family σ ∅).kernel θ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ξ hξ
    rw [Family.mem_kernel_iff_fderiv] at hξ
    refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · rw [weight_zero]
      by_cases hav : G.adj a v
      · have ha := hlin a v hav
        have hv : G.IsOutput v := ⟨⟨a, hav⟩, fun t ht => hlin v t ht a hav⟩
        set x : G.Input → ℝ := fun i => if i.1 = a then 1 else 0 with hx
        have key : fderiv ℝ (fun θ' : G.Param => G.pre σ θ' x v) θ ξ = 0 :=
          hξ x (fun _ _ => Set.notMem_empty _) ⟨v, hv⟩
        rw [fderiv_pre_eq hσ, bias_of_not_biased ξ (hnb v), add_zero,
          Finset.sum_eq_single a] at key
        · rw [act_of_isInput σ θ x ha] at key
          simpa [ha, hx] using key
        · intro b _ hb
          by_cases hbv : G.adj b v
          · have hbi := hlin b v hbv
            rw [act_of_isInput σ θ x hbi]
            simp [hbi, hx, hb]
          · simp [weight_of_not_adj _ hbv]
        · intro hne; exact absurd (Finset.mem_univ _) hne
      · exact weight_of_not_adj ξ hav
    · rw [bias_zero, bias_of_not_biased ξ (hnb v)]
  have key := G.finrank_le_lieRank_add_kernel σ θ
  rw [hk, finrank_bot] at key
  omega

end Graph

namespace layered

variable {h : ℕ}

/-! ### Stage A: the head and its embedding -/

/-- The architecture `(d_0, …, d_q)` of the head. -/
def headArch (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h) : Fin (q + 1) → ℕ :=
  fun i => d ⟨i.val, by omega⟩

/-- The head as a sub-network. -/
def embHead (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h) (v : LayeredVertex (headArch d q hq)) :
    LayeredVertex d := ⟨⟨v.1.val, by omega⟩, v.2⟩

theorem headArch_pos {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) (q : ℕ) (hq : q < h)
    (ℓ : Fin (q + 1)) : 0 < headArch d q hq ℓ := hpos _

theorem embHead_fst (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h)
    (v : LayeredVertex (headArch d q hq)) : (embHead d q hq v).1.val = v.1.val := rfl

theorem embHead_snd (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h)
    (v : LayeredVertex (headArch d q hq)) : (embHead d q hq v).2.val = v.2.val := rfl

theorem embHead_injective (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h) :
    Function.Injective (embHead d q hq) := by
  intro v w hvw
  have h1 : (embHead d q hq v).1.val = (embHead d q hq w).1.val := by rw [hvw]
  have h2 : (embHead d q hq v).2.val = (embHead d q hq w).2.val := by rw [hvw]
  exact lv_ext (Fin.ext h1) h2

/-- The vertices of the head are the vertices of the layers `0, …, q`. -/
theorem mem_range_embHead {d : Fin (h + 1) → ℕ} {q : ℕ} {hq : q < h} {v : LayeredVertex d}
    (hv : v.1.val ≤ q) : v ∈ Set.range (embHead d q hq) :=
  ⟨⟨⟨v.1.val, by omega⟩, v.2⟩, lv_ext (Fin.ext rfl) rfl⟩

theorem notMem_range_embHead {d : Fin (h + 1) → ℕ} {q : ℕ} {hq : q < h} {v : LayeredVertex d}
    (hv : q < v.1.val) : v ∉ Set.range (embHead d q hq) := by
  rintro ⟨w, rfl⟩
  have h1 := w.1.isLt
  have h2 : q < w.1.val := hv
  omega

/-- `hadj`: the head is an induced subgraph. -/
theorem embHead_adj (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h)
    (a v : LayeredVertex (headArch d q hq)) :
    (layered (headArch d q hq) False).adj a v
      ↔ (layered d False).adj (embHead d q hq a) (embHead d q hq v) := Iff.rfl

/-- `hinp`: the inputs of the head are the inputs of the network. -/
theorem embHead_isInput {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) (q : ℕ) (hq : q < h)
    (v : LayeredVertex (headArch d q hq)) :
    (layered (headArch d q hq) False).IsInput v
      ↔ (layered d False).IsInput (embHead d q hq v) := by
  rw [isInput_iff (headArch_pos hpos q hq), isInput_iff hpos, embHead_fst]

/-- `hclosed`: an edge into a vertex of the head starts in the head. -/
theorem embHead_closed (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h) (a : LayeredVertex d)
    (v' : LayeredVertex (headArch d q hq))
    (hav : (layered d False).adj a (embHead d q hq v')) : a ∈ Set.range (embHead d q hq) := by
  have h1 : a.1.val + 1 = v'.1.val := hav
  have h2 := v'.1.isLt
  exact mem_range_embHead (by omega)

/-- Two vertices of the same layer of width one are equal. -/
theorem eq_of_width_one {k : ℕ} {e : Fin (k + 1) → ℕ} {v w : LayeredVertex e}
    (h1 : v.1.val = w.1.val) (he : e v.1 = 1) : v = w := by
  obtain ⟨ℓ, a⟩ := v
  obtain ⟨ℓ', b⟩ := w
  obtain rfl : ℓ = ℓ' := Fin.ext h1
  have ha := a.isLt
  have hb := b.isLt
  simp only at he
  have hab : a = b := Fin.ext (by omega)
  rw [hab]

/-- The bottleneck neuron `⟨q, 0⟩`. -/
def bneck (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (q : ℕ) (hq : q < h) : LayeredVertex d :=
  ⟨⟨q, by omega⟩, ⟨0, hpos _⟩⟩

/-- The output `⟨h, 0⟩`. -/
def outV (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) : LayeredVertex d :=
  ⟨Fin.last h, ⟨0, hpos _⟩⟩

/-- The output `⟨q, 0⟩` of the head. -/
def headOut (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (q : ℕ) (hq : q < h) :
    LayeredVertex (headArch d q hq) :=
  ⟨Fin.last q, ⟨0, headArch_pos hpos q hq _⟩⟩

theorem embHead_headOut (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (q : ℕ) (hq : q < h) :
    embHead d q hq (headOut d hpos q hq) = bneck d hpos q hq := rfl

/-- `G` has the unique output `⟨h, 0⟩` when `d_h = 1`. -/
theorem isOutput_outV {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) :
    (layered d False).IsOutput (outV d hpos) :=
  (isOutput_iff hpos hh _).mpr rfl

theorem eq_outV_of_isOutput {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) (hh : 0 < h)
    (hlast : d (Fin.last h) = 1) (o : LayeredVertex d) (ho : (layered d False).IsOutput o) :
    o = outV d hpos := by
  have h1 : o.1.val = h := (isOutput_iff hpos hh o).mp ho
  have h2 : o.1 = Fin.last h := Fin.ext h1
  exact eq_of_width_one h1 (by rw [h2]; exact hlast)

/-- The head has the unique output `⟨q, 0⟩` when `d_q = 1` and `1 ≤ q`. -/
theorem isOutput_headOut {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : q < h) : (layered (headArch d q hq) False).IsOutput (headOut d hpos q hq) :=
  (isOutput_iff (headArch_pos hpos q hq) (by omega) _).mpr rfl

theorem eq_headOut_of_isOutput {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq : q < h) (hdq : d ⟨q, by omega⟩ = 1)
    (o : LayeredVertex (headArch d q hq)) (ho : (layered (headArch d q hq) False).IsOutput o) :
    o = headOut d hpos q hq := by
  have h1 : o.1.val = q := (isOutput_iff (headArch_pos hpos q hq) (by omega) o).mp ho
  have h2 : o.1 = Fin.last q := Fin.ext h1
  refine eq_of_width_one h1 ?_
  rw [h2]
  exact hdq

/-! ### The tail as a private module -/

/-- The neurons of the layers `q + 1, …, h - 1`. -/
def tail (d : Fin (h + 1) → ℕ) (q : ℕ) : Finset (LayeredVertex d) :=
  univ.filter fun v => q < v.1.val ∧ v.1.val < h

theorem mem_tail {d : Fin (h + 1) → ℕ} {q : ℕ} {v : LayeredVertex d} :
    v ∈ tail d q ↔ q < v.1.val ∧ v.1.val < h := by
  simp [tail]

/-- A path with `n` inner vertices climbs `n + 1` layers. -/
theorem layer_of_pathThrough {d : Fin (h + 1) → ℕ} {wb : Prop} {B : Finset (LayeredVertex d)}
    {a c : LayeredVertex d} {n : ℕ} (hp : (layered d wb).PathThrough B a c n) :
    c.1.val = a.1.val + n + 1 := by
  induction hp with
  | @edge a c hadj =>
    have h1 : a.1.val + 1 = c.1.val := hadj
    omega
  | @cons a b c n hadj _ _ ih =>
    have h1 : a.1.val + 1 = b.1.val := hadj
    omega

/-- **The tail is a private module** with entry `⟨q, 0⟩` and exit `⟨h, 0⟩`, if `q + 1 < h` and
`d_q = d_h = 1`. -/
theorem isPrivateModule_tail (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq : q + 1 < h) (hdq : d ⟨q, by omega⟩ = 1) :
    (layered d False).IsPrivateModule (tail d q) (bneck d hpos q (by omega)) (outV d hpos) where
  nonempty := ⟨⟨⟨q + 1, by omega⟩, ⟨0, hpos _⟩⟩, mem_tail.mpr ⟨Nat.lt_succ_self q, hq⟩⟩
  hidden := fun b hb => (isHidden_iff hpos b).mpr (by have := mem_tail.mp hb; omega)
  entry_notMem := fun hm => lt_irrefl q (mem_tail.mp hm).1
  exit_notMem := fun hm => lt_irrefl h (mem_tail.mp hm).2
  ant := fun b hb a hab => by
    have hab' : a.1.val + 1 = b.1.val := hab
    have hb' := mem_tail.mp hb
    by_cases ha : q < a.1.val
    · exact Or.inl (mem_tail.mpr ⟨ha, by omega⟩)
    · have haq : a.1.val = q := by omega
      have e : a.1 = ⟨q, by omega⟩ := Fin.ext haq
      exact Or.inr (eq_of_width_one haq (by rw [e]; exact hdq))
  suc := fun b hb c hbc => by
    have hbc' : b.1.val + 1 = c.1.val := hbc
    have hb' := mem_tail.mp hb
    by_cases hc : c.1.val < h
    · exact Or.inl (mem_tail.mpr ⟨by omega, hc⟩)
    · have hch : c.1.val = h := by have := c.1.isLt; omega
      have e : c.1 = Fin.last h := Fin.ext hch
      exact Or.inr (eq_of_width_one hch (by rw [e]; exact hlast))
  paths := fun n n' _ _ p p' => by
    have h1 := layer_of_pathThrough p
    have h2 := layer_of_pathThrough p'
    omega

/-! ### Stage B: the lower bound -/

/-- **The factorization `f_θ(x) = T(θ) z(x)^R`** (equation `app-eq:factor`) for `q + 1 < h`:
`T` is the polynomial of the tail module and `R = r^{L+1}`, `L` the depth of the module. -/
theorem pre_outV_eq_moduleT (r : ℕ) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq : q + 1 < h)
    (M : (layered d False).IsPrivateModule (tail d q) (bneck d hpos q (by omega)) (outV d hpos))
    (θ : (layered d False).Param) (x : (layered d False).Input → ℝ) :
    (layered d False).pre (fun z => z ^ r) θ x (outV d hpos)
      = (layered d False).moduleT (tail d q) (outV d hpos) r θ
        * (layered d False).pre (fun z => z ^ r) θ x (bneck d hpos q (by omega))
          ^ r ^ (M.depth + 1) := by
  have h2 : (layered d False).act (fun z => z ^ r) θ x (bneck d hpos q (by omega))
      = (layered d False).pre (fun z => z ^ r) θ x (bneck d hpos q (by omega)) ^ r :=
    Graph.act_eq_pow r θ x fun hin => by
      have h3 : q = 0 := (isInput_iff hpos _).mp hin
      omega
  have key : ∀ s A : ℝ, s = 0 → s + A = A := fun s A hs => by rw [hs, zero_add]
  rw [M.pre_exit r (fun b _ => withoutBiases d b) θ x, h2,
    Graph.bias_of_not_biased θ (withoutBiases d _), add_zero, ← pow_mul, ← pow_succ']
  refine key _ _ (Finset.sum_eq_zero fun a _ => ?_)
  split_ifs with ha
  · rfl
  · rw [Graph.weight_of_not_adj θ, zero_mul]
    intro hadj
    have h3 : a.1.val + 1 = h := hadj
    exact ha (mem_tail.mpr ⟨by omega, by omega⟩)

/-- **The factorization `f_θ(x) = W_h z(x)^r`** (equation `app-eq:factor`) for `q + 1 = h`. -/
theorem pre_outV_eq_weight (r : ℕ) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ}
    (hq1 : 1 ≤ q) (hq : q + 1 = h) (hdq : d ⟨q, by omega⟩ = 1)
    (θ : (layered d False).Param) (x : (layered d False).Input → ℝ) :
    (layered d False).pre (fun z => z ^ r) θ x (outV d hpos)
      = Graph.weight θ (bneck d hpos q (by omega)) (outV d hpos)
        * (layered d False).pre (fun z => z ^ r) θ x (bneck d hpos q (by omega)) ^ r := by
  have h2 : (layered d False).act (fun z => z ^ r) θ x (bneck d hpos q (by omega))
      = (layered d False).pre (fun z => z ^ r) θ x (bneck d hpos q (by omega)) ^ r :=
    Graph.act_eq_pow r θ x fun hin => by
      have h3 : q = 0 := (isInput_iff hpos _).mp hin
      omega
  rw [Graph.pre_eq, Graph.bias_of_not_biased θ (withoutBiases d _), add_zero,
    Finset.sum_eq_single (bneck d hpos q (by omega)), h2]
  · intro a _ ha
    rw [Graph.weight_of_not_adj θ, zero_mul]
    intro hadj
    have h3 : a.1.val + 1 = h := hadj
    have haq : a.1.val = q := by omega
    have e : a.1 = ⟨q, by omega⟩ := Fin.ext haq
    exact ha (eq_of_width_one haq (by rw [e]; exact hdq))
  · intro hne; exact absurd (Finset.mem_univ _) hne

/-- **Stage B, the lower bound of Proposition `app-prop:bottleneck`**: every value of `K` of the
head is attained or exceeded by `K` of the network at some parameter. Here `σ(z) = z^r`,
`r ≥ 1`, all widths are positive, `d_h = 1`, and `d_q = 1` with `1 ≤ q < h`. -/
theorem exists_le_lieRank_head {r : ℕ} (hr : 1 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (p₀ : (layered (headArch d q hqh) False).Param) :
    ∃ θ : (layered d False).Param,
      ((layered (headArch d q hqh) False).family (fun z => z ^ r) ∅).lieRank p₀
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  have hh : 0 < h := by omega
  have hout : ∀ b : LayeredVertex d, q < b.1.val →
      b ∉ Set.range (embHead d q hqh) := fun b hb => notMem_range_embHead hb
  by_cases hmod : q + 1 < h
  · have M := isPrivateModule_tail d hpos hlast hmod hdq
    refine Graph.exists_le_lieRank_of_factor (G := layered d False)
      (G' := layered (headArch d q hqh) False) (ι := embHead d q hqh)
      (embHead_injective d q hqh) (embHead_adj d q hqh) (embHead_isInput hpos q hqh)
      (embHead_closed d q hqh) (withoutBiases d) (withoutBiases _) hσ
      (u' := headOut d hpos q hqh) (isOutput_headOut hpos hq1 hqh)
      (eq_headOut_of_isOutput hpos hq1 hqh hdq)
      (o := outV d hpos) (isOutput_outV hpos hh) (eq_outV_of_isOutput hpos hh hlast)
      (T := (layered d False).moduleT (tail d q) (outV d hpos) r)
      (Graph.analyticOnNhd_moduleT _ _ _) ⟨_, (M.moduleT_ref_pos r 0).ne'⟩
      (R := r ^ (M.depth + 1)) (n := Graph.scaleExp r M.depth + 1)
      (Nat.one_le_pow _ _ (by omega))
      (fun θ x => pre_outV_eq_moduleT r d hpos hq1 hmod M θ x) (fun θ η => ?_)
      (fun c θ => ?_) p₀
    · refine Graph.moduleT_congr r (fun a b hb => ?_) (fun b hb => ?_)
      · exact Graph.weight_add_ext_of_notMem θ η (Or.inr (hout b (mem_tail.mp hb).1))
      · exact Graph.weight_add_ext_of_notMem θ η (Or.inl (hout b (mem_tail.mp hb).1))
    · refine M.moduleT_smul r (fun a b hb => ?_) (fun b hb => ?_)
      · exact Graph.weight_scale_of_notMem θ c (Or.inr (hout b (mem_tail.mp hb).1))
      · exact Graph.weight_scale_of_notMem θ c (Or.inl (hout b (mem_tail.mp hb).1))
  · have hqe : q + 1 = h := by omega
    have hadj : (layered d False).adj (bneck d hpos q hqh) (outV d hpos) := hqe
    have houtV : outV d hpos ∉ Set.range (embHead d q hqh) := hout _ hqh
    refine Graph.exists_le_lieRank_of_factor (G := layered d False)
      (G' := layered (headArch d q hqh) False) (ι := embHead d q hqh)
      (embHead_injective d q hqh) (embHead_adj d q hqh) (embHead_isInput hpos q hqh)
      (embHead_closed d q hqh) (withoutBiases d) (withoutBiases _) hσ
      (u' := headOut d hpos q hqh) (isOutput_headOut hpos hq1 hqh)
      (eq_headOut_of_isOutput hpos hq1 hqh hdq)
      (o := outV d hpos) (isOutput_outV hpos hh) (eq_outV_of_isOutput hpos hh hlast)
      (T := fun θ => Graph.weight θ (bneck d hpos q hqh) (outV d hpos))
      ?_ ⟨WithLp.toLp 2 fun _ => 1, ?_⟩ (R := r) (n := 1) hr
      (fun θ x => pre_outV_eq_weight r d hpos hq1 hqe hdq θ x) (fun θ η => ?_)
      (fun c θ => ?_) p₀
    · intro θ _
      rw [Graph.weight_eq_weightL]
      exact (Graph.weightL (G := layered d False) _ _).analyticAt θ
    · exact Graph.weight_ne_zero_of_forall_ne_zero (fun i => by simp) hadj
    · exact Graph.weight_add_ext_of_notMem θ η (Or.inr houtV)
    · rw [pow_one]
      exact Graph.weight_scale_of_notMem θ c (Or.inr houtV)

/-! ### Stage C: the upper bound and the counts -/

/-- `D ≤ D_head + #{edges into the layers `> q`}`. -/
theorem card_edges_le (d : Fin (h + 1) → ℕ) (q : ℕ) (hq : q < h) :
    (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
        (layered d False).adj p.1 p.2).card
      ≤ (univ.filter fun p : LayeredVertex (headArch d q hq) × LayeredVertex (headArch d q hq) =>
          (layered (headArch d q hq) False).adj p.1 p.2).card
        + (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
          (layered d False).adj p.1 p.2 ∧ q < p.2.1.val).card := by
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_image_le (f := Prod.map (embHead d q hq) (embHead d q hq))) _))
  intro p hp
  rw [mem_filter] at hp
  by_cases hp2 : q < p.2.1.val
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hp.2, hp2⟩)
  · refine mem_union_left _ (mem_image.mpr ?_)
    have hadj : p.1.1.val + 1 = p.2.1.val := hp.2
    obtain ⟨a, ha⟩ := mem_range_embHead (hq := hq) (v := p.1) (by omega)
    obtain ⟨v, hv⟩ := mem_range_embHead (hq := hq) (v := p.2) (by omega)
    refine ⟨(a, v), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext ha hv⟩
    rw [← ha, ← hv] at hadj
    exact hadj

/-- `S_head + #{neurons of the layers `q, …, h - 1`} ≤ S`. -/
theorem card_hidden_ge {d : Fin (h + 1) → ℕ} (hpos : ∀ ℓ, 0 < d ℓ) (q : ℕ) (hq1 : 1 ≤ q)
    (hq : q < h) :
    (univ.filter fun v : LayeredVertex (headArch d q hq) =>
        (layered (headArch d q hq) False).IsHidden v).card
      + (univ.filter fun v : LayeredVertex d => q ≤ v.1.val ∧ v.1.val < h).card
      ≤ (univ.filter fun v : LayeredVertex d => (layered d False).IsHidden v).card := by
  have hdisj : Disjoint
      ((univ.filter fun v : LayeredVertex (headArch d q hq) =>
        (layered (headArch d q hq) False).IsHidden v).image (embHead d q hq))
      (univ.filter fun v : LayeredVertex d => q ≤ v.1.val ∧ v.1.val < h) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have h1 := (isHidden_iff (headArch_pos hpos q hq) w).mp (mem_filter.mp hw).2
    have h2 : q ≤ w.1.val := (mem_filter.mp hv').2.1
    omega
  rw [← card_image_of_injective _ (embHead_injective d q hq), ← card_union_of_disjoint hdisj]
  refine card_le_card fun v hv => ?_
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    have h1 := (isHidden_iff (headArch_pos hpos q hq) w).mp (mem_filter.mp hw).2
    refine mem_filter.mpr ⟨mem_univ _, (isHidden_iff hpos _).mpr ⟨h1.1, ?_⟩⟩
    show w.1.val < h
    omega
  · have h1 := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, (isHidden_iff hpos _).mpr ⟨by omega, h1.2⟩⟩

/-- **Stage C, the upper bound of Proposition `app-prop:bottleneck`**: `K(θ) + S_head ≤ D_head`
at every parameter `θ` of the network, where `S_head` and `D_head` are the numbers of hidden
neurons and of parameters of the head. Here `σ(z) = z^r`, `r ≥ 1`, all widths are positive,
`d_h = 1`, and `d_q = 1` with `1 ≤ q < h`. -/
theorem lieRank_add_card_hidden_head_le {r : ℕ} (hr : 1 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (θ : (layered d False).Param) :
    ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (layered (headArch d q hqh) False).Hidden
      ≤ finrank ℝ (layered (headArch d q hqh) False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  rw [Graph.finrank_param_of_withoutBiases (withoutBiases _), Graph.card_hidden_eq_filter]
  have hE := card_edges_le d q hqh
  have hH := card_hidden_ge hpos q hq1 hqh
  by_cases hmod : q + 1 < h
  · have M := isPrivateModule_tail d hpos hlast hmod hdq
    have hK := Graph.lieRank_add_card_hidden_add_sum_val_le (G := layered d False) (ι := Unit)
      (B := fun _ => tail d q) (u := fun _ => bneck d hpos q hqh) (t := fun _ => outV d hpos)
      (fun _ => M) (r := r) (by omega) (fun _ b _ => withoutBiases d b)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) θ
    rw [Fintype.sum_unique, Graph.finrank_param_of_withoutBiases (withoutBiases d),
      Graph.card_hidden_eq_filter] at hK
    have hval := M.card_add_one_add_val
    have h1 : (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
        (layered d False).adj p.1 p.2 ∧ q < p.2.1.val).card
        ≤ ((layered d False).moduleEdges (tail d q)).card := by
      refine card_le_card fun p hp => ?_
      obtain ⟨hadj, hp2⟩ := (mem_filter.mp hp).2
      have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
      refine Graph.mem_moduleEdges.mpr ⟨hadj, ?_⟩
      by_cases hlt : p.2.1.val < h
      · exact Or.inr (mem_tail.mpr ⟨hp2, hlt⟩)
      · have := p.2.1.isLt
        exact Or.inl (mem_tail.mpr ⟨by omega, by omega⟩)
    have h2 : (tail d q).card + 1
        ≤ (univ.filter fun v : LayeredVertex d => q ≤ v.1.val ∧ v.1.val < h).card := by
      rw [← card_insert_of_notMem M.entry_notMem]
      refine card_le_card fun v hv => ?_
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨mem_univ _, le_refl q, hqh⟩
      · have := mem_tail.mp hv
        exact mem_filter.mpr ⟨mem_univ _, by omega, this.2⟩
    omega
  · have hqe : q + 1 = h := by omega
    have hK := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
      (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    rw [Graph.finrank_param_of_withoutBiases (withoutBiases d),
      Graph.card_hidden_eq_filter] at hK
    have h1 : (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
        (layered d False).adj p.1 p.2 ∧ q < p.2.1.val).card ≤ 1 := by
      refine (card_le_card (t := {((bneck d hpos q hqh, outV d hpos) :
        LayeredVertex d × LayeredVertex d)}) fun p hp => ?_).trans (card_singleton _).le
      obtain ⟨hadj, hp2⟩ := (mem_filter.mp hp).2
      have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
      have hlt := p.2.1.isLt
      have e1 : p.1.1.val = q := by omega
      have e2 : p.2.1.val = h := by omega
      have e1' : p.1.1 = ⟨q, by omega⟩ := Fin.ext e1
      have e2' : p.2.1 = Fin.last h := Fin.ext e2
      rw [mem_singleton]
      exact Prod.ext (eq_of_width_one e1 (by rw [e1']; exact hdq))
        (eq_of_width_one e2 (by rw [e2']; exact hlast))
    have h2 : 1 ≤ (univ.filter fun v : LayeredVertex d => q ≤ v.1.val ∧ v.1.val < h).card :=
      card_pos.mpr ⟨bneck d hpos q hqh, mem_filter.mpr ⟨mem_univ _, le_refl q, hqh⟩⟩
    omega

/-! ### Stage D: the theorem -/

/-- The lower bound for the head, with the lower bound of part (A) of Theorem `app-thm:monomial`
for the head `headArch d q hqh` as a hypothesis when `q ≥ 2`: there is a parameter of the head
with `K_head ≥ D_head - S_head`. For `q = 1` the head is linear and no hypothesis is used. -/
theorem exists_le_lieRank_headArch_of_le {r : ℕ} (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hlow : 2 ≤ q → ∃ θ : (layered (headArch d q hqh) False).Param,
      finrank ℝ (layered (headArch d q hqh) False).Param
        ≤ ((layered (headArch d q hqh) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden) :
    ∃ p : (layered (headArch d q hqh) False).Param,
      finrank ℝ (layered (headArch d q hqh) False).Param
        ≤ ((layered (headArch d q hqh) False).family (fun z => z ^ r) ∅).lieRank p
          + Fintype.card (layered (headArch d q hqh) False).Hidden := by
  by_cases hq2 : 2 ≤ q
  · exact hlow hq2
  · obtain rfl : q = 1 := by omega
    refine ⟨0, Nat.le_add_right_of_le ?_⟩
    refine Graph.finrank_le_lieRank_of_edges_from_inputs _ (withoutBiases _)
      (fun a v hav => ?_) (differentiable_pow r) 0
    have hav' : a.1.val + 1 = v.1.val := hav
    have := v.1.isLt
    exact (isInput_iff (headArch_pos hpos 1 hqh) a).mpr (by omega)

/-- The lower bound for the head: there is a parameter of the head with
`K_head ≥ D_head - S_head`. For `q ≥ 2` this is part (A) of Theorem `app-thm:monomial`; for
`q = 1` the head is linear. -/
theorem exists_le_lieRank_headArch {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h) (hdq : d ⟨q, by omega⟩ = 1)
    (hmin : ∀ ℓ : Fin (h + 1), ℓ.val < q → 2 ≤ d ℓ) :
    ∃ p : (layered (headArch d q hqh) False).Param,
      finrank ℝ (layered (headArch d q hqh) False).Param
        ≤ ((layered (headArch d q hqh) False).family (fun z => z ^ r) ∅).lieRank p
          + Fintype.card (layered (headArch d q hqh) False).Hidden :=
  exists_le_lieRank_headArch_of_le d hpos hq1 hqh fun hq2 =>
    exists_le_lieRank_monomial hr hq2 (headArch d q hqh) hdq (fun _ hℓ => hmin _ hℓ)

/-- Proposition `app-prop:bottleneck` with the lower bound of part (A) of Theorem
`app-thm:monomial` for the head `headArch d q hqh` as a hypothesis (used only when `q ≥ 2`).
Let `σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)` have positive widths,
`d_h = 1`, without biases, and `1 ≤ q < h` with `d_q = 1`. Then there is a real-analytic
function `g` on the parameter space, not identically zero, such that `K(θ) = D_head - S_head`
for every `θ` with `g(θ) ≠ 0`. -/
theorem monomial_partB_head_of_le {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1)
    (hlow : 2 ≤ q → ∃ θ : (layered (headArch d q hqh) False).Param,
      finrank ℝ (layered (headArch d q hqh) False).Param
        ≤ ((layered (headArch d q hqh) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden
          = finrank ℝ (layered (headArch d q hqh) False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  obtain ⟨p₀, hp₀⟩ := exists_le_lieRank_headArch_of_le d hpos hq1 hqh hlow
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_head (r := r) (by omega) d hpos hlast hq1 hqh hdq p₀
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := lieRank_add_card_hidden_head_le (r := r) (by omega) d hpos hlast hq1 hqh hdq θ
  have := hgK θ hθ
  omega

/-- **Proposition `app-prop:bottleneck` / part (B) of Theorem `app-thm:monomial`, `q ≥ 1`.**
Let `σ(z) = z^r` with an integer `r ≥ 2`, and let `d = (d_0, …, d_h)` have positive widths,
`d_h = 1`, without biases. Let `1 ≤ q < h` with `d_q = 1` and `d_ℓ ≥ 2` for `ℓ < q`. Then there
is a real-analytic function `g` on the parameter space, not identically zero, such that
`K(θ) = D_head - S_head` for every `θ` with `g(θ) ≠ 0`, where `D_head` and `S_head` are the
numbers of parameters and of hidden neurons of the head `(d_0, …, d_q)`. -/
theorem monomial_partB_head {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden
          = finrank ℝ (layered (headArch d q hqh) False).Param :=
  monomial_partB_head_of_le hr d hpos hlast hq1 hqh hdq fun hq2 =>
    exists_le_lieRank_monomial hr hq2 (headArch d q hqh) hdq (fun _ hℓ => hmin _ hℓ)

/-! ### The explicit formula -/

/-- The number of the edges out of a vertex is the width of the next layer. -/
theorem sum_adj {k : ℕ} (e : Fin (k + 1) → ℕ) (a : LayeredVertex e) :
    (∑ v : LayeredVertex e, if (layered e False).adj a v then 1 else 0)
      = if hl : a.1.val < k then e ⟨a.1.val + 1, by omega⟩ else 0 := by
  rw [Fintype.sum_sigma]
  split_ifs with hl
  · rw [Finset.sum_eq_single (⟨a.1.val + 1, by omega⟩ : Fin (k + 1))]
    · have hadj : ∀ i : Fin (e ⟨a.1.val + 1, by omega⟩),
          (layered e False).adj a ⟨⟨a.1.val + 1, by omega⟩, i⟩ := fun i => rfl
      simp [hadj]
    · intro ℓ _ hℓ
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hadj
      · have h1 : a.1.val + 1 = ℓ.val := hadj
        exact absurd (Fin.ext h1.symm) hℓ
      · rfl
    · intro hne; exact absurd (mem_univ _) hne
  · refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hadj
    · have h1 : a.1.val + 1 = ℓ.val := hadj
      have h2 := ℓ.isLt
      omega
    · rfl

/-- `D = ∑_{ℓ=1}^{k} d_ℓ d_{ℓ-1}` for the architecture `(d_0, …, d_k)` without biases. -/
theorem finrank_param {k : ℕ} (e : Fin (k + 1) → ℕ) :
    finrank ℝ (layered e False).Param = ∑ ℓ : Fin k, e ℓ.castSucc * e ℓ.succ := by
  rw [Graph.finrank_param_of_withoutBiases (withoutBiases e), Finset.card_filter,
    Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => sum_adj e a, Fintype.sum_sigma,
    Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Finset.sum_const_zero, add_zero,
    Fin.val_castSucc, Fin.is_lt]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  refine (Finset.sum_congr rfl fun x _ => (show _ = e ℓ.succ from rfl)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `∑_{ℓ=1}^{q} d_ℓ d_{ℓ-1} = 1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1) + ∑_{ℓ=1}^{q-1} d_ℓ` if
`d_q = 1` (Corollary `app-cor:bottleneck`). -/
theorem sum_mul_eq {q : ℕ} (hq1 : 1 ≤ q) (e : Fin (q + 1) → ℕ) (hpos : ∀ ℓ, 0 < e ℓ)
    (hlast : e (Fin.last q) = 1) :
    ∑ ℓ : Fin q, e ℓ.castSucc * e ℓ.succ
      = 1 + ∑ ℓ : Fin q, e ℓ.succ * (e ℓ.castSucc - 1)
        + ∑ ℓ : Fin (q + 1), if 0 < ℓ.val ∧ ℓ.val < q then e ℓ else 0 := by
  have h1 : ∀ ℓ : Fin q, e ℓ.castSucc * e ℓ.succ
      = e ℓ.succ * (e ℓ.castSucc - 1) + e ℓ.succ := fun ℓ => by
    obtain ⟨m, hm⟩ : ∃ m, e ℓ.castSucc = m + 1 :=
      ⟨e ℓ.castSucc - 1, by have := hpos ℓ.castSucc; omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring
  have h2 : ∑ ℓ : Fin q, e ℓ.succ
      = 1 + ∑ ℓ : Fin (q + 1), if 0 < ℓ.val ∧ ℓ.val < q then e ℓ else 0 := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := q' + 1), Fin.sum_univ_castSucc (n := q')]
    simp [hlast]
    ring
  rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, Finset.sum_add_distrib, h2]
  ring

/-- Part (B) of Theorem `app-thm:monomial`, `q ≥ 1`, with the lower bound of part (A) for the
head `headArch d q hqh` as a hypothesis (used only when `q ≥ 2`). -/
theorem monomial_partB_of_le {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1)
    (hlow : 2 ≤ q → ∃ θ : (layered (headArch d q hqh) False).Param,
      finrank ℝ (layered (headArch d q hqh) False).Param
        ≤ ((layered (headArch d q hqh) False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := by
  obtain ⟨g, hg, hg0, hgK⟩ := monomial_partB_head_of_le hr d hpos hlast hq1 hqh hdq hlow
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  have h1 := hgK θ hθ
  rw [finrank_param, card_hidden (headArch_pos hpos q hqh),
    sum_mul_eq hq1 (headArch d q hqh) (headArch_pos hpos q hqh) hdq] at h1
  have h2 : (∑ ℓ : Fin q, headArch d q hqh ℓ.succ * (headArch d q hqh ℓ.castSucc - 1))
      = ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := rfl
  omega

/-- **Part (B) of Theorem `app-thm:monomial`, `q ≥ 1`** (Proposition `app-prop:bottleneck` and
Corollary `app-cor:bottleneck`). Let `σ(z) = z^r` with an integer `r ≥ 2`, and let
`d = (d_0, …, d_h)` have positive widths, `d_h = 1`, without biases. Let `1 ≤ q < h` be the
smallest index with `d_q = 1`. Then there is a real-analytic function `g` on the parameter
space, not identically zero, such that `K(θ) = 1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)` for every `θ`
with `g(θ) ≠ 0`. -/
theorem monomial_partB {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) :=
  monomial_partB_of_le hr d hpos hlast hq1 hqh hdq fun hq2 =>
    exists_le_lieRank_monomial hr hq2 (headArch d q hqh) hdq (fun _ hℓ => hmin _ hℓ)

end layered

end ConservationLaws
