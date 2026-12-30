/-
Tools for the existence part of Lemma `app-lem:goodopen` (sections/appendix/g-other.tex): a
good point is built level by level.

* `Graph.ofWeightsBiases`: the parameter with prescribed weights and biases.
* `layered.pre_congr_of_le`: the pre-activations of the layers `≤ M` depend only on the weights
  and biases into these layers.
* `IsGoodUpTo.tau_lt`, `IsGoodUpTo.analyticAt_pre_of_lt`: zeros increase along the layers, and
  the pre-activations are analytic after the zeros of the layers below.
* `IsGoodUpTo.extend`: adding a good level `H` to a tuple good up to `H - 1`, after changing the
  parameters into the layer `H` and shrinking `ω`.
* `exists_level`: the one-variable construction of a level. Given `F` (the active part
  `s v_{k*}` of the neuron of the layer below which switches on last, at `α`) and a positive
  `F₂` (`1`, or the active part of a second neuron which switched on before `α`), the functions
  `F^r - (F(c)/F₂(c))^r F₂^r`, `c` slightly after `α`, have a simple zero at `c` and are positive
  after `c`. This replaces the paper's choice of values `ρ_j` off the critical values of `Q`.
-/
import ConservationLaws.Power.Good
import ConservationLaws.Narrow

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology Classical
open Finset Set Filter

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The parameter with prescribed weights `w` and biases `b`. -/
noncomputable def ofWeightsBiases (w : V → V → ℝ) (b : V → ℝ) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => w e.1.1 e.1.2
    | Sum.inr v => b v.1

theorem weight_ofWeightsBiases (w : V → V → ℝ) (b : V → ℝ) (a v : V) :
    weight (ofWeightsBiases (G := G) w b) a v = if G.adj a v then w a v else 0 := by
  unfold weight
  split_ifs <;> simp [ofWeightsBiases]

theorem bias_ofWeightsBiases (w : V → V → ℝ) (b : V → ℝ) (v : V) :
    bias (ofWeightsBiases (G := G) w b) v = if G.biased v then b v else 0 := by
  unfold bias
  split_ifs <;> simp [ofWeightsBiases]

end Graph

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The pre-activations of the layers `≤ M` only depend on the weights and biases into these
layers. -/
theorem pre_congr_of_le (σ : ℝ → ℝ) {θ θ' : (layered d wb).Param} (M : ℕ)
    (hw : ∀ a v : LayeredVertex d, v.1.val ≤ M → Graph.weight θ' a v = Graph.weight θ a v)
    (hb : ∀ v : LayeredVertex d, v.1.val ≤ M → Graph.bias θ' v = Graph.bias θ v)
    (x : (layered d wb).Input → ℝ) :
    ∀ v : LayeredVertex d, v.1.val ≤ M → (layered d wb).pre σ θ' x v = (layered d wb).pre σ θ x v := by
  intro v
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    intro hv
    rw [Graph.pre_eq_sum_ite, Graph.pre_eq_sum_ite, hb v hv]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hadj : (layered d wb).adj a v
    · have ha : a.1.val ≤ M := by have := (adj_iff (withBias := wb)).mp hadj; omega
      simp only [hadj, ↓reduceIte, hw a v hv, Graph.act, ih a hadj ha]
    · simp only [hadj, ↓reduceIte]

end layered

namespace Power

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}
variable {σ : ℝ → ℝ} {z0 s : ℝ} {θ : (layered d wb).Param} {x0 e : (layered d wb).Input → ℝ}
  {ω : ℝ} {τ : LayeredVertex d → ℝ} {H : ℕ}

/-- The zeros increase along the layers. -/
theorem IsGoodUpTo.tau_lt (hd : ∀ ℓ, 0 < d ℓ) (hG : IsGoodUpTo H σ z0 s θ x0 e ω τ) :
    ∀ a v : LayeredVertex d, 0 < a.1.val → a.1.val < v.1.val → v.1.val < H → τ a < τ v := by
  suffices hn : ∀ n, ∀ a v : LayeredVertex d, 0 < a.1.val → a.1.val + 1 + n = v.1.val →
      v.1.val < H → τ a < τ v by
    intro a v h1 h2 h3
    exact hn (v.1.val - a.1.val - 1) a v h1 (by omega) h3
  intro n
  induction n with
  | zero => intro a v h1 h2 h3; exact hG.mono a v h1 (by omega) h3
  | succ n ih =>
    intro a v h1 h2 h3
    let b : LayeredVertex d := ⟨⟨a.1.val + 1, by have := v.1.isLt; omega⟩, ⟨0, hd _⟩⟩
    have hab : τ a < τ b := hG.mono a b h1 rfl (by simp [b]; omega)
    exact lt_trans hab (ih b v (by simp [b]) (by simp [b]; omega) h3)

/-- After the zeros of the layers below `v`, the pre-activation of `v` is analytic along the
line. -/
theorem IsGoodUpTo.analyticAt_pre_of_lt (hG : IsGoodUpTo H σ z0 s θ x0 e ω τ)
    (han : ∀ z, z ∉ ({z0} : Set ℝ) → AnalyticAt ℝ σ z) (hd : ∀ ℓ, 0 < d ℓ)
    (v : LayeredVertex d) (hv : v.1.val ≤ H) {t : ℝ}
    (ht : ∀ a : LayeredVertex d, 0 < a.1.val → a.1.val < v.1.val → τ a < t) (htω : t ≤ ω) :
    AnalyticAt ℝ (fun t => (layered d wb).pre σ θ (x0 + t • e) v) t :=
  Graph.analyticAt_pre_line han (fun a : LayeredVertex d => a.1.val < v.1.val)
    (fun a b hab hb => by have := (layered.adj_iff (withBias := wb)).mp hab; omega)
    (fun a ha hQ hz => by
      have h0 := ((layered.isHidden_iff hd a).mp ha).1
      have := hG.pos a h0 (by omega) t (ht a h0 hQ) htω
      rw [Set.mem_singleton_iff.mp hz, sub_self, mul_zero] at this
      exact lt_irrefl _ this) v
    (fun a hav => by have := (layered.adj_iff (withBias := wb)).mp hav; omega)

/-- **Adding a level.** If `(θ, x₀, e, ω)` is good up to `H - 1`, `θ'` has the same
pre-activations below `H`, `ω' ≤ ω` lies after the old zeros, and the neurons of the layer `H`
switch on at simple zeros `c v < ω'`, after the zeros of the layer `H - 1`, pairwise distinct,
and stay on up to `ω'`, then `(θ', x₀, e, ω')` is good up to `H`. -/
theorem IsGoodUpTo.extend (hG : IsGoodUpTo H σ z0 s θ x0 e ω τ) {θ' : (layered d wb).Param}
    {ω' : ℝ}
    (hagree : ∀ (x : (layered d wb).Input → ℝ) (v : LayeredVertex d), v.1.val < H →
      (layered d wb).pre σ θ' x v = (layered d wb).pre σ θ x v)
    (hω : ω' ≤ ω) (hold : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < H → τ v < ω')
    (c : LayeredVertex d → ℝ)
    (hnew : ∀ v : LayeredVertex d, v.1.val = H → c v < ω' ∧
      (layered d wb).pre σ θ' (x0 + c v • e) v = z0 ∧
      0 < s * deriv (fun t => (layered d wb).pre σ θ' (x0 + t • e) v) (c v) ∧
      ∀ t, c v < t → t ≤ ω' → 0 < s * ((layered d wb).pre σ θ' (x0 + t • e) v - z0))
    (hmono : ∀ a v : LayeredVertex d, 0 < a.1.val → a.1.val + 1 = v.1.val → v.1.val = H →
      τ a < c v)
    (hinj : ∀ a v : LayeredVertex d, a.1 = v.1 → a.1.val = H → a ≠ v → c a ≠ c v) :
    IsGoodUpTo (H + 1) σ z0 s θ' x0 e ω' (fun v => if v.1.val = H then c v else τ v) := by
  have hline : ∀ v : LayeredVertex d, v.1.val < H →
      (fun t : ℝ => (layered d wb).pre σ θ' (x0 + t • e) v)
        = fun t : ℝ => (layered d wb).pre σ θ (x0 + t • e) v :=
    fun v hv => funext fun t => hagree _ v hv
  refine ⟨fun v h1 h2 => ?_, fun v h1 h2 => ?_, fun v h1 h2 => ?_, fun v h1 h2 t ht htω => ?_,
    fun a v h1 h2 h3 => ?_, fun a v h1 h2 h3 h4 => ?_⟩
  · by_cases hv : v.1.val = H
    · simp only [hv, ↓reduceIte]; exact (hnew v hv).1
    · simp only [hv, ↓reduceIte]; exact hold v h1 (by omega)
  · by_cases hv : v.1.val = H
    · simp only [hv, ↓reduceIte]; exact (hnew v hv).2.1
    · simp only [hv, ↓reduceIte]; rw [hagree _ v (by omega)]; exact hG.zero v h1 (by omega)
  · by_cases hv : v.1.val = H
    · simp only [hv, ↓reduceIte]; exact (hnew v hv).2.2.1
    · simp only [hv, ↓reduceIte]; rw [hline v (by omega)]; exact hG.deriv_pos v h1 (by omega)
  · by_cases hv : v.1.val = H
    · simp only [hv, ↓reduceIte] at ht; exact (hnew v hv).2.2.2 t ht htω
    · simp only [hv, ↓reduceIte] at ht
      rw [hagree _ v (by omega)]
      exact hG.pos v h1 (by omega) t ht (le_trans htω hω)
  · have ha : a.1.val ≠ H := by omega
    simp only [ha, ↓reduceIte]
    by_cases hv : v.1.val = H
    · simp only [hv, ↓reduceIte]; exact hmono a v h1 h2 hv
    · simp only [hv, ↓reduceIte]; exact hG.mono a v h1 h2 (by omega)
  · have hv : v.1.val = a.1.val := by rw [h1]
    by_cases ha : a.1.val = H
    · simp only [ha, hv, ↓reduceIte]; exact hinj a v h1 ha h4
    · simp only [ha, hv, ↓reduceIte]; exact hG.inj a v h1 h2 (by omega) h4

/-- **The one-variable construction of a level.** Let `F`, `F₂` be analytic at `α`, with
`F(α) = 0 < F'(α)` and `F₂(α) > 0`. Then there is `δ > 0` with `α + δ ≤ ω` such that for every
`c ∈ (α, α + δ)` the function `φ_c = F^r - (F(c)/F₂(c))^r F₂^r` vanishes at `c`, has a positive
derivative there, and is positive on `(c, α + δ]`. -/
theorem exists_level {F F2 : ℝ → ℝ} {α ω r : ℝ} (hr : 0 < r) (hαω : α < ω)
    (hF : AnalyticAt ℝ F α) (hF2 : AnalyticAt ℝ F2 α) (hF0 : F α = 0) (hFd : 0 < deriv F α)
    (hF2pos : 0 < F2 α) :
    ∃ δ > 0, α + δ ≤ ω ∧ ∀ c ∈ Ioo α (α + δ),
      F c ^ r - (F c / F2 c) ^ r * F2 c ^ r = 0 ∧
      0 < deriv (fun t => F t ^ r - (F c / F2 c) ^ r * F2 t ^ r) c ∧
      ∀ t ∈ Ioc c (α + δ), 0 < F t ^ r - (F c / F2 c) ^ r * F2 t ^ r := by
  set R : ℝ → ℝ := fun t => F t / F2 t with hR
  have hRa : AnalyticAt ℝ R α := hF.div hF2 hF2pos.ne'
  have hRd : deriv R α = deriv F α / F2 α := by
    have h2 : HasDerivAt R _ α :=
      (hF.differentiableAt.hasDerivAt).div (hF2.differentiableAt.hasDerivAt) hF2pos.ne'
    rw [h2.deriv, hF0]
    field_simp
    ring
  have hRd0 : 0 < deriv R α := by rw [hRd]; exact div_pos hFd hF2pos
  have hev : ∀ᶠ t in 𝓝 α, AnalyticAt ℝ R t ∧ AnalyticAt ℝ F2 t ∧ 0 < F2 t ∧ 0 < deriv R t :=
    hRa.eventually_analyticAt.and (hF2.eventually_analyticAt.and
      ((hF2.continuousAt.eventually (lt_mem_nhds hF2pos)).and
        (hRa.deriv.continuousAt.eventually (lt_mem_nhds hRd0))))
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp hev
  set δ := min (ε / 2) (ω - α) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hP : ∀ t ∈ Icc α (α + δ), AnalyticAt ℝ R t ∧ AnalyticAt ℝ F2 t ∧ 0 < F2 t ∧
      0 < deriv R t := by
    intro t ht
    apply hεP
    rw [Real.dist_eq, abs_lt]
    have : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [ht.1, ht.2]
  have hmono : StrictMonoOn R (Icc α (α + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hP t ht).1.continuousAt.continuousWithinAt) fun t ht => ?_
    exact (hP t (interior_subset ht)).2.2.2
  have hR0 : R α = 0 := by simp [hR, hF0]
  have hRpos : ∀ t ∈ Ioc α (α + δ), 0 < R t := fun t ht => by
    rw [← hR0]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨ht.1.le, ht.2⟩ ht.1
  have hid : ∀ t ∈ Ioc α (α + δ), F t ^ r = R t ^ r * F2 t ^ r := fun t ht => by
    have hF2t := (hP t ⟨ht.1.le, ht.2⟩).2.2.1
    rw [← Real.mul_rpow (hRpos t ht).le hF2t.le]
    simp only [hR]
    rw [div_mul_cancel₀ _ hF2t.ne']
  refine ⟨δ, hδ0, by linarith [min_le_right (ε / 2) (ω - α)], fun c hc => ?_⟩
  have hcI : c ∈ Ioc α (α + δ) := ⟨hc.1, hc.2.le⟩
  have hFc : F c / F2 c = R c := rfl
  rw [hFc]
  refine ⟨by rw [hid c hcI]; ring, ?_, fun t ht => ?_⟩
  · -- the derivative at `c`
    have heq : (fun t => F t ^ r - R c ^ r * F2 t ^ r)
        =ᶠ[𝓝 c] fun t => F2 t ^ r * (R t ^ r - R c ^ r) := by
      filter_upwards [Ioo_mem_nhds hc.1 hc.2] with t ht
      rw [hid t ⟨ht.1, ht.2.le⟩]; ring
    have hPc := hP c ⟨hc.1.le, hc.2.le⟩
    have hd1 := (hPc.2.1.differentiableAt.hasDerivAt).rpow_const (p := r)
      (Or.inl hPc.2.2.1.ne')
    have hd2 := ((hPc.1.differentiableAt.hasDerivAt).rpow_const (p := r)
      (Or.inl (hRpos c hcI).ne')).sub_const (R c ^ r)
    have hd3 : HasDerivAt (fun t => F2 t ^ r * (R t ^ r - R c ^ r)) _ c := hd1.mul hd2
    rw [heq.deriv_eq, hd3.deriv, sub_self, mul_zero, zero_add]
    exact mul_pos (Real.rpow_pos_of_pos hPc.2.2.1 r)
      (mul_pos (mul_pos hPc.2.2.2 hr) (Real.rpow_pos_of_pos (hRpos c hcI) _))
  · have hct : R c < R t := hmono ⟨hc.1.le, hc.2.le⟩ ⟨by linarith [ht.1, hc.1], ht.2⟩ ht.1
    have htI : t ∈ Ioc α (α + δ) := ⟨by linarith [ht.1, hc.1], ht.2⟩
    rw [hid t htI]
    have := Real.rpow_lt_rpow (hRpos c hcI).le hct hr
    have hF2t := (hP t ⟨htI.1.le, htI.2⟩).2.2.1
    nlinarith [Real.rpow_pos_of_pos hF2t r]

end Power

end ConservationLaws
