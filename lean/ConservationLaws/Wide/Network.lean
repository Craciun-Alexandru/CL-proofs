/-
Proposition `prop:wide`: the network `(1, m, 1)` without biases, with the activation
`σ(z) = z² + z`, has full Lie rank `2m` at every parameter with `a = 0` and distinct nonzero
`w_1, …, w_m`.

The parameter of the network is `θ = (w_k, a_k)_k`, `w_k` the weight of the edge from the input
to the hidden neuron `k`, `a_k` the weight from this neuron to the output (`coords`). The
network is `f_θ(x) = ∑_k a_k σ(w_k x) = A x² + B x`, so that the generators of its Lie algebra are
`∇_θ f_θ(x) = x² X + x Y` (`coords_field`, from the gradient formula `weight_field`). The
Lie algebra they generate contains `X` and `Y` (`lieSpan_fieldX_fieldY`, inputs `x = ±1`), and
`Fields.lean` gives the rank (`lieDim_eq_of_mem`).

* `lieRank_eq_finrank`: **Proposition `prop:wide`**, `K(θ) = 2m` at such a parameter;
* `exists_lieRank_eq_finrank`: full rank at some parameter, the case `d = (1, m, 1)`,
  `σ(z) = z² + z` of `AnalyticStatement.polyTwoPowers`.
-/
import ConservationLaws.Wide.Fields
import ConservationLaws.Backprop
import ConservationLaws.BottleneckLayered
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Wide

open Module VectorField Graph
open scoped Classical ContDiff

variable {m : ℕ}

/-- The architecture `(1, m, 1)`. -/
abbrev dims (m : ℕ) : Fin 3 → ℕ := ![1, m, 1]

/-- The network `(1, m, 1)` without biases. -/
abbrev net (m : ℕ) : Graph (LayeredVertex (dims m)) := layered (dims m) False

/-- The activation `σ(z) = z² + z`. -/
noncomputable def act2 : ℝ → ℝ := fun z => z ^ 2 + z

/-- The input vertex. -/
def vIn : LayeredVertex (dims m) := ⟨0, ⟨0, by simp⟩⟩

/-- The hidden neuron `k`. -/
def vHid (k : Fin m) : LayeredVertex (dims m) := ⟨1, k⟩

/-- The output vertex. -/
def vOut : LayeredVertex (dims m) := ⟨2, ⟨0, by simp⟩⟩

theorem dims_pos (hm : 0 < m) (ℓ : Fin 3) : 0 < dims m ℓ := by
  fin_cases ℓ <;> simp [hm]

theorem eq_vOut {t : LayeredVertex (dims m)} (ht : t.1.val = 2) : t = vOut := by
  rcases t with ⟨ℓ, j⟩
  obtain rfl : ℓ = 2 := Fin.ext ht
  have : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
  subst this
  rfl

theorem isInput_vIn : (net m).IsInput vIn := fun a ha => by
  have : a.1.val + 1 = 0 := ha
  omega

/-- The input of the network, as an element of its input type. -/
def xIn : (net m).Input := ⟨vIn, isInput_vIn⟩

theorem adj_vIn_vHid (k : Fin m) : (net m).adj vIn (vHid k) := rfl

theorem adj_vHid_vOut (k : Fin m) : (net m).adj (vHid k) vOut := rfl

theorem output_eq (hm : 0 < m) (o : (net m).Output) : (o : LayeredVertex (dims m)) = vOut :=
  eq_vOut ((layered.isOutput_iff (dims_pos hm) (by norm_num) _).mp o.2)

theorem deriv_act2 (z : ℝ) : deriv act2 z = 2 * z + 1 := by
  have h : HasDerivAt act2 (2 * z + 1) z := by
    have := (hasDerivAt_pow 2 z).add (hasDerivAt_id' z)
    convert this using 1
    · funext y; rfl
    · norm_num
  exact h.deriv

theorem analytic_act2 : AnalyticOnNhd ℝ act2 Set.univ := fun z _ => by
  unfold act2
  exact (analyticAt_id.pow 2).add analyticAt_id

theorem pre_vHid (θ : (net m).Param) (x : (net m).Input → ℝ) (k : Fin m) :
    (net m).pre act2 θ x (vHid k) = weight θ vIn (vHid k) * x xIn := by
  show (layered (dims m) False).pre act2 θ x ⟨1, k⟩ = _
  rw [layered.pre_eq_layer act2 θ x (ℓ' := 0) (ℓ := 1) rfl k]
  rw [bias_of_not_biased θ (fun h => h.1), add_zero]
  rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin (dims m 0))
    (fun j _ hj => absurd (Fin.ext (by have := j.isLt; simp at this; omega)) hj)
    (fun h => absurd (Finset.mem_univ _) h)]
  exact congrArg (weight θ vIn (vHid k) * ·) (Graph.act_of_isInput act2 θ x isInput_vIn)

theorem back_vHid (hm : 0 < m) (θ : (net m).Param) (x : (net m).Input → ℝ)
    (o : (net m).Output) (k : Fin m) :
    (net m).back act2 θ x o (vHid k)
      = (2 * (weight θ vIn (vHid k) * x xIn) + 1) * weight θ (vHid k) vOut := by
  have ho := output_eq hm o
  rw [Graph.back_eq act2 θ x (by rw [ho]; intro h; cases h), deriv_act2, pre_vHid]
  congr 1
  rw [Finset.sum_eq_single vOut]
  · rw [← ho, Graph.back_self, mul_one]
  · intro t _ ht
    by_cases h : (net m).adj (vHid k) t
    · exact absurd (eq_vOut (by have : 1 + 1 = t.1.val := h; omega)) ht
    · rw [weight_of_not_adj θ h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem act_vHid (θ : (net m).Param) (x : (net m).Input → ℝ) (k : Fin m) :
    (net m).act act2 θ x (vHid k) = act2 (weight θ vIn (vHid k) * x xIn) := by
  rw [Graph.act_of_not_isInput act2 θ x (fun h => h vIn (adj_vIn_vHid k)), pre_vHid]

/-- The coordinates `(w_k, a_k)` of a parameter of the network: `w_k` is the weight of the
edge from the input to the hidden neuron `k`, `a_k` the weight from this neuron to the
output. -/
noncomputable def coords : (net m).Param →L[ℝ] Space m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ k => ![weight θ vIn (vHid k), weight θ (vHid k) vOut]
      map_add' := fun θ ξ => by funext k i; fin_cases i <;> simp
      map_smul' := fun c θ => by funext k i; fin_cases i <;> simp }

@[simp] theorem coords_apply (θ : (net m).Param) (k : Fin m) :
    coords θ k = ![weight θ vIn (vHid k), weight θ (vHid k) vOut] := rfl

/-- The model fields: `x² X + x Y`, the gradient of `f_θ(x) = A x² + B x`. -/
noncomputable def modelGens (p : ((net m).Input → ℝ) × (net m).Output) : Space m → Space m :=
  fun θ => (p.1 xIn) ^ 2 • fieldX θ + (p.1 xIn) • fieldY θ

theorem coords_field (hm : 0 < m) (p : ((net m).Input → ℝ) × (net m).Output)
    (θ : (net m).Param) :
    coords (((net m).family act2 ∅).gens p θ) = modelGens p (coords θ + 0) := by
  have hσ : Differentiable ℝ act2 := fun z => (analytic_act2 z trivial).differentiableAt
  have ho := output_eq hm p.2
  funext k i
  simp only [coords_apply, Family.gens, add_zero, modelGens, Pi.add_apply, Pi.smul_apply,
    fieldX, fieldY, diag, MvPolynomial.polyEval_apply]
  rw [weight_field hσ, weight_field hσ]
  simp only [adj_vIn_vHid k, adj_vHid_vOut k, ↓reduceIte]
  rw [back_vHid hm, Graph.act_of_isInput act2 θ p.1 isInput_vIn, act_vHid, ← ho, Graph.back_self]
  fin_cases i <;> simp [Xp, Yp, act2, xIn] <;> ring

theorem lieSpan_fieldX_fieldY (hm : 0 < m) :
    LieSpan (modelGens (m := m)) fieldX ∧ LieSpan (modelGens (m := m)) fieldY := by
  set o : (net m).Output := ⟨vOut, (layered.isOutput_iff (dims_pos hm) (by norm_num) _).mpr rfl⟩
  have h1 := LieSpan.gen (B := modelGens (m := m)) (fun _ => 1, o)
  have h2 := LieSpan.gen (B := modelGens (m := m)) (fun _ => -1, o)
  constructor
  · convert ((h1.add h2).smul (1 / 2)) using 1
    funext θ; simp [modelGens]; module
  · convert ((h1.add (h2.smul (-1))).smul (1 / 2)) using 1
    funext θ; simp [modelGens]; module

theorem contDiff_modelGens (p : ((net m).Input → ℝ) × (net m).Output) :
    ContDiff ℝ ∞ (modelGens p) := by
  unfold modelGens fieldX fieldY
  exact ((contDiff_diag (MvPolynomial.contDiff_polyEval _)).const_smul _).add
    ((contDiff_diag (MvPolynomial.contDiff_polyEval _)).const_smul _)

theorem finrank_param_net : finrank ℝ (net m).Param = 2 * m := by
  rw [layered.finrank_param, Fin.sum_univ_two]
  show 1 * m + m * 1 = 2 * m
  ring

theorem lieRank_net (θ : (net m).Param) (ha : ∀ k, weight θ (vHid k) vOut = 0)
    (hinj : Function.Injective fun k => weight θ vIn (vHid k))
    (h0 : ∀ k, weight θ vIn (vHid k) ≠ 0) :
    ((net m).family act2 ∅).lieRank θ = finrank ℝ (net m).Param := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have := Submodule.finrank_le (((net 0).family act2 ∅).lieEval θ)
    unfold Family.lieRank
    rw [finrank_param_net] at this ⊢
    omega
  rw [Family.lieRank_eq]
  have hup : lieDim ((net m).family act2 ∅).gens θ ≤ finrank ℝ (net m).Param :=
    Submodule.finrank_le (lieEval ((net m).family act2 ∅).gens θ)
  have hB : ∀ p, ContDiff ℝ ∞ (((net m).family act2 ∅).gens p) := fun p =>
    (net m).contDiff_field analytic_act2 p.1 p.2
  have hle : lieDim (modelGens (m := m)) (coords θ + 0) ≤ lieDim ((net m).family act2 ∅).gens θ :=
    lieDim_le_of_related (B := ((net m).family act2 ∅).gens) (B' := modelGens) coords 0
    hB contDiff_modelGens (coords_field hm) θ
  have hX := lieSpan_fieldX_fieldY hm
  rw [add_zero, lieDim_eq_of_mem hX.1 hX.2 (θ := coords θ) (fun k => by simp [ha k])
    (fun k l hkl => hinj (by simpa using hkl)) (fun k => by simpa using h0 k), finrank_space,
    ← finrank_param_net] at hle
  exact le_antisymm hup hle

/-- **Proposition `prop:wide`.** For the network `(1, m, 1)` without biases and with the
activation `σ(z) = z² + z`, the Lie rank is full, `K(θ) = 2m`, at every parameter whose
output weights `a_k` vanish and whose input weights `w_1, …, w_m` are distinct and nonzero. -/
theorem lieRank_eq_finrank (θ : (layered ![1, m, 1] False).Param)
    (ha : ∀ k, weight θ (vHid k) vOut = 0)
    (hinj : Function.Injective fun k => weight θ vIn (vHid k))
    (h0 : ∀ k, weight θ vIn (vHid k) ≠ 0) :
    ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).lieRank θ
      = finrank ℝ (layered ![1, m, 1] False).Param :=
  lieRank_net θ ha hinj h0

/-- The parameter with `w_k = k` (`k = 1, …, m`) and `a_k = 0`. -/
noncomputable def θstar : (net m).Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => if e.1.1.1.val = 0 then (e.1.2.2.val : ℝ) + 1 else 0
    | Sum.inr _ => 0

theorem weight_θstar_in (k : Fin m) : weight (θstar (m := m)) vIn (vHid k) = (k : ℝ) + 1 := by
  unfold weight
  simp only [adj_vIn_vHid k, ↓reduceDIte]
  simp [θstar, vIn, vHid]

theorem weight_θstar_out (k : Fin m) : weight (θstar (m := m)) (vHid k) vOut = 0 := by
  unfold weight
  simp only [adj_vHid_vOut k, ↓reduceDIte]
  simp [θstar, vHid]

/-- **Proposition `prop:wide`, generic full rank**: the network `(1, m, 1)` without biases and
with `σ(z) = z² + z` has full Lie rank at some parameter. This is the case `d = (1, m, 1)`,
`σ(z) = z² + z` of the statement `AnalyticStatement.polyTwoPowers` (`FullRankScalar False σ`). -/
theorem exists_lieRank_eq_finrank (m : ℕ) :
    ∃ θ : (layered ![1, m, 1] False).Param,
      ((layered ![1, m, 1] False).family (fun z => z ^ 2 + z) ∅).lieRank θ
        = finrank ℝ (layered ![1, m, 1] False).Param := by
  refine ⟨θstar, lieRank_eq_finrank _ (fun k => weight_θstar_out k) ?_ ?_⟩
  · intro k l hkl
    simp only [weight_θstar_in, add_left_inj, Nat.cast_inj] at hkl
    exact Fin.ext hkl
  · intro k
    rw [weight_θstar_in]
    positivity

end Wide

end ConservationLaws
