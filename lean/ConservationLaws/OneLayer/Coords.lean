/-
The two-layer network with biases `f_θ(x) = ∑_k a_k σ(⟨w_k, x⟩ + b_k) + b_0`, `x ∈ ℝ^{d_0}`,
in coordinates (setting of Proposition `prop:onelayer`).

The network is `layered D True` with `D = (d_0, m, 1)`. The coordinates of a parameter `θ` are
`w_{k,i} = θ (iW k i)`, `b_k = θ (iB k)`, `a_k = θ (iA k)` and `b_0 = θ iO`
(`index_cases`: there are no others). The output vertex carries the bias `b_0`.

* `OneLayer.dpre_out_eq`: the variation of the output in the direction `ξ` is
  `∑_k [ξ_{a_k} σ(u_k) + a_k σ'(u_k) (⟨ξ_{w_k}, x⟩ + ξ_{b_k})] + ξ_{b_0}`, with
  `u_k = ⟨w_k, x⟩ + b_k`.
* `OneLayer.law_coord`: hence a conservation law `H` satisfies, at every `θ ∈ U` and every `x`,
  `∑_k [∂_{a_k} H σ(u_k) + a_k σ'(u_k) F_k(x)] + ∂_{b_0} H = 0`,
  `F_k(x) = ⟨∇_{w_k} H, x⟩ + ∂_{b_k} H`.
-/
import ConservationLaws.TwoLayer.Resonant
import ConservationLaws.NonPoly.LawSplit
import ConservationLaws.DagRank

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace OneLayer

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set TwoLayer

variable {D : Fin 3 → ℕ} (hd : ∀ ℓ, 0 < D ℓ)

theorem input_layer (hd : ∀ ℓ, 0 < D ℓ) (i : (layered D True).Input) : i.1.1.val = 0 :=
  (layered.isInput_iff hd i.1).mp i.2

/-- The coordinate `w_{k,i}`: the weight of the edge from the input `i` to the hidden neuron
`k`. -/
def iW (k : Fin (D 1)) (i : (layered D True).Input) : (layered D True).Index :=
  Sum.inl ⟨(i.1, ⟨1, k⟩), by
    show i.1.1.val + 1 = (1 : Fin 3).val
    rw [input_layer hd i]
    rfl⟩

/-- The coordinate `b_k`: the bias of the hidden neuron `k`. -/
def iB (k : Fin (D 1)) : (layered D True).Index :=
  Sum.inr ⟨⟨1, k⟩, trivial, ⟨0, ⟨0, hd 0⟩⟩, rfl⟩

/-- The coordinate `a_k`: the weight of the edge from the hidden neuron `k` to the output. -/
def iA (k : Fin (D 1)) : (layered D True).Index :=
  Sum.inl ⟨(⟨1, k⟩, outV hd), rfl⟩

/-- The coordinate `b_0`: the bias of the output. -/
def iO : (layered D True).Index :=
  Sum.inr ⟨outV hd, trivial, ⟨1, ⟨0, hd 1⟩⟩, rfl⟩

/-- The pre-activation `u_k(x) = ⟨w_k, x⟩ + b_k` of the hidden neuron `k`, for any vector of
coordinates `θ`. For `θ = ∇H` it is the function `F_k(x) = ⟨∇_{w_k} H, x⟩ + ∂_{b_k} H`. -/
noncomputable def u (θ : (layered D True).Param) (k : Fin (D 1))
    (x : (layered D True).Input → ℝ) : ℝ :=
  ∑ i, θ (iW hd k i) * x i + θ (iB hd k)

/-! ### Distinct coordinates -/

theorem iW_inj {k k' : Fin (D 1)} {i i' : (layered D True).Input} :
    iW hd k i = iW hd k' i' ↔ k = k' ∧ i = i' := by
  constructor
  · intro h
    simp only [iW, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, Sigma.mk.inj_iff,
      heq_eq_eq, true_and] at h
    exact ⟨h.2, Subtype.ext h.1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem iB_inj {k k' : Fin (D 1)} : iB hd k = iB hd k' ↔ k = k' := by
  constructor
  · intro h
    simp only [iB, Sum.inr.injEq, Subtype.ext_iff, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h
    exact h
  · rintro rfl
    rfl

theorem iA_inj {k k' : Fin (D 1)} : iA hd k = iA hd k' ↔ k = k' := by
  constructor
  · intro h
    have h1 := congrArg (fun e : (layered D True).Edge => e.1.1) (Sum.inl.inj h)
    simpa using h1
  · rintro rfl
    rfl

theorem iW_ne_iB (k j : Fin (D 1)) (i : (layered D True).Input) : iW hd k i ≠ iB hd j := by
  simp [iW, iB]

theorem iW_ne_iA (k j : Fin (D 1)) (i : (layered D True).Input) : iW hd k i ≠ iA hd j := by
  intro h
  have h1 := congrArg (fun e : (layered D True).Edge => e.1.2.1.val) (Sum.inl.inj h)
  simp [outV] at h1

theorem iW_ne_iO (k : Fin (D 1)) (i : (layered D True).Input) : iW hd k i ≠ iO hd := by
  simp [iW, iO]

theorem iB_ne_iA (k j : Fin (D 1)) : iB hd k ≠ iA hd j := by
  simp [iB, iA]

theorem iB_ne_iO (k : Fin (D 1)) : iB hd k ≠ iO hd := by
  intro h
  have h1 := congrArg (fun b : (layered D True).Bias => b.1.1.val) (Sum.inr.inj h)
  simp [outV] at h1

theorem iA_ne_iO (k : Fin (D 1)) : iA hd k ≠ iO hd := by
  simp [iA, iO]

/-- **The coordinates of the network**: every coordinate is a `w_{k,i}`, a `b_k`, an `a_k` or
`b_0`. -/
theorem index_cases (hout : D 2 = 1) (idx : (layered D True).Index) :
    (∃ k i, idx = iW hd k i) ∨ (∃ k, idx = iB hd k) ∨ (∃ k, idx = iA hd k) ∨ idx = iO hd := by
  rcases idx with ⟨⟨⟨⟨la, hla⟩, ja⟩, ⟨⟨lv, hlv⟩, jv⟩⟩, hav⟩ | ⟨⟨⟨lv, hlv⟩, jv⟩, hb⟩
  · have hav' : la + 1 = lv := hav
    subst hav'
    rcases la with _ | _ | la
    · left
      refine ⟨jv, ⟨⟨⟨0, hla⟩, ja⟩, (layered.isInput_iff hd _).mpr rfl⟩, rfl⟩
    · right; right; left
      have hj : jv = ⟨0, hd 2⟩ := Fin.ext (by have := jv.isLt; simp [hout] at this; omega)
      subst hj
      exact ⟨ja, rfl⟩
    · omega
  · obtain ⟨-, ⟨⟨la, hla⟩, ja⟩, hal⟩ := hb
    have hal' : la + 1 = lv := hal
    subst hal'
    rcases la with _ | _ | la
    · right; left
      exact ⟨jv, rfl⟩
    · right; right; right
      have hj : jv = ⟨0, hd 2⟩ := Fin.ext (by have := jv.isLt; simp [hout] at this; omega)
      subst hj
      rfl
    · omega

/-- A parameter all of whose coordinates `w_{k,i}`, `b_k`, `a_k`, `b_0` vanish is zero. -/
theorem param_eq_zero (hout : D 2 = 1) {ξ : (layered D True).Param}
    (hW : ∀ k i, ξ (iW hd k i) = 0) (hB : ∀ k, ξ (iB hd k) = 0) (hA : ∀ k, ξ (iA hd k) = 0)
    (hO : ξ (iO hd) = 0) : ξ = 0 := by
  ext idx
  rcases index_cases hd hout idx with ⟨k, i, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · simpa using hW k i
  · simpa using hB k
  · simpa using hA k
  · simpa using hO

/-! ### The variation of the output -/

theorem weight_iW (θ : (layered D True).Param) (k : Fin (D 1)) (i : (layered D True).Input) :
    Graph.weight θ i.1 ⟨1, k⟩ = θ (iW hd k i) :=
  NonPoly.weight_eq_apply θ ⟨(i.1, ⟨1, k⟩), _⟩

theorem weight_iA (θ : (layered D True).Param) (k : Fin (D 1)) :
    Graph.weight θ ⟨1, k⟩ ⟨2, ⟨0, hd 2⟩⟩ = θ (iA hd k) :=
  NonPoly.weight_eq_apply θ ⟨(⟨1, k⟩, outV hd), rfl⟩

theorem bias_iB (θ : (layered D True).Param) (k : Fin (D 1)) :
    Graph.bias θ ⟨1, k⟩ = θ (iB hd k) :=
  NonPoly.bias_eq_apply θ ⟨⟨1, k⟩, trivial, ⟨0, ⟨0, hd 0⟩⟩, rfl⟩

theorem bias_iO (θ : (layered D True).Param) :
    Graph.bias θ ⟨2, ⟨0, hd 2⟩⟩ = θ (iO hd) :=
  NonPoly.bias_eq_apply θ ⟨outV hd, trivial, ⟨1, ⟨0, hd 1⟩⟩, rfl⟩

/-- **The variation of the output** in the direction `ξ`:
`∑_k [ξ_{a_k} σ(u_k) + a_k σ'(u_k) (⟨ξ_{w_k}, x⟩ + ξ_{b_k})] + ξ_{b_0}`. -/
theorem dpre_out_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ ξ : (layered D True).Param)
    (x : (layered D True).Input → ℝ) :
    (layered D True).dpre σ θ x ξ (outV hd)
      = ∑ k, (ξ (iA hd k) * σ (u hd θ k x) + θ (iA hd k) * deriv σ (u hd θ k x) * u hd ξ k x)
        + ξ (iO hd) := by
  have hadm : x ∈ (layered D True).admissible σ ∅ θ := fun _ _ => Set.notMem_empty _
  rw [show outV hd = (⟨2, ⟨0, hd 2⟩⟩ : LayeredVertex D) from rfl,
    dpre_out_eq_Phi hd (fun z _ => hσ z) hadm ⟨0, hd 2⟩]
  simp only [Rel.Phi, Rel.term, relOut, lin_apply, weight_iW hd, weight_iA hd, bias_iB hd,
    bias_iO hd, u]

theorem output_eq (hout : D 2 = 1) (o : (layered D True).Output) : o.1 = outV hd := by
  obtain ⟨⟨ℓ, j⟩, ho⟩ := o
  have h2 := (layered.isOutput_iff hd (by norm_num) _).mp ho
  have hℓ : ℓ = 2 := Fin.ext (by simpa using h2)
  subst hℓ
  have hj : j = ⟨0, hd 2⟩ := Fin.ext (by have := j.isLt; simp [hout] at this; omega)
  subst hj
  rfl

theorem outV_isOutput : (layered D True).IsOutput (outV hd) :=
  (layered.isOutput_iff hd (by norm_num) _).mpr rfl

/-- **The equation of a conservation law in coordinates**: at every `θ ∈ U` and every input `x`,
`∑_k [∂_{a_k} H σ(u_k) + a_k σ'(u_k) F_k(x)] + ∂_{b_0} H = 0`. -/
theorem law_coord {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {U : Set (layered D True).Param}
    {H : (layered D True).Param → ℝ}
    (hlaw : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered D True).family σ ∅).field θ x o⟫ = 0)
    {θ : (layered D True).Param} (hθ : θ ∈ U) (x : (layered D True).Input → ℝ) :
    ∑ k, ((∇ H θ) (iA hd k) * σ (u hd θ k x)
        + θ (iA hd k) * deriv σ (u hd θ k x) * u hd (∇ H θ) k x) + (∇ H θ) (iO hd) = 0 := by
  have h := hlaw θ hθ x ⟨outV hd, outV_isOutput hd⟩
  have key : ⟪∇ H θ, ((layered D True).family σ ∅).field θ x ⟨outV hd, outV_isOutput hd⟩⟫
      = (layered D True).dpre σ θ x (∇ H θ) (outV hd) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [key, dpre_out_eq hd hσ] at h
  exact h

/-- The partial derivative of `H` along a coordinate is the coordinate of `∇H`. -/
theorem fderiv_single (H : (layered D True).Param → ℝ) (θ : (layered D True).Param)
    (idx : (layered D True).Index) :
    fderiv ℝ H θ (EuclideanSpace.single idx 1) = (∇ H θ) idx :=
  NonPoly.fderiv_single_eq H θ idx

end OneLayer

end ConservationLaws
