/-
Scalar networks inside a layered network, for the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`).

The paper reduces the theorem to scalar networks and argues by induction on the depth. All
scalar networks which occur in the proof for an architecture `d = (1, d_1, …, d_h)` are the
networks `(1, d_1, …, d_{k-1}, 1)` which end at a neuron `v` of layer `k` of `d`. Here they are
not separate networks: they live in the parameter space of `d`. For a neuron `v` the
coordinates `i` of the parameter with `InNet v i` are the rows of the layers below `v` and the
row of `v`; these are the parameters of the scalar network ending at `v`, and its output is the
pre-activation `u_v` (`pa`).

* `tgt i`: the neuron whose row contains the coordinate `i`.
* `pa σ θ x v`: the pre-activation of `v` at the scalar input `x`.
* `fderiv_pa_succ`, `fderiv_pa_one`: the variation of `u_v` (equation `na-eq:law` and the
  recursion for `V_k`).
* `NoLawAt wb σ v`: the scalar network ending at `v` has only constant laws, in local form: a
  `C¹` function annihilated by all `∇_θ u_v(x)` has vanishing derivative along the parameters
  of this network.
* `noLawAt_one`: the case of depth one (the gradients `(x, 1)`, respectively `x`, span).
* `noLawScalarOne_of_noLawAt`: if `NoLawAt` holds at the output of every scalar architecture,
  then every law on a connected open set is constant (`AnalyticStatement.NoLawScalarOne`).
-/
import ConservationLaws.LawsC1
import ConservationLaws.Backprop
import ConservationLaws.LayeredLaw
import ConservationLaws.Euclidean

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The neuron whose row contains the coordinate `i` of the parameter: the target of an edge,
or the neuron of a bias. -/
def tgt : (layered d wb).Index → LayeredVertex d
  | Sum.inl e => e.1.2
  | Sum.inr b => b.1

/-- The coordinate `i` is a parameter of the scalar network which ends at `v`: it belongs to a
row of a layer below `v`, or to the row of `v`. -/
def InNet (v : LayeredVertex d) (i : (layered d wb).Index) : Prop :=
  (tgt i).1.val < v.1.val ∨ tgt i = v

/-- The pre-activation `u_v(x)` of the neuron `v` at the scalar input `x`. -/
noncomputable def pa (σ : ℝ → ℝ) (θ : (layered d wb).Param) (x : ℝ) (v : LayeredVertex d) : ℝ :=
  (layered d wb).pre σ θ (fun _ => x) v

/-- **Only constant laws for the scalar network ending at `v`**, in local form: every `C¹`
function on an open set which is annihilated by all `∇_θ u_v(x)` has vanishing derivative along
the parameters of this network. -/
def NoLawAt (wb : Prop) (σ : ℝ → ℝ) (v : LayeredVertex d) : Prop :=
  ∀ U : Set (layered d wb).Param, IsOpen U → ∀ Φ : (layered d wb).Param → ℝ,
    ContDiffOn ℝ 1 Φ U →
    (∀ θ ∈ U, ∀ x : ℝ, fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x v) θ) = 0) →
    ∀ θ ∈ U, ∀ i, InNet v i → fderiv ℝ Φ θ (EuclideanSpace.single i 1) = 0

/-- The derivative of `Φ` along a gradient is the derivative of the function along the
gradient of `Φ`. -/
theorem fderiv_gradient_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Φ f : E → ℝ) (θ : E) :
    fderiv ℝ Φ θ (∇ f θ) = fderiv ℝ f θ (∇ Φ θ) := by
  rw [← inner_gradient_eq_fderiv, ← inner_gradient_eq_fderiv, real_inner_comm]

/-- A coordinate of a parameter is its pairing with a basis vector. -/
theorem fderiv_single_eq (Φ : (layered d wb).Param → ℝ) (θ : (layered d wb).Param)
    (i : (layered d wb).Index) :
    fderiv ℝ Φ θ (EuclideanSpace.single i 1) = (∇ Φ θ) i := by
  rw [← inner_gradient_eq_fderiv, EuclideanSpace.inner_single_left]
  simp

/-- The weight of a parameter on an edge is its coordinate. -/
theorem weight_eq_apply (g : (layered d wb).Param) (e : (layered d wb).Edge) :
    Graph.weight g e.1.1 e.1.2 = g (Sum.inl e) := by
  obtain ⟨⟨a, v⟩, he⟩ := e
  simp [Graph.weight, show (layered d wb).adj a v from he]

/-- The bias of a parameter at a biased neuron is its coordinate. -/
theorem bias_eq_apply (g : (layered d wb).Param) (b : (layered d wb).Bias) :
    Graph.bias g b.1 = g (Sum.inr b) := by
  obtain ⟨v, hb⟩ := b
  simp [Graph.bias, show (layered d wb).biased v from hb]

/-- The neuron of a coordinate is not an input. -/
theorem tgt_layer_pos (i : (layered d wb).Index) : 0 < (tgt i).1.val := by
  rcases i with ⟨⟨a, v⟩, he⟩ | ⟨v, hb⟩
  · have he' : a.1.val + 1 = v.1.val := he
    show 0 < v.1.val
    omega
  · obtain ⟨_, a, ha⟩ := hb
    show 0 < v.1.val
    omega

/-- **The variation of a pre-activation** of the layer `k + 1`: `u̇_v = ∑_j (ẇ_{jv} a_j +
w_{jv} σ'(u_j) u̇_j) + ḃ_v`, the sum over the neurons `j` of the layer `k`, with `a_j = x` and
no second term if `k = 0`. -/
theorem fderiv_pa_succ {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    (θ g : (layered d wb).Param) (x : ℝ) {k : ℕ} (hk : k + 1 < h + 1) (j : Fin (d ⟨k + 1, hk⟩)) :
    fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨k + 1, hk⟩, j⟩) θ g
      = ∑ i : Fin (d ⟨k, by omega⟩),
          (Graph.weight g ⟨⟨k, by omega⟩, i⟩ ⟨⟨k + 1, hk⟩, j⟩
              * (if k = 0 then x else σ (pa σ θ x ⟨⟨k, by omega⟩, i⟩))
            + Graph.weight θ ⟨⟨k, by omega⟩, i⟩ ⟨⟨k + 1, hk⟩, j⟩
              * (if k = 0 then 0 else deriv σ (pa σ θ x ⟨⟨k, by omega⟩, i⟩)
                  * fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨k, by omega⟩, i⟩) θ g))
        + Graph.bias g ⟨⟨k + 1, hk⟩, j⟩ := by
  unfold pa
  rw [Graph.fderiv_pre_eq hσ]
  congr 1
  rw [layered.sum_eq_sum_layer ⟨k, by omega⟩]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hin : (layered d wb).IsInput ⟨⟨k, by omega⟩, i⟩ ↔ k = 0 :=
      layered.isInput_iff hd _
    by_cases hk0 : k = 0
    · have hI : (layered d wb).IsInput ⟨⟨k, by omega⟩, i⟩ := hin.mpr hk0
      simp only [hI, ↓reduceIte, hk0, Graph.act_of_isInput _ _ _ hI, mul_zero]
    · have hI : ¬ (layered d wb).IsInput ⟨⟨k, by omega⟩, i⟩ := fun h' => hk0 (hin.mp h')
      simp only [hI, ↓reduceIte, hk0, Graph.act_of_not_isInput _ _ _ hI]
  · intro a ha
    have hnadj : ¬ (layered d wb).adj a ⟨⟨k + 1, hk⟩, j⟩ := by
      intro hadj
      have hadj' : a.1.val + 1 = k + 1 := hadj
      exact ha (Fin.ext (by simp; omega))
    rw [Graph.weight_of_not_adj g hnadj, Graph.weight_of_not_adj θ hnadj]
    ring

/-- The variation of a pre-activation of the first layer: `u̇_v = (∑ ẇ) x + ḃ`. -/
theorem fderiv_pa_one {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ)
    (θ g : (layered d wb).Param) (x : ℝ) (hk : 1 < h + 1) (j : Fin (d ⟨1, hk⟩)) :
    fderiv ℝ (fun θ' => pa σ θ' x ⟨⟨1, hk⟩, j⟩) θ g
      = (∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ ⟨⟨1, hk⟩, j⟩) * x
        + Graph.bias g ⟨⟨1, hk⟩, j⟩ := by
  rw [fderiv_pa_succ (k := 0) hσ hd θ g x hk j]
  simp only [↓reduceIte, mul_zero, add_zero, Finset.sum_mul]
  rfl

/-- **Depth one.** The scalar network `(1, 1)` ending at a neuron of the first layer has only
constant laws: the gradients `(x, 1)`, respectively `x`, span its parameter space. -/
theorem noLawAt_one {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1)
    (hk : 1 < h + 1) (j : Fin (d ⟨1, hk⟩)) : NoLawAt wb σ ⟨⟨1, hk⟩, j⟩ := by
  intro U _ Φ _ hann θ hθ i hi
  set g := ∇ Φ θ
  set W := ∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ ⟨⟨1, hk⟩, j⟩
  have hx : ∀ x : ℝ, W * x + Graph.bias g ⟨⟨1, hk⟩, j⟩ = 0 := by
    intro x
    have h1 := hann θ hθ x
    rw [fderiv_gradient_comm, fderiv_pa_one hσ hd θ g x hk j] at h1
    exact h1
  have hB : Graph.bias g ⟨⟨1, hk⟩, j⟩ = 0 := by simpa using hx 0
  have hW : W = 0 := by simpa [hB] using hx 1
  rw [fderiv_single_eq]
  have hpos := tgt_layer_pos i
  have hti : tgt i = ⟨⟨1, hk⟩, j⟩ := by
    rcases hi with hi | hi
    · exfalso
      simp only at hi
      omega
    · exact hi
  rcases i with ⟨⟨a, v⟩, he⟩ | ⟨v, hb⟩
  · have hv : v = ⟨⟨1, hk⟩, j⟩ := hti
    subst hv
    have he' : a.1.val + 1 = 1 := he
    obtain ⟨a1, m⟩ := a
    have ha1 : a1 = 0 := Fin.ext (by simp at he'; simpa using he')
    subst ha1
    have hsub : ∀ i i' : Fin (d 0), i = i' := fun i i' => Fin.ext (by
      have := i.isLt; have := i'.isLt; omega)
    have hWm : W = Graph.weight g ⟨0, m⟩ ⟨⟨1, hk⟩, j⟩ :=
      Finset.sum_eq_single m (fun i _ hi => absurd (hsub i m) hi) (fun hm => absurd
        (Finset.mem_univ _) hm)
    rw [← weight_eq_apply g ⟨(⟨0, m⟩, ⟨⟨1, hk⟩, j⟩), he⟩, ← hWm]
    exact hW
  · have hv : v = ⟨⟨1, hk⟩, j⟩ := hti
    subst hv
    rw [← bias_eq_apply g ⟨_, hb⟩]
    exact hB

/-- **From the local form at the output to Theorem `app-thm:nonpoly` for scalar networks.** If
for every scalar architecture the scalar network ending at the output has only constant laws in
the local form `NoLawAt`, then every `C¹` law on a connected open set is constant. -/
theorem noLawScalarOne_of_noLawAt (wb : Prop) (σ : ℝ → ℝ)
    (H : ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 →
      ∀ hdl : d (Fin.last h) = 1, NoLawAt wb σ (⟨Fin.last h, ⟨0, by rw [hdl]; omega⟩⟩ :
        LayeredVertex d)) :
    AnalyticStatement.NoLawScalarOne wb σ := by
  intro h d hh hd hd0 hdl U hU hconn Φ hΦ horth θ hθ θ' hθ'
  set o : LayeredVertex d := ⟨Fin.last h, ⟨0, by rw [hdl]; omega⟩⟩
  have hout : (layered d wb).IsOutput o :=
    (layered.isOutput_iff hd (by omega) o).mpr rfl
  have hann : ∀ θ ∈ U, ∀ x : ℝ, fderiv ℝ Φ θ (∇ (fun θ' => pa σ θ' x o) θ) = 0 := by
    intro θ hθ x
    have h1 := horth θ hθ (fun _ => x) ⟨o, hout⟩
    rw [← inner_gradient_eq_fderiv, real_inner_comm]
    exact h1
  have hzero : ∀ θ ∈ U, fderiv ℝ Φ θ = 0 := by
    intro θ hθ
    have hall : ∀ i, fderiv ℝ Φ θ (EuclideanSpace.single i 1) = 0 := by
      intro i
      refine H h d hh hd hd0 hdl U hU Φ hΦ hann θ hθ i ?_
      have hlt := (tgt i).1.isLt
      by_cases hlast : (tgt i).1.val = h
      · right
        generalize tgt i = t at hlast ⊢
        obtain ⟨t1, m⟩ := t
        have ht1 : t1 = Fin.last h := Fin.ext hlast
        subst ht1
        have hm0 : m.val = 0 := by
          have h1 := m.isLt
          have h2 : d (Fin.last h) = 1 := hdl
          omega
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hm0))
      · left
        show (tgt i).1.val < h
        omega
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun _ ℝ).toBasis.ext fun i => ?_)
    simp [hall i]
  exact hU.is_const_of_fderiv_eq_zero hconn (hΦ.differentiableOn one_ne_zero) hzero hθ hθ'

end NonPoly

end ConservationLaws
