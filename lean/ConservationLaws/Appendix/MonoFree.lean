/-
Lemma `app-m-lem:free` in the form of the paper, for the layered network without biases.
Paper: Appendix D (`appendix/d-monomial.tex`), "Changing the pre-activations".

"Let `1 ≤ j ≤ h-1`, and let `θ` and the input `x` be such that the vectors `W_ℓ[k, :]` and
`a^{ℓ-1}_0` are linearly independent for all homogeneous layers `ℓ ≤ j` and all `k`. Then for all
`p^1 ∈ ℝ^{d_1}, …, p^j ∈ ℝ^{d_j}` there is a vector `τ ∈ 𝒯_θ`, with zero entries at the matrices
`W_{j+1}, …, W_h`, such that `∂_τ u^ℓ_0 = p^ℓ` for all `ℓ ≤ j`. If `d_{ℓ-1} ≥ 2` for all
homogeneous layers `ℓ ≤ j`, the assumption holds for generic `(θ, x)`."

The constant coefficients `u^ℓ_0`, `a^ℓ_0` of case (M) are the pre-activations and activations of
the real network at the real input `x_0`, so the lemma is a statement on the layered network
`layered d False` with real inputs. Here `𝒯_θ` is the intersection of the kernels of the
differentials of the laws `Λ_v = ½ ‖W_ℓ[k, :]‖² - r/2 ‖W_{ℓ+1}[:, k]‖²` of all hidden neurons.

* `MonoFree.pre_ext`: the pre-activations of the layered network agree with those of the network
  with skip connections at parameters without skip weights.
* `MonoFree.free`: **Lemma `app-m-lem:free`**, first statement, for any differentiable activation
  and any real `r`, and every `j`.
* `MonoFree.free_generic`: the second statement for `σ = z^r`, at the input `(1, …, 1)`: the
  assumption holds outside the zero set of a real-analytic function of `θ` which does not vanish
  identically.
-/
import ConservationLaws.Skip.Generic
import ConservationLaws.Unified.GenericPoints

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.MonoFree

open scoped Topology ContDiff Classical
open Set Module

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The network with skip connections and no skip edges. -/
abbrev NS (d : Fin (h + 1) → ℕ) : Graph (LayeredVertex d) :=
  skipLayered d (fun _ _ => False) (fun _ _ h => h.elim)

/-- An input of the layered network as an input of the network with skip connections. -/
noncomputable def inS (hd : ∀ ℓ, 0 < d ℓ) (x : (layered d False).Input → ℝ) : (NS d).Input → ℝ :=
  fun i => x ⟨i.1, (layered.isInput_iff hd i.1).2 ((skipLayered.isInput_iff hd i.1).1 i.2)⟩

theorem isInput_iff_isInput (hd : ∀ ℓ, 0 < d ℓ) (a : LayeredVertex d) :
    (NS d).IsInput a ↔ (layered d False).IsInput a :=
  (skipLayered.isInput_iff hd a).trans (layered.isInput_iff hd a).symm

/-- **The pre-activations of `N` and of the network with skip connections without skip weights
agree.** -/
theorem pre_ext (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (v : LayeredVertex d) :
    (NS d).pre σ (skipLayered.ext ϑ) (inS hd x) v = (layered d False).pre σ ϑ x v := by
  induction v using (NS d).acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, Graph.pre_eq, skipLayered.bias_ext,
      Graph.bias_of_not_biased ϑ (skipLayered.nbN v)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [skipLayered.weight_ext]
    by_cases hav : (layered d False).adj a v
    · congr 1
      by_cases ha : (NS d).IsInput a
      · rw [Graph.act_of_isInput _ _ _ ha,
          Graph.act_of_isInput _ _ _ ((isInput_iff_isInput hd a).1 ha)]
        rfl
      · rw [Graph.act_of_not_isInput _ _ _ ha,
          Graph.act_of_not_isInput _ _ _ (fun h' => ha ((isInput_iff_isInput hd a).2 h')),
          ih a (Or.inl hav)]
    · rw [Graph.weight_of_not_adj ϑ hav, zero_mul, zero_mul]

theorem act_ext (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (a : LayeredVertex d) :
    (NS d).act σ (skipLayered.ext ϑ) (inS hd x) a = (layered d False).act σ ϑ x a := by
  by_cases ha : (NS d).IsInput a
  · rw [Graph.act_of_isInput _ _ _ ha,
      Graph.act_of_isInput _ _ _ ((isInput_iff_isInput hd a).1 ha)]
    rfl
  · rw [Graph.act_of_not_isInput _ _ _ ha,
      Graph.act_of_not_isInput _ _ _ (fun h' => ha ((isInput_iff_isInput hd a).2 h')),
      pre_ext]

/-- The vector `a^{ℓ-1}(x)` of the activations of the antecedents of `v`, as a vector indexed by
all neurons (zero outside the layer `ℓ - 1`). -/
noncomputable def actRow (σ : ℝ → ℝ) (ϑ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (v : LayeredVertex d) : LayeredVertex d → ℝ :=
  fun a => if (layered d False).adj a v then (layered d False).act σ ϑ x a else 0

/-- Two vectors are linearly independent iff their Gram determinant does not vanish. -/
theorem linearIndependent_pair_iff {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    LinearIndependent ℝ ![f, g] ↔
      (∑ a, f a ^ 2) * (∑ a, g a ^ 2) - (∑ a, f a * g a) ^ 2 ≠ 0 := by
  have h := Unified.linearIndependent_row_iff_det_ne_zero (Matrix.of ![f, g])
  have e : (Matrix.of ![f, g]).row = ![f, g] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  rw [h, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, sq]
  constructor <;> intro hne heq <;> apply hne <;> rw [← heq] <;> congr 1 <;>
    simp only [mul_comm]

theorem gram_eq (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (v : LayeredVertex d) :
    skipLayered.gram (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ (inS hd x) v =
      (∑ a, Graph.weight ϑ a v ^ 2) * (∑ a, actRow σ ϑ x v a ^ 2) -
        (∑ a, Graph.weight ϑ a v * actRow σ ϑ x v a) ^ 2 := by
  have e : ∀ a, skipLayered.rowA (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ
      (inS hd x) v a = actRow σ ϑ x v a := by
    intro a
    simp only [skipLayered.rowA, actRow]
    split_ifs
    · exact act_ext hd σ ϑ x a
    · rfl
  simp only [skipLayered.gram, e]

/-- **Lemma `app-m-lem:free`.** Let `N = (d_0, …, d_h)` be the layered network without biases, with
a differentiable activation `σ`, let `r ∈ ℝ`, `j ∈ ℕ`, and let `θ` and the input `x` be such that
for every neuron `v = (ℓ, k)` with `1 ≤ ℓ ≤ j` the row `W_ℓ[k, :]` and the vector `a^{ℓ-1}(x)` are
linearly independent. Then for all prescribed speeds `p_v` of the pre-activations there is a vector
`τ` in the kernel of the differentials of all the laws `Λ_v = ½ ‖W_ℓ[k, :]‖² - r/2 ‖W_{ℓ+1}[:, k]‖²`
of the hidden neurons, with zero entries at the matrices `W_{j+1}, …, W_h`, such that
`∂_τ u_v(x) = p_v` for every neuron `v` of the layers `1, …, j`. -/
theorem free (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (r : ℝ) (j : ℕ)
    (ϑ : (layered d False).Param) (x : (layered d False).Input → ℝ)
    (hli : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
      LinearIndependent ℝ ![fun a => Graph.weight ϑ a v, actRow σ ϑ x v])
    (p : LayeredVertex d → ℝ) :
    ∃ τ : (layered d False).Param,
      (∀ v, (layered d False).IsHidden v →
        fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ τ = 0) ∧
      (∀ a v : LayeredVertex d, j < v.1.val → Graph.weight τ a v = 0) ∧
      ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
        fderiv ℝ (fun ϑ' => (layered d False).pre σ ϑ' x v) ϑ τ = p v := by
  have hg : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
      skipLayered.gram (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ (inS hd x) v ≠ 0 :=
    fun v h1 h2 => by rw [gram_eq]; exact (linearIndependent_pair_iff _ _).1 (hli v h1 h2)
  set τ := skipLayered.dir (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ (inS hd x) r j
    (fun _ _ => 0) (fun _ => 0) p with hτ
  have habove : ∀ a v : LayeredVertex d, j < v.1.val → Graph.weight τ a v = 0 := by
    intro a v hv
    by_cases hav : (layered d False).adj a v
    · exact skipLayered.weight_dir_above σ ϑ _ r j _ _ p hav hv
    · exact Graph.weight_of_not_adj τ hav
  refine ⟨τ, fun v hv => ?_, habove, fun v h1 h2 => ?_⟩
  · by_cases hvj : v.1.val ≤ j
    · have h1 : 1 ≤ v.1.val := ((layered.isHidden_iff hd v).1 hv).1
      exact skipLayered.fderiv_Lambda_dir σ ϑ _ r j _ _ p hvj (hg v h1 hvj)
    · rw [skipLayered.fderiv_Lambda_apply]
      have e1 : ∀ a, Graph.weight τ a v = 0 := fun a => habove a v (by omega)
      have e2 : ∀ t, Graph.weight ϑ v t * Graph.weight τ v t = 0 := by
        intro t
        by_cases hvt : (layered d False).adj v t
        · rw [habove v t (by have : v.1.val + 1 = t.1.val := hvt; omega), mul_zero]
        · rw [Graph.weight_of_not_adj ϑ hvt, zero_mul]
      simp [e1, e2]
  · have e : (fun ϑ' => (layered d False).pre σ ϑ' x v) =
        fun ϑ' => (NS d).pre σ (skipLayered.ext ϑ') (inS hd x) v :=
      funext fun ϑ' => (pre_ext hd σ ϑ' x v).symm
    rw [e]
    exact skipLayered.fderiv_pre_dir (S := fun _ _ => False) (hS := fun _ _ h => h.elim) ϑ
      (inS hd x) r j _ _ p hd hσ hg v h1 h2

/-- The input `(1, …, 1)`. -/
def oneIn : (layered d False).Input → ℝ := fun _ => 1

/-- **Lemma `app-m-lem:free`, second statement**, for `σ = z^r` and the input `(1, …, 1)`: if
`d_{ℓ-1} ≥ 2` for `1 ≤ ℓ ≤ j`, there is a real-analytic function `g` of `θ`, not identically
zero, such that the assumption of the lemma holds at `(θ, (1, …, 1))` wherever `g(θ) ≠ 0`. -/
theorem free_generic (hd : ∀ ℓ, 0 < d ℓ) (r j : ℕ)
    (hw : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
      2 ≤ d ⟨v.1.val - 1, by omega⟩) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ ϑ, g ϑ ≠ 0) ∧
      ∀ ϑ, g ϑ ≠ 0 → ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
        LinearIndependent ℝ ![fun a => Graph.weight ϑ a v, actRow (fun z => z ^ r) ϑ oneIn v] := by
  let G : LayeredVertex d → (layered d False).Param → ℝ := fun v ϑ =>
    if 1 ≤ v.1.val ∧ v.1.val ≤ j then
      skipLayered.gram (S := fun _ _ => False) (hS := fun _ _ h => h.elim) (fun z => z ^ r) ϑ
        (inS hd oneIn) v
    else 1
  have hinS : inS hd (oneIn (d := d)) =
      skipLayered.oneIn (S := fun _ _ => False) (hS := fun _ _ h => h.elim) := rfl
  refine ⟨fun ϑ => ∏ v, G v ϑ, ?_, ⟨skipLayered.ϑ1, ?_⟩, fun ϑ hϑ v h1 h2 => ?_⟩
  · intro ϑ _
    refine Finset.analyticAt_fun_prod _ fun v _ => ?_
    by_cases hv : 1 ≤ v.1.val ∧ v.1.val ≤ j
    · simp only [G, hv, and_self, ↓reduceIte]
      exact skipLayered.analyticAt_gram _ v ϑ
    · simp only [G, hv, ↓reduceIte]
      exact analyticAt_const
  · refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
    by_cases hv : 1 ≤ v.1.val ∧ v.1.val ≤ j
    · have e : G v skipLayered.ϑ1 = skipLayered.gram (S := fun _ _ => False)
          (hS := fun _ _ h => h.elim) (fun z => z ^ r) skipLayered.ϑ1 skipLayered.oneIn v := by
        simp only [G, hv, and_self, ↓reduceIte]
        rw [hinS]
      rw [e]
      exact skipLayered.gram_ϑ1_ne_zero hd v hv.1 (hw v hv.1 hv.2)
    · simp only [G, hv, ↓reduceIte]
      exact one_ne_zero
  · have := Finset.prod_ne_zero_iff.1 hϑ v (Finset.mem_univ v)
    simp only [G, h1, h2, and_self, ↓reduceIte, gram_eq] at this
    exact (linearIndependent_pair_iff _ _).2 this

end ConservationLaws.Appendix.MonoFree
