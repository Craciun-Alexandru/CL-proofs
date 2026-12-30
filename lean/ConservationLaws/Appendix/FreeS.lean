/-
Lemma `app-m-lem:free` in case (S): no condition and no law at the first layer.
Paper: Appendix D (`appendix/d-monomial.tex`), "Changing the pre-activations", and its use in
case (S) (`appendix/e-polynomial.tex`: "That lemma applies in case (S), where it has no condition
on the first layer").

In case (S) the first hidden layer is not homogeneous: its neurons carry no law `Λ_{1,k}`, the
space `𝒯_θ` is the intersection of the kernels of the differentials of the laws of the layers
`ℓ ≥ 2` only, and the independence of `W_ℓ[k, :]` and `a^{ℓ-1}_0` is assumed for the layers
`2 ≤ ℓ ≤ j` only. The input is `a^0_0 = 1` (`d_0 = 1`, `u^1 = W_1`).

`FreeS.free` is this statement for the layered network `layered d False` without biases, with a
differentiable activation, at an input `x ≠ 0` (any `d_0`; case (S) is `d_0 = 1`, `x = 1`, see
`FreeS.free_one`). The direction is the direction of `skipLayered.dir` in the layers `2, …, j`, and
in the first layer the row into the neuron `v = (1, k)` is `p_v x / ‖x‖²`, which moves `u_v` with
the speed `p_v` and enters no constraint. `FreeS.free_one_generic` is the second statement of the
lemma in case (S), for `σ = z^r`: the condition is `d_{ℓ-1} ≥ 2` for the layers `2 ≤ ℓ ≤ j` only.
-/
import ConservationLaws.Appendix.MonoFree

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.FreeS

open scoped Topology ContDiff Classical
open Set Module MonoFree

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The direction: the row `p_v x / ‖x‖²` into a neuron `v` of the first layer, and the direction
`skipLayered.dir` (with zero speeds of the laws and zero weights above `j`) elsewhere. -/
noncomputable def dirS (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (r : ℝ) (j : ℕ)
    (ϑ : (layered d False).Param) (x : (layered d False).Input → ℝ) (p : LayeredVertex d → ℝ) :
    (layered d False).Param :=
  Graph.paramOf (fun a v => if v.1.val = 1 then
      p v * actRow σ ϑ x v a / ∑ b, actRow σ ϑ x v b ^ 2
    else skipLayered.dirW (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ (inS hd x) r j
      (fun _ _ => 0) (fun _ => 0) p a v) (fun _ => 0)

theorem weight_dirS_eq (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (r : ℝ) (j : ℕ)
    (ϑ : (layered d False).Param) (x : (layered d False).Input → ℝ) (p : LayeredVertex d → ℝ)
    {a v : LayeredVertex d} (hv : v.1.val ≠ 1 ∨ ¬ (layered d False).adj a v) :
    Graph.weight (dirS hd σ r j ϑ x p) a v
      = Graph.weight (skipLayered.dir (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ
          (inS hd x) r j (fun _ _ => 0) (fun _ => 0) p) a v := by
  rw [dirS, Graph.weight_paramOf, skipLayered.weight_dir]
  rcases hv with hv | hav
  · simp only [hv, ↓reduceIte]
  · simp only [hav, ↓reduceIte]

/-- At an input `x ≠ 0`, the activations `a^0(x)` of the antecedents of a neuron of the first layer
do not all vanish. -/
theorem sum_actRow_sq_ne_zero (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered d False).Param)
    {x : (layered d False).Input → ℝ} (hx : x ≠ 0) {v : LayeredVertex d} (hv : v.1.val = 1) :
    ∑ b, actRow σ ϑ x v b ^ 2 ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hall
    exact hx (funext fun i => by_contra fun hi => hall ⟨i, hi⟩)
  have hi0 : i.1.1.val = 0 := (layered.isInput_iff hd i.1).1 i.2
  have hadj : (layered d False).adj i.1 v := by
    show i.1.1.val + 1 = v.1.val; omega
  have hval : actRow σ ϑ x v i.1 = x i := by
    simp only [actRow, hadj, ↓reduceIte, Graph.act_of_isInput _ _ _ i.2]
  refine ne_of_gt (lt_of_lt_of_le (by rw [hval]; positivity : 0 < actRow σ ϑ x v i.1 ^ 2) ?_)
  exact Finset.single_le_sum (f := fun b => actRow σ ϑ x v b ^ 2) (fun b _ => sq_nonneg _)
    (Finset.mem_univ _)

/-- **Lemma `app-m-lem:free` in case (S).** Let `N = (d_0, …, d_h)` be the layered network
without biases, with a differentiable activation `σ`, let `r ∈ ℝ`, `1 ≤ j`, let `x ≠ 0` be an
input, and let `θ` be such that for every neuron `v = (ℓ, k)` with `2 ≤ ℓ ≤ j` the row `W_ℓ[k, :]`
and the vector `a^{ℓ-1}(x)` are linearly independent. Then for all prescribed speeds `p_v` there
is a vector `τ` in the kernel of the differentials of the laws
`Λ_v = ½ ‖W_ℓ[k, :]‖² - r/2 ‖W_{ℓ+1}[:, k]‖²` of the hidden neurons of the layers `ℓ ≥ 2`, with
zero entries at the matrices `W_{j+1}, …, W_h`, such that `∂_τ u_v(x) = p_v` for every neuron `v`
of the layers `1, …, j`. -/
theorem free (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (r : ℝ) {j : ℕ}
    (hj : 1 ≤ j) (ϑ : (layered d False).Param) {x : (layered d False).Input → ℝ} (hx : x ≠ 0)
    (hli : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
      LinearIndependent ℝ ![fun a => Graph.weight ϑ a v, actRow σ ϑ x v])
    (p : LayeredVertex d → ℝ) :
    ∃ τ : (layered d False).Param,
      (∀ v, (layered d False).IsHidden v → 2 ≤ v.1.val →
        fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ τ = 0) ∧
      (∀ a v : LayeredVertex d, j < v.1.val → Graph.weight τ a v = 0) ∧
      ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
        fderiv ℝ (fun ϑ' => (layered d False).pre σ ϑ' x v) ϑ τ = p v := by
  have hg : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
      skipLayered.gram (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ (inS hd x) v ≠ 0 :=
    fun v h1 h2 => by rw [gram_eq]; exact (linearIndependent_pair_iff _ _).1 (hli v h1 h2)
  set D := skipLayered.dir (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ (inS hd x) r j
    (fun _ _ => 0) (fun _ => 0) p with hD
  set τ := dirS hd σ r j ϑ x p with hτ
  have habove : ∀ a v : LayeredVertex d, j < v.1.val → Graph.weight τ a v = 0 := by
    intro a v hv
    rw [hτ, weight_dirS_eq hd σ r j ϑ x p (Or.inl (by omega))]
    by_cases hav : (layered d False).adj a v
    · exact skipLayered.weight_dir_above σ ϑ _ r j _ _ p hav hv
    · exact Graph.weight_of_not_adj _ hav
  refine ⟨τ, fun v hv hv2 => ?_, habove, fun v h1 h2 => ?_⟩
  · -- the laws of the layers `ℓ ≥ 2`
    have hrow : ∀ a, Graph.weight τ a v = Graph.weight D a v :=
      fun a => weight_dirS_eq hd σ r j ϑ x p (Or.inl (by omega))
    have hcol : ∀ t, Graph.weight τ v t = Graph.weight D v t := by
      intro t
      refine weight_dirS_eq hd σ r j ϑ x p ?_
      by_cases hvt : (layered d False).adj v t
      · left; have : v.1.val + 1 = t.1.val := hvt; omega
      · right; exact hvt
    have e : fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ τ
        = fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ D := by
      rw [skipLayered.fderiv_Lambda_apply, skipLayered.fderiv_Lambda_apply]
      simp only [hrow, hcol]
    rw [e]
    by_cases hvj : v.1.val ≤ j
    · exact skipLayered.fderiv_Lambda_dir σ ϑ _ r j _ _ p hvj (hg v hv2 hvj)
    · rw [skipLayered.fderiv_Lambda_apply]
      have e1 : ∀ a, Graph.weight D a v = 0 := fun a => by
        rw [← hrow]; exact habove a v (by omega)
      have e2 : ∀ t, Graph.weight ϑ v t * Graph.weight D v t = 0 := by
        intro t
        by_cases hvt : (layered d False).adj v t
        · rw [← hcol, habove v t (by have : v.1.val + 1 = t.1.val := hvt; omega), mul_zero]
        · rw [Graph.weight_of_not_adj ϑ hvt, zero_mul]
      simp [e1, e2]
  · -- the pre-activations of the layers `1, …, j`
    induction v using (layered d False).acyclic.induction with
    | _ v ih =>
      rw [Graph.fderiv_pre_eq hσ, Finset.sum_add_distrib]
      have hb : Graph.bias τ v = 0 := by
        rw [hτ, dirS, Graph.bias_paramOf]; simp
      rw [hb, add_zero]
      by_cases hv1 : v.1.val = 1
      · -- the first layer: the row `p_v x / ‖x‖²`
        have hS := sum_actRow_sq_ne_zero hd σ ϑ hx hv1
        have h1 : ∑ a, Graph.weight τ a v * (layered d False).act σ ϑ x a = p v := by
          have : ∀ a, Graph.weight τ a v * (layered d False).act σ ϑ x a
              = p v * actRow σ ϑ x v a ^ 2 / ∑ b, actRow σ ϑ x v b ^ 2 := by
            intro a
            rw [hτ, dirS, Graph.weight_paramOf]
            by_cases hav : (layered d False).adj a v
            · simp only [hav, ↓reduceIte, hv1, actRow]
              ring
            · simp [hav, actRow]
          simp only [this]
          rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hS, mul_one]
        have h2 : ∑ a, Graph.weight ϑ a v * (if (layered d False).IsInput a then 0
            else deriv σ ((layered d False).pre σ ϑ x a)
              * fderiv ℝ (fun θ' => (layered d False).pre σ θ' x a) ϑ τ) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases hav : (layered d False).adj a v
          · have : (layered d False).IsInput a :=
              (layered.isInput_iff hd a).2 (by have : a.1.val + 1 = v.1.val := hav; omega)
            simp [this]
          · rw [Graph.weight_of_not_adj ϑ hav, zero_mul]
        rw [h1, h2, add_zero]
      · -- the layers `2, …, j`: the direction `skipLayered.dir`
        have hv2 : 2 ≤ v.1.val := by omega
        have hspec := (skipLayered.dir_row_spec σ ϑ (inS hd x) r j (fun _ _ => 0) (fun _ => 0) p
          h2 (hg v hv2 h2)).2
        have h1 : ∑ a, Graph.weight τ a v * (layered d False).act σ ϑ x a
            = skipLayered.gTarget (S := fun _ _ => False) (hS := fun _ _ h => h.elim) σ ϑ
                (inS hd x) p v := by
          rw [← hspec]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hτ, weight_dirS_eq hd σ r j ϑ x p (Or.inl hv1), skipLayered.rowA]
          split_ifs with hav
          · rw [act_ext]; ring
          · rw [Graph.weight_of_not_adj _ hav]; ring
        have h2' : ∑ a, Graph.weight ϑ a v * (if (layered d False).IsInput a then 0
            else deriv σ ((layered d False).pre σ ϑ x a)
              * fderiv ℝ (fun θ' => (layered d False).pre σ θ' x a) ϑ τ)
            = ∑ a, Graph.weight ϑ a v * (if (NS d).IsInput a then 0
              else deriv σ ((NS d).pre σ (skipLayered.ext ϑ) (inS hd x) a) * p a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hav : (layered d False).adj a v
          · have hav' : a.1.val + 1 = v.1.val := hav
            by_cases hin : (layered d False).IsInput a
            · simp [hin, (isInput_iff_isInput hd a).2 hin]
            · have hin' : ¬ (NS d).IsInput a := fun h' => hin ((isInput_iff_isInput hd a).1 h')
              have ha1 : 1 ≤ a.1.val := by
                by_contra hlt
                exact hin ((layered.isInput_iff hd a).mpr (by omega))
              simp only [hin, hin', ↓reduceIte]
              rw [ih a hav ha1 (by omega), pre_ext]
          · rw [Graph.weight_of_not_adj ϑ hav, zero_mul, zero_mul]
        rw [h1, h2', skipLayered.gTarget]
        ring

/-- The input `1` of case (S) is not zero. -/
theorem oneIn_ne_zero (hd : ∀ ℓ, 0 < d ℓ) : (oneIn : (layered d False).Input → ℝ) ≠ 0 := by
  intro h
  have hi : (layered d False).IsInput (⟨0, ⟨0, hd 0⟩⟩ : LayeredVertex d) :=
    (layered.isInput_iff hd _).2 rfl
  have := congrFun h ⟨_, hi⟩
  simp [oneIn] at this

/-- **Lemma `app-m-lem:free` in case (S)**, at the input `a^0_0 = 1` (for `d_0 = 1` this is the
case (S) of the paper, where `u^1 = W_1`). -/
theorem free_one (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (r : ℝ) {j : ℕ}
    (hj : 1 ≤ j) (ϑ : (layered d False).Param)
    (hli : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
      LinearIndependent ℝ ![fun a => Graph.weight ϑ a v, actRow σ ϑ oneIn v])
    (p : LayeredVertex d → ℝ) :
    ∃ τ : (layered d False).Param,
      (∀ v, (layered d False).IsHidden v → 2 ≤ v.1.val →
        fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ τ = 0) ∧
      (∀ a v : LayeredVertex d, j < v.1.val → Graph.weight τ a v = 0) ∧
      ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
        fderiv ℝ (fun ϑ' => (layered d False).pre σ ϑ' oneIn v) ϑ τ = p v :=
  free hd hσ r hj ϑ (oneIn_ne_zero hd) hli p

/-- **Lemma `app-m-lem:free` in case (S), second statement**, for `σ = z^r` and the input `1`: if
`d_{ℓ-1} ≥ 2` for `2 ≤ ℓ ≤ j`, there is a real-analytic function `g` of `θ`, not identically
zero, such that the assumption of `free_one` holds at `θ` wherever `g(θ) ≠ 0`. -/
theorem free_one_generic (hd : ∀ ℓ, 0 < d ℓ) (r j : ℕ)
    (hw : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
      2 ≤ d ⟨v.1.val - 1, by omega⟩) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ ϑ, g ϑ ≠ 0) ∧
      ∀ ϑ, g ϑ ≠ 0 → ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
        LinearIndependent ℝ ![fun a => Graph.weight ϑ a v, actRow (fun z => z ^ r) ϑ oneIn v] := by
  let G : LayeredVertex d → (layered d False).Param → ℝ := fun v ϑ =>
    if 2 ≤ v.1.val ∧ v.1.val ≤ j then
      skipLayered.gram (S := fun _ _ => False) (hS := fun _ _ h => h.elim) (fun z => z ^ r) ϑ
        (inS hd oneIn) v
    else 1
  have hinS : inS hd (oneIn (d := d)) =
      skipLayered.oneIn (S := fun _ _ => False) (hS := fun _ _ h => h.elim) := rfl
  refine ⟨fun ϑ => ∏ v, G v ϑ, ?_, ⟨skipLayered.ϑ1, ?_⟩, fun ϑ hϑ v h1 h2 => ?_⟩
  · intro ϑ _
    refine Finset.analyticAt_fun_prod _ fun v _ => ?_
    by_cases hv : 2 ≤ v.1.val ∧ v.1.val ≤ j
    · simp only [G, hv, and_self, ↓reduceIte]
      exact skipLayered.analyticAt_gram _ v ϑ
    · simp only [G, hv, ↓reduceIte]
      exact analyticAt_const
  · refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
    by_cases hv : 2 ≤ v.1.val ∧ v.1.val ≤ j
    · have e : G v skipLayered.ϑ1 = skipLayered.gram (S := fun _ _ => False)
          (hS := fun _ _ h => h.elim) (fun z => z ^ r) skipLayered.ϑ1 skipLayered.oneIn v := by
        simp only [G, hv, and_self, ↓reduceIte]
        rw [hinS]
      rw [e]
      exact skipLayered.gram_ϑ1_ne_zero hd v (by omega) (hw v hv.1 hv.2)
    · simp only [G, hv, ↓reduceIte]
      exact one_ne_zero
  · have := Finset.prod_ne_zero_iff.1 hϑ v (Finset.mem_univ v)
    simp only [G, h1, h2, and_self, ↓reduceIte, gram_eq] at this
    exact (linearIndependent_pair_iff _ _).2 this

end ConservationLaws.Appendix.FreeS
