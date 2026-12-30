/-
**Theorem `app-thm:two-count`** (sections/appendix/g-other.tex), complete statement for any
number of outputs `d_2 ≥ 1`, including the last sentence: "on the open dense set of these
parameters every conservation law is locally a function of `Λ_1, …, Λ_m`, and there are exactly
`m` independent conservation laws".

* `TwoCount.TwoCountGoodMulti`: the parameters of (a) / (b): every `a_k ∈ ℝ^{d_2}` nonzero, all
  `w_k ≠ 0`, the affine functions `⟨w_k, x⟩ + b_k - z₀` pairwise non-proportional.
* `TwoCount.goodSetPoly`: a polynomial in `θ` with `{goodSetPoly ≠ 0} = {TwoCountGoodMulti}`
  (`goodSetPoly_ne_zero_iff`): products of `‖a_k‖²`, `‖w_k‖²` and the sums of squares of the
  `2 × 2` minors of `(w_j, b_j - z₀; w_k, b_k - z₀)`.
* `TwoCount.isOpen_goodSetMulti`, `TwoCount.dense_goodSetMulti`: the set of these parameters is
  open, and dense in case (a) (biases, any `d_0 ≥ 1`) and in case (b) (`d_0 ≥ 2`).
* `TwoCount.two_count_multi`: the theorem.
-/
import ConservationLaws.TwoCount.Multi
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoCount

open scoped Classical Gradient Topology
open Finset Set TwoLayer

variable {d : Fin 3 → ℕ} {wb : Prop} {cp cm r z0 : ℝ}

/-- The hypotheses of `app-thm:two-count` (a)/(b) at `θ`, any number of outputs: every
`a_k ∈ ℝ^{d_2}` is nonzero, all `w_k ≠ 0`, and the affine functions `⟨w_k, x⟩ + b_k - z₀` are
pairwise non-proportional. -/
def TwoCountGoodMulti (z0 : ℝ) (θ : (layered d wb).Param) : Prop :=
  (∀ k : Fin (d 1), ∃ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ≠ 0) ∧
  (∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) ∧
  (∀ j k : Fin (d 1), j ≠ k → ∀ s : ℝ,
    (∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) ∨
      Graph.bias θ ⟨1, j⟩ - z0 ≠ s * (Graph.bias θ ⟨1, k⟩ - z0))

/-- The sum of the squares of the `2 × 2` minors of the matrix with the rows
`(w_j, b_j - z₀)` and `(w_k, b_k - z₀)`. -/
noncomputable def affMinors (z0 : ℝ) (θ : (layered d wb).Param) (j k : Fin (d 1)) : ℝ :=
  minors θ j k + ∑ i : Fin (d 0),
    (Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ * (Graph.bias θ ⟨1, k⟩ - z0)
      - Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ * (Graph.bias θ ⟨1, j⟩ - z0)) ^ 2

/-- A polynomial in `θ` whose nonvanishing is exactly `TwoCountGoodMulti`. -/
noncomputable def goodSetPoly (z0 : ℝ) (θ : (layered d wb).Param) : ℝ :=
  (∏ k : Fin (d 1), ∑ o : Fin (d 2), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ ^ 2)
    * (∏ k : Fin (d 1), ∑ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ^ 2)
    * ∏ p ∈ (Finset.univ : Finset (Fin (d 1))).offDiag, affMinors z0 θ p.1 p.2

@[fun_prop]
theorem analyticAt_bias {V : Type*} [Fintype V] {G : Graph V} (v : V) (θ : G.Param) :
    AnalyticAt ℝ (fun θ : G.Param => Graph.bias θ v) θ := by
  have e : (fun θ : G.Param => Graph.bias θ v) = ⇑(Graph.biasL (G := G) v) :=
    funext fun θ => (Graph.biasL_apply v θ).symm
  rw [e]
  exact (Graph.biasL (G := G) v).analyticAt θ

theorem analytic_goodSetPoly (z0 : ℝ) :
    AnalyticOnNhd ℝ (goodSetPoly (d := d) (wb := wb) z0) univ := by
  intro θ _
  unfold goodSetPoly affMinors minors
  fun_prop

theorem sum_sq_ne_zero_iff {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ i, f i ^ 2 ≠ 0 ↔ ∃ i, f i ≠ 0 := by
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))]
  simp

/-- The minors vanish iff the first row is a multiple of the second (if the second has a
nonzero `w`-part). -/
theorem affMinors_ne_zero_iff (z0 : ℝ) (θ : (layered d wb).Param) (j k : Fin (d 1))
    (hk : ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) :
    affMinors z0 θ j k ≠ 0 ↔ ∀ s : ℝ,
      (∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, j⟩ ≠ s * Graph.weight θ ⟨0, i⟩ ⟨1, k⟩) ∨
        Graph.bias θ ⟨1, j⟩ - z0 ≠ s * (Graph.bias θ ⟨1, k⟩ - z0) := by
  set W : Fin (d 0) → Fin (d 1) → ℝ := fun i k => Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ with hW
  set B : Fin (d 1) → ℝ := fun k => Graph.bias θ ⟨1, k⟩ - z0 with hB
  have hnn1 : 0 ≤ minors θ j k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _
  have hnn2 : 0 ≤ ∑ i : Fin (d 0), (W i j * B k - W i k * B j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : affMinors z0 θ j k = 0 ↔
      (∀ i i', W i j * W i' k - W i' j * W i k = 0) ∧ ∀ i, W i j * B k - W i k * B j = 0 := by
    have e : affMinors z0 θ j k = minors θ j k
        + ∑ i : Fin (d 0), (W i j * B k - W i k * B j) ^ 2 := rfl
    rw [e, add_eq_zero_iff_of_nonneg hnn1 hnn2, minors,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [Finset.mem_univ, true_implies,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), pow_eq_zero_iff two_ne_zero]
    rfl
  rw [Ne, hzero]
  constructor
  · intro h s
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2⟩ := hne
    apply h
    refine ⟨fun i i' => ?_, fun i => ?_⟩
    · show W i j * W i' k - W i' j * W i k = 0
      rw [show W i j = s * W i k from h1 i, show W i' j = s * W i' k from h1 i']; ring
    · show W i j * B k - W i k * B j = 0
      rw [show W i j = s * W i k from h1 i, show B j = s * B k from h2]; ring
  · rintro h ⟨h1, h2⟩
    obtain ⟨i0, hi0⟩ := hk
    set s := W i0 j / W i0 k with hs
    have hi0' : W i0 k ≠ 0 := hi0
    rcases h s with ⟨i, hi⟩ | hb
    · apply hi
      show W i j = s * W i k
      have := h1 i i0
      rw [hs, div_mul_eq_mul_div, eq_div_iff hi0']
      linarith
    · apply hb
      show B j = s * B k
      have := h2 i0
      rw [hs, div_mul_eq_mul_div, eq_div_iff hi0']
      linarith

theorem goodSetPoly_ne_zero_iff (θ : (layered d wb).Param) :
    goodSetPoly z0 θ ≠ 0 ↔ TwoCountGoodMulti z0 θ := by
  simp only [goodSetPoly, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, sum_sq_ne_zero_iff, TwoCountGoodMulti]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun j k hjk => (affMinors_ne_zero_iff z0 θ j k (h2 k)).mp
      (h3 (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩))⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun p hp => ?_⟩
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.mp hp
    exact (affMinors_ne_zero_iff z0 θ p.1 p.2 (h2 p.2)).mpr (h3 p.1 p.2 hne)

theorem goodSetMulti_eq (z0 : ℝ) :
    {θ : (layered d wb).Param | TwoCountGoodMulti z0 θ} = {θ | goodSetPoly z0 θ ≠ 0} := by
  ext θ
  exact (goodSetPoly_ne_zero_iff θ).symm

/-- **The good set of `app-thm:two-count` is open.** -/
theorem isOpen_goodSetMulti (z0 : ℝ) :
    IsOpen {θ : (layered d wb).Param | TwoCountGoodMulti z0 θ} := by
  rw [goodSetMulti_eq]
  exact isOpen_ne_fun (analytic_goodSetPoly z0).continuous continuous_const

/-- A good parameter: in case (a) (biases) `w_k = e_0`, `b_k = k`; in case (b) (`d_0 ≥ 2`)
`w_k = e_0 + k e_1`, no biases needed; all `a_{k,o} = 1`. -/
theorem exists_goodMulti (hd : ∀ ℓ, 0 < d ℓ) (z0 : ℝ) (hcase : wb ∨ 2 ≤ d 0) :
    ∃ θ : (layered d wb).Param, TwoCountGoodMulti z0 θ := by
  let w : LayeredVertex d → LayeredVertex d → ℝ := fun a v =>
    if a.1 = 0 then (if a.2.val = 0 then 1 else if a.2.val = 1 then (v.2.val : ℝ) else 0) else 1
  let b : LayeredVertex d → ℝ := fun v => (v.2.val : ℝ)
  set θ : (layered d wb).Param := Graph.paramOf w b with hθ
  have hW0 : ∀ (i : Fin (d 0)) (k : Fin (d 1)), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩
      = if i.val = 0 then 1 else if i.val = 1 then (k.val : ℝ) else 0 := by
    intro i k
    rw [hθ, Graph.weight_paramOf, if_pos (by simp [layered.adj_iff])]
    simp [w]
  have hW1 : ∀ (k : Fin (d 1)) (o : Fin (d 2)), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ = 1 := by
    intro k o
    rw [hθ, Graph.weight_paramOf, if_pos (by simp [layered.adj_iff])]
    simp [w]
  refine ⟨θ, fun k => ⟨⟨0, hd 2⟩, by rw [hW1]; norm_num⟩,
    fun k => ⟨⟨0, hd 0⟩, by rw [hW0]; norm_num⟩, fun j k hjk s => ?_⟩
  have hjk' : (j.val : ℝ) ≠ k.val := fun h => hjk (Fin.ext (by exact_mod_cast h))
  rcases hcase with hwb | h2
  · -- with biases: compare the coordinate `0` and the biases
    by_cases hs : s = 1
    · right
      subst hs
      have hb : ∀ k : Fin (d 1), Graph.bias θ ⟨1, k⟩ = k.val := by
        intro k
        rw [hθ, Graph.bias_paramOf, if_pos ⟨hwb, ⟨⟨0, ⟨0, hd 0⟩⟩, rfl⟩⟩]
      rw [hb, hb, one_mul]
      intro h
      exact hjk' (by linarith)
    · left
      refine ⟨⟨0, hd 0⟩, ?_⟩
      rw [hW0, hW0]
      simp only [↓reduceIte, mul_one]
      exact fun h => hs h.symm
  · left
    by_cases hs : s = 1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hW0, hW0, hs, one_mul]
      simpa using hjk'
    · refine ⟨⟨0, hd 0⟩, ?_⟩
      rw [hW0, hW0]
      simp only [↓reduceIte, mul_one]
      exact fun h => hs h.symm

/-- **The good set of `app-thm:two-count` is dense**: in case (a) (with biases, any `d_0 ≥ 1`)
and in case (b) (`d_0 ≥ 2`). -/
theorem dense_goodSetMulti (hd : ∀ ℓ, 0 < d ℓ) (z0 : ℝ) (hcase : wb ∨ 2 ≤ d 0) :
    Dense {θ : (layered d wb).Param | TwoCountGoodMulti z0 θ} := by
  obtain ⟨θ0, hθ0⟩ := exists_goodMulti hd z0 hcase
  rw [goodSetMulti_eq]
  exact Family.dense_ne_zero_of_analytic (analytic_goodSetPoly z0)
    ((goodSetPoly_ne_zero_iff θ0).mpr hθ0)

/-- **Theorem `app-thm:two-count`, any number of outputs.** Two-layer network `(d_0, m, d_2)`,
`σ = c_± |z - z₀|^r` (`powerAbout cp cm z₀ r`, `r > 0`) of class (P) and not a polynomial.
Case (a): with biases (`wb`), any `d_0 ≥ 1`; case (b): without biases, `z₀ = 0`, `d_0 ≥ 2`
(hypothesis `wb ∨ (z₀ = 0 ∧ 2 ≤ d_0)`). Let `U` be the set of parameters with all `a_k ≠ 0`,
all `w_k ≠ 0` and the affine functions `⟨w_k, x⟩ + b_k - z₀` pairwise non-proportional. Then
`U` is open and dense, `N(θ) = span {ζ_1(θ), …, ζ_m(θ)}` on `U`, the `m` functions
`Λ_k = ½(‖w_k‖² + (b_k - z₀)²) - (r/2)‖a_k‖²` are conservation laws on `ℝ^D` with linearly
independent gradients at every point of `U`, and every conservation law on an open subset of
`U` is locally a `C¹` function of `Λ_1, …, Λ_m` ("exactly `m` independent laws"). -/
theorem two_count_multi (hd : ∀ ℓ, 0 < d ℓ) (hr0 : 0 < r) (hcls : ClassPNonPoly cp cm r)
    (hcase : wb ∨ (z0 = 0 ∧ 2 ≤ d 0)) :
    let U := {θ : (layered d wb).Param | TwoCountGoodMulti z0 θ}
    IsOpen U ∧ Dense U ∧
      (∀ θ ∈ U, ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ
        = layered.zetaSpan 1 (-z0) r θ) ∧
      (∀ v : (layered d wb).Hidden,
        ((layered d wb).family (powerAbout cp cm z0 r) {z0}).IsLaw Set.univ
          (Graph.Lambda 1 (-z0) r v.1)) ∧
      (∀ θ ∈ U, LinearIndependent ℝ
        fun v : (layered d wb).Hidden => ∇ (Graph.Lambda 1 (-z0) r v.1) θ) ∧
      ∀ U' ⊆ U, ∀ H : (layered d wb).Param → ℝ,
        ((layered d wb).family (powerAbout cp cm z0 r) {z0}).IsLaw U' H →
        ∀ θ₀ ∈ U', ∃ N ∈ 𝓝 θ₀, ∃ W : Set ((layered d wb).Hidden → ℝ), IsOpen W ∧
          ∃ Ψ : ((layered d wb).Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
            ∀ θ ∈ N, (fun v : (layered d wb).Hidden => Graph.Lambda 1 (-z0) r v.1 θ) ∈ W ∧
              H θ = Ψ fun v : (layered d wb).Hidden => Graph.Lambda 1 (-z0) r v.1 θ := by
  intro U
  have hbias : wb ∨ z0 = 0 := hcase.imp id And.left
  have hσ := propertyH_powerAbout cp cm z0 hr0
  have hK : ∀ z, z ∉ ({z0} : Set ℝ) → DifferentiableAt ℝ (powerAbout cp cm z0 r) z :=
    fun z hz => (isActivation_powerAbout cp cm z0 hr0).differentiableAt hz
  have hbiasv : ∀ v : LayeredVertex d, (layered d wb).IsHidden v →
      (layered d wb).biased v ∨ -z0 = 0 := by
    intro v hv
    rcases hbias with hwb | hz
    · left
      have := (layered.isHidden_iff hd v).mp hv
      exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    · right; simp [hz]
  have hbias' : (∀ v, (layered d wb).IsHidden v → (layered d wb).biased v) ∨ -z0 = 0 := by
    rcases hbias with hwb | hz
    · left
      intro v hv
      have := (layered.isHidden_iff hd v).mp hv
      exact ⟨hwb, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    · right; simp [hz]
  have hnd : ∀ θ ∈ U, ∀ v, (layered d wb).IsHidden v →
      (∃ a, (layered d wb).adj a v ∧ 1 * Graph.weight θ a v ≠ 0) ∨
        ((layered d wb).biased v ∧ 1 * Graph.bias θ v + -z0 ≠ 0) := by
    intro θ hθ v hv
    left
    obtain ⟨ℓ, k⟩ := v
    have h1 := (layered.isHidden_iff hd _).mp hv
    have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
    subst hℓ
    obtain ⟨i, hi⟩ := hθ.2.1 k
    exact ⟨⟨0, i⟩, by rw [layered.adj_iff]; simp, by rw [one_mul]; exact hi⟩
  have hker : ∀ θ ∈ U, ((layered d wb).family (powerAbout cp cm z0 r) {z0}).kernel θ
      = layered.zetaSpan 1 (-z0) r θ := fun θ hθ =>
    kernel_eq_zetaSpan_multi hd hr0 hcls hbias θ hθ.1 hθ.2.1 hθ.2.2
  refine ⟨isOpen_goodSetMulti z0, dense_goodSetMulti hd z0 (hcase.imp id And.right), hker,
    fun v => Graph.isLaw_Lambda hσ hK v.2 (hbiasv v.1 v.2),
    fun θ hθ => Graph.linearIndependent_gradient_Lambda 1 (-z0) r θ (hnd θ hθ),
    fun U' hU' H hH θ₀ hθ₀ => ?_⟩
  refine Graph.IsLaw.exists_eq_comp_Lambda hσ hK hbias' (S := U')
    (fun θ hθ => hnd θ (hU' hθ)) subset_closure (fun θ hθ _ => ?_) hH hθ₀
  rw [hker θ (hU' hθ), layered.zetaSpan]
  congr 1
  ext ξ
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, Graph.gradient_Lambda _ _ _ _ _⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, Graph.gradient_Lambda _ _ _ _ _⟩

end TwoCount

end ConservationLaws
