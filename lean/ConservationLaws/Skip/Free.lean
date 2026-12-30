/-
Moving the pre-activations along the level sets of the balances: Lemma `app-m-lem:free`
(sections/appendix/d-monomial.tex), in the form used in the proof of Theorem `dag-thm:skip`
(sections/appendix/h-dag.tex).

Paper: "Let `1 ≤ j ≤ h - 1`, and let `θ` and the input `x` be such that the vectors `W_ℓ[k, :]`
and `a^{ℓ-1}_0` are linearly independent for all homogeneous layers `ℓ ≤ j` and all `k`. Then for
all `p^1 ∈ ℝ^{d_1}, …, p^j ∈ ℝ^{d_j}` there is a vector `τ ∈ 𝒯_θ`, with zero entries at the matrices
`W_{j+1}, …, W_h`, such that `∂_τ u^ℓ_0 = p^ℓ` for all `ℓ ≤ j`."

Here for the layered network `N = layered d False`, whose parameters `ϑ` are read as parameters
of the network with skip connections without skip weights (`ext ϑ`), at an input `x`:

* `gram σ ϑ x v` is the Gram determinant of the row `W_ℓ[k, :]` of the weights into `v = (ℓ, k)`
  and of the activations `a^{ℓ-1}(x)` (it vanishes exactly when the two vectors are linearly
  dependent; only its nonvanishing is used);
* for prescribed weights `w'` above layer `J`, prescribed derivatives `β'` of the laws `Λ_v` of the
  neurons of the layers `≤ J`, and prescribed derivatives `P` of the pre-activations of the layers
  `1, …, J`, the direction `dir` has these weights and derivatives (`weight_dir_above`,
  `fderiv_Lambda_dir`, `fderiv_pre_dir`), if the Gram determinants of the layers `1, …, J` do not
  vanish. It is constructed row by row from the top layer `J` down: the row of the neuron `v` is
  the combination of `W_ℓ[k, :]` and `a^{ℓ-1}(x)` with the prescribed products with both vectors.
  (The paper argues by contradiction; with `β' = 0` and `w' = 0` the direction is the `τ` of the
  lemma, and `Λ_v` for `v` above `J` is stationary since `τ` vanishes there.)
* `surjective_fderiv_constraints`: hence the differential of
  `ϑ ↦ (weights above J, Λ_v (v ≤ J), u_v (v ∈ Fr))` is onto, for any set `Fr` of neurons of the
  layers `1, …, J`.
* `gram_ϑ1_ne_zero`: at the parameter `ϑ1` whose rows are `(1, 0, …, 0)` and the input
  `(1, …, 1)` the Gram determinant of a neuron of layer `ℓ ≥ 1` is `d_{ℓ-1} - 1`, nonzero if
  `d_{ℓ-1} ≥ 2` (the second statement of the lemma; genericity is in `Generic.lean`).
-/
import ConservationLaws.Skip.Inject

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val}

theorem layered_le (a v : LayeredVertex d) (hav : (layered d False).adj a v) :
    (skipLayered d S hS).adj a v := Or.inl hav

/-- A parameter of the layered network as a parameter without skip weights. -/
noncomputable def ext (ϑ : (layered d False).Param) : (skipLayered d S hS).Param :=
  Graph.subExt ϑ

theorem weight_ext (ϑ : (layered d False).Param) (a v : LayeredVertex d) :
    Graph.weight (ext (S := S) (hS := hS) ϑ) a v = Graph.weight ϑ a v :=
  Graph.weight_subExt layered_le ϑ a v

theorem bias_ext (ϑ : (layered d False).Param) (v : LayeredVertex d) :
    Graph.bias (ext (S := S) (hS := hS) ϑ) v = 0 := Graph.bias_subExt ϑ v

theorem noSkip_ext (ϑ : (layered d False).Param) : NoSkip (ext (S := S) (hS := hS) ϑ) :=
  fun a v hav => by rw [weight_ext]; exact Graph.weight_of_not_adj ϑ hav

/-- `ext` as a continuous linear map. -/
noncomputable def extL : (layered d False).Param →L[ℝ] (skipLayered d S hS).Param :=
  Graph.subExtL (skipLayered d S hS) (layered d False)

@[simp] theorem extL_apply (ϑ : (layered d False).Param) :
    extL (S := S) (hS := hS) ϑ = ext ϑ := rfl

theorem nbN (v : LayeredVertex d) : ¬ (layered d False).biased v := fun h => h.1

/-! ### Gram determinants -/

section gram

variable (σ : ℝ → ℝ) (ϑ : (layered d False).Param) (x : (skipLayered d S hS).Input → ℝ)

/-- The activations `a^{ℓ-1}(x)` of the antecedents of `v = (ℓ, k)` in `N`, zero elsewhere. -/
noncomputable def rowA (v a : LayeredVertex d) : ℝ :=
  if (layered d False).adj a v then (skipLayered d S hS).act σ (ext ϑ) x a else 0

/-- The Gram determinant of the row of weights into `v` and of the activations `a^{ℓ-1}(x)`. -/
noncomputable def gram (v : LayeredVertex d) : ℝ :=
  (∑ a, Graph.weight ϑ a v ^ 2) * (∑ a, rowA σ ϑ x v a ^ 2)
    - (∑ a, Graph.weight ϑ a v * rowA σ ϑ x v a) ^ 2

end gram

/-! ### The direction -/

/-- The solution of the `2 × 2` system with Gram matrix `(nWW, nWA; nWA, nAA)`. -/
noncomputable def solve2 (nWW nWA nAA s g : ℝ) : ℝ × ℝ :=
  ((s * nAA - g * nWA) / (nWW * nAA - nWA ^ 2), (g * nWW - s * nWA) / (nWW * nAA - nWA ^ 2))

theorem solve2_spec {nWW nWA nAA s g : ℝ} (hΔ : nWW * nAA - nWA ^ 2 ≠ 0) :
    (solve2 nWW nWA nAA s g).1 * nWW + (solve2 nWW nWA nAA s g).2 * nWA = s ∧
      (solve2 nWW nWA nAA s g).1 * nWA + (solve2 nWW nWA nAA s g).2 * nAA = g := by
  unfold solve2
  constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ] <;>
    ring

section dir

variable (σ : ℝ → ℝ) (ϑ : (layered d False).Param) (x : (skipLayered d S hS).Input → ℝ)
  (r : ℝ) (J : ℕ) (w' : LayeredVertex d → LayeredVertex d → ℝ) (β' P : LayeredVertex d → ℝ)

/-- The prescribed product of the row of `τ` into `v` with `a^{ℓ-1}(x)`. -/
noncomputable def gTarget (v : LayeredVertex d) : ℝ :=
  P v - ∑ a, Graph.weight ϑ a v * (if (skipLayered d S hS).IsInput a then 0
    else deriv σ ((skipLayered d S hS).pre σ (ext ϑ) x a) * P a)

/-- The coefficients of the row of `τ` into `v` in the basis `W_ℓ[k, :]`, `a^{ℓ-1}(x)`, defined
from the top layer down. -/
noncomputable def coef : LayeredVertex d → ℝ × ℝ :=
  (layered d False).wf_flip.fix fun v rec =>
    solve2 (∑ a, Graph.weight ϑ a v ^ 2) (∑ a, Graph.weight ϑ a v * rowA σ ϑ x v a)
      (∑ a, rowA σ ϑ x v a ^ 2)
      (β' v + r * ∑ t, if hvt : (layered d False).adj v t then Graph.weight ϑ v t *
        (if J < t.1.val then w' v t
          else (rec t hvt).1 * Graph.weight ϑ v t + (rec t hvt).2 * rowA σ ϑ x t v) else 0)
      (gTarget σ ϑ x P v)

/-- The weights of the direction `τ`. -/
noncomputable def dirW (a v : LayeredVertex d) : ℝ :=
  if J < v.1.val then w' a v
  else (coef σ ϑ x r J w' β' P v).1 * Graph.weight ϑ a v
    + (coef σ ϑ x r J w' β' P v).2 * rowA σ ϑ x v a

theorem coef_eq (v : LayeredVertex d) :
    coef σ ϑ x r J w' β' P v =
      solve2 (∑ a, Graph.weight ϑ a v ^ 2) (∑ a, Graph.weight ϑ a v * rowA σ ϑ x v a)
        (∑ a, rowA σ ϑ x v a ^ 2)
        (β' v + r * ∑ t, Graph.weight ϑ v t * dirW σ ϑ x r J w' β' P v t)
        (gTarget σ ϑ x P v) := by
  rw [coef, WellFounded.fix_eq]
  refine congrArg (fun s => solve2 _ _ _ s _)
    (congrArg (β' v + r * ·) (Finset.sum_congr rfl fun t _ => ?_))
  by_cases hvt : (layered d False).adj v t
  · rw [dif_pos hvt]; rfl
  · rw [dif_neg hvt, Graph.weight_of_not_adj ϑ hvt, zero_mul]

/-- **The direction** `τ`. -/
noncomputable def dir : (layered d False).Param :=
  Graph.paramOf (dirW σ ϑ x r J w' β' P) (fun _ => 0)

theorem weight_dir (a v : LayeredVertex d) :
    Graph.weight (dir σ ϑ x r J w' β' P) a v =
      if (layered d False).adj a v then dirW σ ϑ x r J w' β' P a v else 0 :=
  Graph.weight_paramOf _ _ a v

theorem weight_dir_above {a v : LayeredVertex d} (hav : (layered d False).adj a v)
    (hv : J < v.1.val) : Graph.weight (dir σ ϑ x r J w' β' P) a v = w' a v := by
  rw [weight_dir, if_pos hav, dirW, if_pos hv]

/-- The row of `τ` into `v` has the prescribed products with `W_ℓ[k, :]` and `a^{ℓ-1}(x)`. -/
theorem dir_row_spec {v : LayeredVertex d} (hvJ : v.1.val ≤ J) (hg : gram σ ϑ x v ≠ 0) :
    ∑ a, Graph.weight ϑ a v * Graph.weight (dir σ ϑ x r J w' β' P) a v
        = β' v + r * ∑ t, Graph.weight ϑ v t * dirW σ ϑ x r J w' β' P v t ∧
      ∑ a, rowA σ ϑ x v a * Graph.weight (dir σ ϑ x r J w' β' P) a v = gTarget σ ϑ x P v := by
  have hrow : ∀ a, Graph.weight (dir σ ϑ x r J w' β' P) a v =
      (coef σ ϑ x r J w' β' P v).1 * Graph.weight ϑ a v
        + (coef σ ϑ x r J w' β' P v).2 * rowA σ ϑ x v a := by
    intro a
    rw [weight_dir]
    split_ifs with hav
    · rw [dirW, if_neg (by omega)]
    · rw [Graph.weight_of_not_adj ϑ hav, rowA, if_neg hav]; ring
  have hspec := solve2_spec (s := β' v + r * ∑ t, Graph.weight ϑ v t * dirW σ ϑ x r J w' β' P v t)
    (g := gTarget σ ϑ x P v) hg
  rw [← coef_eq] at hspec
  constructor
  · rw [← hspec.1]
    simp only [hrow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> ring
  · rw [← hspec.2]
    simp only [hrow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_ <;> ring

/-- The derivative of the law `Λ_v` (with `p = 1`, `q = 0`) of `N`. -/
theorem fderiv_Lambda_apply (v : LayeredVertex d) (τ : (layered d False).Param) :
    fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ τ
      = ∑ a, Graph.weight ϑ a v * Graph.weight τ a v
        - r * ∑ t, Graph.weight ϑ v t * Graph.weight τ v t := by
  rw [← inner_gradient_eq_fderiv, real_inner_comm, Graph.gradient_Lambda, Graph.inner_eq]
  simp only [Graph.weight_zeta, Graph.bias_zeta, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul]
  have t1 : ∑ a, ∑ t, (if t = v then 1 * Graph.weight ϑ a t * Graph.weight τ a t else 0)
      = ∑ a, Graph.weight ϑ a v * Graph.weight τ a v :=
    Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq']; simp
  have t2 : ∑ a, ∑ t, (if a = v then -(r * Graph.weight ϑ a t) * Graph.weight τ a t else 0)
      = -(r * ∑ t, Graph.weight ϑ v t * Graph.weight τ v t) := by
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
    simp [Finset.mul_sum, mul_assoc]
  have t3 : ∑ u, (if u = v then (if (layered d False).biased u then
      1 * Graph.bias ϑ u * Graph.bias τ u + 0 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by simp [nbN u]
  rw [t1, t2, t3]; ring

/-- **`τ` keeps the laws `Λ_v` of the layers `≤ J` moving with the prescribed speeds.** -/
theorem fderiv_Lambda_dir {v : LayeredVertex d} (hvJ : v.1.val ≤ J) (hg : gram σ ϑ x v ≠ 0) :
    fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) ϑ (dir σ ϑ x r J w' β' P) = β' v := by
  rw [fderiv_Lambda_apply, (dir_row_spec σ ϑ x r J w' β' P hvJ hg).1]
  have : ∑ t, Graph.weight ϑ v t * Graph.weight (dir σ ϑ x r J w' β' P) v t
      = ∑ t, Graph.weight ϑ v t * dirW σ ϑ x r J w' β' P v t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [weight_dir]
    split_ifs with hvt
    · rfl
    · rw [Graph.weight_of_not_adj ϑ hvt, zero_mul, zero_mul]
  rw [this]; ring

/-- The derivative of a pre-activation of the network with skip connections along `N`. -/
theorem fderiv_pre_ext {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (ϑ τ : (layered d False).Param)
    (x : (skipLayered d S hS).Input → ℝ) (v : LayeredVertex d) :
    fderiv ℝ (fun ϑ' => (skipLayered d S hS).pre σ (ext ϑ') x v) ϑ τ
      = fderiv ℝ (fun θ => (skipLayered d S hS).pre σ θ x v) (ext ϑ) (ext τ) := by
  have h : HasFDerivAt (fun ϑ' => (skipLayered d S hS).pre σ (ext ϑ') x v)
      ((fderiv ℝ (fun θ => (skipLayered d S hS).pre σ θ x v) (ext ϑ)).comp extL) ϑ :=
    (Graph.differentiableAt_pre' hσ (ext ϑ) x v).hasFDerivAt.comp ϑ
      (extL (S := S) (hS := hS)).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- **`τ` moves the pre-activations of the layers `1, …, J` with the prescribed speeds.** -/
theorem fderiv_pre_dir (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hg : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ J → gram σ ϑ x v ≠ 0)
    (v : LayeredVertex d) (hv1 : 1 ≤ v.1.val) (hvJ : v.1.val ≤ J) :
    fderiv ℝ (fun ϑ' => (skipLayered d S hS).pre σ (ext ϑ') x v) ϑ (dir σ ϑ x r J w' β' P)
      = P v := by
  rw [fderiv_pre_ext hσ]
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    rw [Graph.fderiv_pre_eq hσ, bias_ext, add_zero, Finset.sum_add_distrib]
    have h1 : ∑ a, Graph.weight (ext (S := S) (hS := hS) (dir σ ϑ x r J w' β' P)) a v *
          (skipLayered d S hS).act σ (ext ϑ) x a
        = gTarget σ ϑ x P v := by
      rw [← (dir_row_spec σ ϑ x r J w' β' P hvJ (hg v hv1 hvJ)).2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [weight_ext, rowA]
      split_ifs with hav
      · ring
      · rw [Graph.weight_of_not_adj _ hav]; ring
    have h2 : ∑ a, Graph.weight (ext (S := S) (hS := hS) ϑ) a v *
          (if (skipLayered d S hS).IsInput a then 0
            else deriv σ ((skipLayered d S hS).pre σ (ext ϑ) x a) *
              fderiv ℝ (fun θ => (skipLayered d S hS).pre σ θ x a) (ext ϑ)
                (ext (dir σ ϑ x r J w' β' P)))
        = ∑ a, Graph.weight ϑ a v * (if (skipLayered d S hS).IsInput a then 0
            else deriv σ ((skipLayered d S hS).pre σ (ext ϑ) x a) * P a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [weight_ext]
      by_cases hav : (layered d False).adj a v
      · split_ifs with hin
        · rfl
        · have hav' : a.1.val + 1 = v.1.val := hav
          have ha1 : 1 ≤ a.1.val := by
            by_contra hlt
            exact hin ((isInput_iff hd a).mpr (by omega))
          rw [ih a hav ha1 (by omega)]
      · rw [Graph.weight_of_not_adj ϑ hav, zero_mul, zero_mul]
    rw [h1, h2, gTarget]
    ring

end dir

/-! ### The differential of the constraints is onto -/

section constraints

variable (σ : ℝ → ℝ) (x : (skipLayered d S hS).Input → ℝ) (r : ℝ) (J : ℕ)
  (Fr : LayeredVertex d → Prop)

/-- The index set of the constraints: the weights above layer `J`, the laws `Λ_v` of the hidden
neurons of the layers `≤ J`, and the pre-activations of the neurons of `Fr`. -/
abbrev CIdx := {e : (layered d False).Edge // J < e.1.2.1.val}
  ⊕ {v : LayeredVertex d // (layered d False).IsHidden v ∧ v.1.val ≤ J} ⊕ {v : LayeredVertex d // Fr v}

/-- The constraints. -/
noncomputable def constraints (ϑ : (layered d False).Param) : CIdx J Fr → ℝ
  | Sum.inl e => Graph.weight ϑ e.1.1.1 e.1.1.2
  | Sum.inr (Sum.inl v) => Graph.Lambda (G := layered d False) 1 0 r v.1 ϑ
  | Sum.inr (Sum.inr v) => (skipLayered d S hS).pre σ (ext ϑ) x v.1

theorem contDiff_constraints {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ (constraints (S := S) (hS := hS) σ x r J Fr) := by
  refine contDiff_pi.mpr fun i => ?_
  rcases i with e | v | v
  · exact Graph.contDiff_weight _ _
  · exact Graph.contDiff_Lambda _ _ _ _
  · exact (Graph.contDiff_pre hσ x v.1).comp (extL (S := S) (hS := hS)).contDiff

theorem fderiv_constraints_apply {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (ϑ τ : (layered d False).Param) (i : CIdx J Fr) :
    fderiv ℝ (constraints (S := S) (hS := hS) σ x r J Fr) ϑ τ i
      = fderiv ℝ (fun ϑ => constraints (S := S) (hS := hS) σ x r J Fr ϑ i) ϑ τ := by
  have hd : ∀ i, DifferentiableAt ℝ (fun ϑ => constraints (S := S) (hS := hS) σ x r J Fr ϑ i) ϑ :=
    fun i => ((contDiff_pi.mp (contDiff_constraints x r J Fr hσ) i).differentiable
      (by simp)) ϑ
  rw [fderiv_pi hd]
  rfl

/-- **Lemma `app-m-lem:free`, with prescribed speeds of all constraints.** If the Gram
determinants of the layers `1, …, J` do not vanish at `(ϑ, x)` and `Fr` consists of neurons of
the layers `1, …, J`, the differential of the constraints at `ϑ` is onto. -/
theorem surjective_fderiv_constraints (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {ϑ : (layered d False).Param}
    (hg : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ J → gram σ ϑ x v ≠ 0)
    (hFr : ∀ v, Fr v → 1 ≤ v.1.val ∧ v.1.val ≤ J) :
    Function.Surjective (fderiv ℝ (constraints (S := S) (hS := hS) σ x r J Fr) ϑ) := by
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  intro f
  let w' : LayeredVertex d → LayeredVertex d → ℝ := fun a v =>
    if hav : (layered d False).adj a v ∧ J < v.1.val then f (Sum.inl ⟨⟨(a, v), hav.1⟩, hav.2⟩)
    else 0
  let β' : LayeredVertex d → ℝ := fun v =>
    if hv : (layered d False).IsHidden v ∧ v.1.val ≤ J then f (Sum.inr (Sum.inl ⟨v, hv⟩)) else 0
  let P : LayeredVertex d → ℝ := fun v => if hv : Fr v then f (Sum.inr (Sum.inr ⟨v, hv⟩)) else 0
  refine ⟨dir σ ϑ x r J w' β' P, funext fun i => ?_⟩
  rw [fderiv_constraints_apply x r J Fr hσ]
  rcases i with e | v | v
  · show fderiv ℝ (fun ϑ => Graph.weight ϑ e.1.1.1 e.1.1.2) ϑ _ = _
    rw [(Graph.hasFDerivAt_weight _ _ ϑ).fderiv, Graph.weightL_apply,
      weight_dir_above σ ϑ x r J w' β' P e.1.2 e.2]
    simp only [w', dif_pos (show (layered d False).adj e.1.1.1 e.1.1.2 ∧ J < e.1.1.2.1.val
      from ⟨e.1.2, e.2⟩)]
  · show fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v.1) ϑ _ = _
    have hv1 : 1 ≤ v.1.1.val := by
      have := ((layered.isHidden_iff hd v.1).mp v.2.1).1; omega
    rw [fderiv_Lambda_dir σ ϑ x r J w' β' P v.2.2 (hg v.1 hv1 v.2.2)]
    simp only [β', dif_pos v.2]
  · show fderiv ℝ (fun ϑ' => (skipLayered d S hS).pre σ (ext ϑ') x v.1) ϑ _ = _
    rw [fderiv_pre_dir ϑ x r J w' β' P hd hσd hg v.1 (hFr v.1 v.2).1 (hFr v.1 v.2).2]
    simp only [P, dif_pos v.2]

end constraints

/-! ### Nondegenerate points -/

/-- The parameter of `N` whose rows are all `(1, 0, …, 0)`. -/
noncomputable def ϑ1 : (layered d False).Param :=
  Graph.paramOf (fun a _ => if a.2.val = 0 then 1 else 0) (fun _ => 0)

theorem weight_ϑ1 (a v : LayeredVertex d) :
    Graph.weight (ϑ1 (d := d)) a v
      = if a.1.val + 1 = v.1.val then (if a.2.val = 0 then 1 else 0) else 0 :=
  (Graph.weight_paramOf _ _ a v).trans (by simp only [layered.adj_iff])

/-- The input `(1, …, 1)`. -/
def oneIn : (skipLayered d S hS).Input → ℝ := fun _ => 1

/-- A sum over the antecedents in `N` of a neuron `v` of layer `ℓ ≥ 1` is a sum over the layer
`ℓ - 1`. -/
theorem sum_prev (v : LayeredVertex d) (hv : 1 ≤ v.1.val) (f : LayeredVertex d → ℝ)
    (hf : ∀ a : LayeredVertex d, a.1.val + 1 ≠ v.1.val → f a = 0) :
    ∑ a, f a = ∑ j : Fin (d ⟨v.1.val - 1, by omega⟩), f ⟨⟨v.1.val - 1, by omega⟩, j⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_single _ (fun m _ hm => ?_) (fun hm => absurd (Finset.mem_univ _) hm)
  refine Finset.sum_eq_zero fun j _ => hf _ fun h' => hm (Fin.ext ?_)
  simp only at h' ⊢; omega

theorem act_ϑ1 (hd : ∀ ℓ, 0 < d ℓ) {r : ℕ} (v : LayeredVertex d) :
    (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ1) oneIn v = 1 := by
  induction v using (skipLayered d S hS).acyclic.induction with
  | _ v ih =>
    by_cases hin : (skipLayered d S hS).IsInput v
    · rw [Graph.act_of_isInput _ _ _ hin]; rfl
    · rw [Graph.act_of_not_isInput _ _ _ hin, Graph.pre_eq, bias_ext, add_zero]
      have hv1 : 1 ≤ v.1.val := by
        by_contra hlt; exact hin ((isInput_iff hd v).mpr (by omega))
      have hl : v.1.val - 1 + 1 = v.1.val := by omega
      have : ∑ a, Graph.weight (ext (S := S) (hS := hS) ϑ1) a v *
          (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ1) oneIn a = 1 := by
        rw [sum_prev v hv1 _ (fun a ha => by rw [weight_ext, weight_ϑ1, if_neg ha, zero_mul]),
          Finset.sum_eq_single ⟨0, hd _⟩ (fun j _ hj => by
            rw [weight_ext, weight_ϑ1, if_pos hl, if_neg (fun h' => hj (Fin.ext h')), zero_mul])
            (fun hm => absurd (Finset.mem_univ _) hm)]
        rw [weight_ext, weight_ϑ1, if_pos hl, if_pos rfl, one_mul, ih _ (Or.inl hl)]
      rw [this, one_pow]

/-- **A nondegenerate point**: at `ϑ1` and the input `(1, …, 1)`, the Gram determinant of a
neuron of layer `ℓ ≥ 1` is `d_{ℓ-1} - 1`. -/
theorem gram_ϑ1 (hd : ∀ ℓ, 0 < d ℓ) {r : ℕ} (v : LayeredVertex d) (hv : 1 ≤ v.1.val) :
    gram (S := S) (hS := hS) (fun z => z ^ r) ϑ1 oneIn v
      = (d ⟨v.1.val - 1, by omega⟩ : ℝ) - 1 := by
  have hrow : ∀ a, rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ1 oneIn v a
      = if a.1.val + 1 = v.1.val then 1 else 0 := by
    intro a
    rw [rowA, act_ϑ1 hd]
    by_cases hav : a.1.val + 1 = v.1.val
    · rw [if_pos hav, if_pos (layered.adj_iff.mpr hav)]
    · rw [if_neg hav, if_neg (fun h' => hav (layered.adj_iff.mp h'))]
  have hz : ∀ a : LayeredVertex d, a.1.val + 1 ≠ v.1.val → Graph.weight (ϑ1 (d := d)) a v = 0 :=
    fun a ha => by rw [weight_ϑ1, if_neg ha]
  have hz' : ∀ a : LayeredVertex d, a.1.val + 1 ≠ v.1.val →
      rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ1 oneIn v a = 0 :=
    fun a ha => by rw [hrow, if_neg ha]
  have hl : ∀ j : Fin (d ⟨v.1.val - 1, by omega⟩),
      (⟨⟨v.1.val - 1, by omega⟩, j⟩ : LayeredVertex d).1.val + 1 = v.1.val :=
    fun j => by show v.1.val - 1 + 1 = v.1.val; omega
  have hsingle : ∀ (g : Fin (d ⟨v.1.val - 1, by omega⟩) → ℝ),
      (∀ j : Fin (d ⟨v.1.val - 1, by omega⟩), j.val ≠ 0 → g j = 0) →
      ∑ j, g j = g ⟨0, hd _⟩ := fun g hg =>
    Finset.sum_eq_single _ (fun j _ hj => hg j fun h' => hj (Fin.ext h'))
      (fun hm => absurd (Finset.mem_univ _) hm)
  have e1 : ∑ a, Graph.weight (ϑ1 (d := d)) a v ^ 2 = 1 := by
    rw [sum_prev v hv _ fun a ha => by rw [hz a ha]; ring, hsingle]
    · rw [weight_ϑ1, if_pos (hl _), if_pos rfl]; ring
    · intro j hj; rw [weight_ϑ1, if_pos (hl _), if_neg hj]; ring
  have e2 : ∑ a, rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ1 oneIn v a ^ 2
      = d ⟨v.1.val - 1, by omega⟩ := by
    rw [sum_prev v hv _ fun a ha => by rw [hz' a ha]; ring]
    simp only [hrow, if_pos (hl _)]
    simp
  have e3 : ∑ a, Graph.weight (ϑ1 (d := d)) a v
      * rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ1 oneIn v a = 1 := by
    rw [sum_prev v hv _ fun a ha => by rw [hz a ha]; ring, hsingle]
    · rw [weight_ϑ1, if_pos (hl _), if_pos rfl, hrow, if_pos (hl _)]; ring
    · intro j hj; rw [weight_ϑ1, if_pos (hl _), if_neg hj]; ring
  rw [gram, e1, e2, e3]; ring

theorem gram_ϑ1_ne_zero (hd : ∀ ℓ, 0 < d ℓ) {r : ℕ} (v : LayeredVertex d) (hv : 1 ≤ v.1.val)
    (hw : 2 ≤ d ⟨v.1.val - 1, by omega⟩) :
    gram (S := S) (hS := hS) (fun z => z ^ r) ϑ1 oneIn v ≠ 0 := by
  rw [gram_ϑ1 hd v hv]
  have : (2 : ℝ) ≤ d ⟨v.1.val - 1, by omega⟩ := by exact_mod_cast hw
  linarith

end skipLayered

end ConservationLaws
