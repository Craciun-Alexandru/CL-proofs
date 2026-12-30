/-
The motion step of the proof of Lemma `pt-insert`.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Lemma
`pt-insert`, paragraphs "We move `θ` …" and "Next we change `τ` …"; Lemma `app-m-lem:free`
(sections/appendix/d-monomial.tex).

Notation as in `ConservationLaws.Poly.InsertLemma` and `ConservationLaws.Poly.IsoScale`. Fix a layer
`2 ≤ ℓ ≤ h - 1` and a parameter `θ₀`.

* `layered.Above d ℓ`: the neurons above the layer `ℓ` (the hidden ones and the output);
  `layered.rescaleAbove ℓ r (η, θ)`: the rescaling of `θ` by `η ∈ ℝ^{Above}`, and
  `layered.fderiv_rescaleAbove`: its derivative at `(0, θ₀)` is `(η', θ') ↦ θ' + ∑_b η'_b ζ_b(θ₀)`.
* `layered.motionMap s ℓ (η, θ)`: the weights of `θ` into the layers above `ℓ`, the
  pre-activations `û` of the layer `ℓ`, and the numbers `Λ_v` of the rescaled parameter for all
  vertices `v` of the layers `≥ 2` (for the output `Λ_o = ½ ‖W_h‖²`).
* `layered.fderiv_motionMap_surjective`: the differential of `motionMap` at `(0, θ₀)` is onto if
  the Gram determinants of the rows of the layers `2, …, ℓ` with the activations below do not
  vanish and every neuron above `ℓ` has a nonzero weight into it. In the `η`-directions this is
  the independence of the gradients `ζ_b`, `b` above `ℓ` (`layered.gramMap_surjective`); in the
  layers `≤ ℓ` it is Lemma `app-m-lem:free` (`skipLayered.dir`, with the empty set of skip
  connections and without conditions in the layer `1`).
* `layered.isoSum_eventually_eq_zero`: hence if `∑_k c_k Ŝ_k û_k^p` vanishes near `θ₀` on the
  level set of the `Λ_{i,j}`, `2 ≤ i ≤ h - 1`, and of `‖W_h‖²`, it vanishes near `θ₀`.
* `layered.isoMotion`: **the motion step `IsoMotion`**, for `d_1, …, d_{h-2} ≥ 2`, with the
  generic function `layered.motionGeneric`.

The paper first moves `θ` with `τ` fixed (using that `pt-iso` is polynomial in `u`) and then
rescales `τ`; here both moves are made at once by one submersion, so that no polynomial
structure in `u` is needed: the left side of `pt-iso` depends only on `τ` and `u`
(`layered.isoSum_congr`) and is multiplied by `exp(η_o)` under the rescaling
(`layered.isoSum_rescale`).
-/
import ConservationLaws.Poly.IsoScale
import ConservationLaws.Skip.Free

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped Classical RealInnerProductSpace Gradient ContDiff

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

theorem not_biased (v : LayeredVertex d) : ¬ (layered d False).biased v := fun h => h.1

theorem differentiable_leadAct (s : _root_.Polynomial ℝ) : Differentiable ℝ (leadAct s) :=
  (differentiable_const _).mul (differentiable_pow _)

theorem contDiff_leadAct (s : _root_.Polynomial ℝ) : ContDiff ℝ ∞ (leadAct s) :=
  contDiff_const.mul (contDiff_id.pow _)

/-! ### The layered network with the empty set of skip connections -/

/-- The empty set of skip connections. -/
def noSkipEdge (_ _ : LayeredVertex d) : Prop := False

theorem noSkipEdge_le (a v : LayeredVertex d) (hav : noSkipEdge a v) : a.1.val + 2 ≤ v.1.val :=
  hav.elim

theorem pre_noSkip (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered d False).Param) :
    ∀ v : LayeredVertex d,
      (skipLayered d noSkipEdge noSkipEdge_le).pre σ (skipLayered.ext ϑ) (fun _ => 1) v
        = (layered d False).pre σ ϑ (inp 1) v := by
  intro v
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, skipLayered.bias_ext, add_zero, pre_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [skipLayered.weight_ext]
    by_cases hav : (layered d False).adj a v
    · congr 1
      by_cases ha : a.1.val = 0
      · rw [Graph.act_of_isInput _ _ _ ((skipLayered.isInput_iff hpos a).2 ha),
          act_inp_of_layer_zero hpos _ _ 1 ha]
      · rw [Graph.act_of_not_isInput _ _ _ (fun hin => ha ((skipLayered.isInput_iff hpos a).1 hin)),
          act_layer_pos hpos _ _ _ a (by omega), ih a hav]
    · rw [Graph.weight_of_not_adj ϑ hav, zero_mul, zero_mul]

theorem act_noSkip (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (ϑ : (layered d False).Param)
    (a : LayeredVertex d) :
    (skipLayered d noSkipEdge noSkipEdge_le).act σ (skipLayered.ext ϑ) (fun _ => 1) a
      = (layered d False).act σ ϑ (inp 1) a := by
  by_cases ha : a.1.val = 0
  · rw [Graph.act_of_isInput _ _ _ ((skipLayered.isInput_iff hpos a).2 ha),
      act_inp_of_layer_zero hpos _ _ 1 ha]
  · rw [Graph.act_of_not_isInput _ _ _ (fun hin => ha ((skipLayered.isInput_iff hpos a).1 hin)),
      act_layer_pos hpos _ _ _ a (by omega), pre_noSkip hpos]

/-! ### Gram determinants -/

/-- The activations `â` of the layer below `v` (for `σ̂` at the input `1`), zero elsewhere. -/
noncomputable def rowL (s : _root_.Polynomial ℝ) (θ : (layered d False).Param)
    (v a : LayeredVertex d) :
    ℝ :=
  if (layered d False).adj a v then (layered d False).act (leadAct s) θ (inp 1) a else 0

/-- The Gram determinant of the row of weights into `v` and of the activations `â` of the layer
below (for `σ̂` at the input `1`); it vanishes exactly when the two vectors are dependent. -/
noncomputable def gramL (s : _root_.Polynomial ℝ) (θ : (layered d False).Param)
    (v : LayeredVertex d) :
    ℝ :=
  (∑ a, Graph.weight θ a v ^ 2) * (∑ a, rowL s θ v a ^ 2)
    - (∑ a, Graph.weight θ a v * rowL s θ v a) ^ 2

theorem gram_noSkip (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) (θ : (layered d False).Param)
    (v : LayeredVertex d) :
    skipLayered.gram (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ (fun _ => 1) v
      = gramL s θ v := by
  have e : ∀ a, skipLayered.rowA (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ
      (fun _ => 1) v a = rowL s θ v a := by
    intro a
    unfold skipLayered.rowA rowL
    rw [act_noSkip hpos]
  simp only [skipLayered.gram, gramL, e]

/-! ### The rescaling of the neurons above `ℓ` -/

/-- The neurons above the layer `ℓ`: the hidden neurons of the layers `ℓ + 1, …, h - 1` and the
output. -/
abbrev Above (d : Fin (h + 1) → ℕ) (ℓ : ℕ) : Type := {v : LayeredVertex d // ℓ < v.1.val}

/-- `η ↦ η_v` for a neuron `v` above `ℓ`, and `0` for the other vertices. -/
noncomputable def extL (ℓ : ℕ) (v : LayeredVertex d) : (Above d ℓ → ℝ) →L[ℝ] ℝ :=
  if hv : ℓ < v.1.val then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Above d ℓ => ℝ) ⟨v, hv⟩
  else 0

theorem extL_apply (ℓ : ℕ) (v : LayeredVertex d) (η : Above d ℓ → ℝ) :
    extL ℓ v η = if hv : ℓ < v.1.val then η ⟨v, hv⟩ else 0 := by
  unfold extL
  split_ifs <;> simp

theorem extL_of_le {ℓ : ℕ} {v : LayeredVertex d} (hv : v.1.val ≤ ℓ) (η : Above d ℓ → ℝ) :
    extL ℓ v η = 0 := by
  rw [extL_apply, dite_eq_right (by omega)]

theorem sum_above_mul_ite (ℓ : ℕ) (f : Above d ℓ → ℝ) (v : LayeredVertex d) (Y : ℝ)
    {inst : ∀ b : Above d ℓ, Decidable (v = b.1)} :
    ∑ b : Above d ℓ, f b * @ite _ (v = b.1) (inst b) Y 0 = extL ℓ v f * Y := by
  rw [extL_apply]
  split_ifs with hv
  · rw [Finset.sum_eq_single ⟨v, hv⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun e => hb (Subtype.ext e.symm)), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (fun e => hv (by rw [e]; exact b.2)), mul_zero]

/-- The rescaling `R(η, θ)` of `θ` by `η ∈ ℝ^{Above}`: the row of a neuron `b` above `ℓ` is
multiplied by `exp(η_b)` and its column by `exp(-r η_b)`. -/
noncomputable def rescaleAbove (ℓ : ℕ) (r : ℝ) (q : (Above d ℓ → ℝ) × (layered d False).Param) :
    (layered d False).Param :=
  rescale r (fun v => extL ℓ v q.1) q.2

theorem rescaleAbove_zero (ℓ : ℕ) (r : ℝ) (θ : (layered d False).Param) :
    rescaleAbove ℓ r ((0 : Above d ℓ → ℝ), θ) = θ := by
  unfold rescaleAbove
  simp only [map_zero]
  exact rescale_zero r θ

theorem contDiff_rescaleAbove (ℓ : ℕ) (r : ℝ) : ContDiff ℝ 1 (rescaleAbove (d := d) ℓ r) := by
  unfold rescaleAbove rescale
  refine Graph.contDiff_paramOf (fun a b => ?_) fun _ => contDiff_const
  refine (Real.contDiff_exp.comp ?_).mul ((Graph.contDiff_weight a b).comp contDiff_snd)
  exact ((extL ℓ b).contDiff.comp contDiff_fst).sub
    (contDiff_const.mul ((extL ℓ a).contDiff.comp contDiff_fst))

/-- The tangent vectors of the rescalings: `η ↦ ∑_b η_b ζ_b(θ₀)`, `b` above `ℓ`. -/
noncomputable def zetaMap (ℓ : ℕ) (r : ℝ) (θ₀ : (layered d False).Param) :
    (Above d ℓ → ℝ) →L[ℝ] (layered d False).Param :=
  ∑ b : Above d ℓ,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Above d ℓ => ℝ) b).smulRight
      (Graph.zeta 1 0 r b.1 θ₀)

theorem zetaMap_apply (ℓ : ℕ) (r : ℝ) (θ₀ : (layered d False).Param) (η : Above d ℓ → ℝ) :
    zetaMap ℓ r θ₀ η = ∑ b, η b • Graph.zeta 1 0 r b.1 θ₀ := by
  simp [zetaMap]

theorem weight_zetaMap (ℓ : ℕ) (r : ℝ) (θ₀ : (layered d False).Param) (η : Above d ℓ → ℝ)
    (a b : LayeredVertex d) :
    Graph.weight (zetaMap ℓ r θ₀ η) a b
      = (extL ℓ b η - r * extL ℓ a η) * Graph.weight θ₀ a b := by
  rw [zetaMap_apply, Graph.weight_sum]
  simp only [Graph.weight_smul, Graph.weight_zeta, mul_add, Finset.sum_add_distrib]
  calc _ = extL ℓ b η * (1 * Graph.weight θ₀ a b) + extL ℓ a η * (-(r * Graph.weight θ₀ a b)) := by
        congr 1 <;> exact sum_above_mul_ite _ _ _ _
    _ = _ := by ring

/-- **The derivative of the rescaling** at `(0, θ₀)`: `(η, θ') ↦ θ' + ∑_b η_b ζ_b(θ₀)`. -/
theorem fderiv_rescaleAbove (ℓ : ℕ) (r : ℝ) (θ₀ : (layered d False).Param)
    (w : (Above d ℓ → ℝ) × (layered d False).Param) :
    fderiv ℝ (rescaleAbove ℓ r) ((0 : Above d ℓ → ℝ), θ₀) w = w.2 + zetaMap ℓ r θ₀ w.1 := by
  set p : (Above d ℓ → ℝ) × (layered d False).Param := ((0 : Above d ℓ → ℝ), θ₀) with hp
  have hR : DifferentiableAt ℝ (rescaleAbove ℓ r) p :=
    (contDiff_rescaleAbove ℓ r).differentiable one_ne_zero p
  refine Graph.ext_weight_bias (fun a b => ?_) fun v => ?_
  · have h1 := (Graph.weightL (G := layered d False) a b).hasFDerivAt.comp p hR.hasFDerivAt
    set L : (Above d ℓ → ℝ) × (layered d False).Param →L[ℝ] ℝ :=
      (extL ℓ b - r • extL ℓ a).comp (ContinuousLinearMap.fst ℝ _ _) with hL
    set W : (Above d ℓ → ℝ) × (layered d False).Param →L[ℝ] ℝ :=
      (Graph.weightL (G := layered d False) a b).comp (ContinuousLinearMap.snd ℝ _ _) with hW
    have h2 := ((L.hasFDerivAt (x := p)).exp).mul (W.hasFDerivAt (x := p))
    have e : ((fun q => Real.exp (L q)) * ⇑W) = (Graph.weightL (G := layered d False) a b) ∘
        rescaleAbove ℓ r := by
      funext q
      simp [hL, hW, rescaleAbove, weight_rescale, Graph.weightL_apply]
    rw [e] at h2
    have hu := congrArg (fun f => f w) (h1.unique h2)
    have hLp : L p = 0 := by simp [hL, hp]
    simp only [ContinuousLinearMap.comp_apply, Graph.weightL_apply, hLp, Real.exp_zero, one_smul]
      at hu
    rw [hu, Graph.weight_add, weight_zetaMap]
    simp [hW, hL, hp, Graph.weightL_apply]
    ring
  · rw [Graph.bias_of_not_biased _ (not_biased v), Graph.bias_of_not_biased _ (not_biased v)]

/-! ### Independence of the gradients `ζ_b` above `ℓ` -/

theorem fderiv_Lambda_eq_inner (r : ℝ) (v : LayeredVertex d) (θ ξ : (layered d False).Param) :
    fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) θ ξ = ⟪Graph.zeta 1 0 r v θ, ξ⟫ := by
  rw [← inner_gradient_eq_fderiv, Graph.gradient_Lambda]
  exact real_inner_comm _ _

/-- If every neuron above `ℓ` has a nonzero weight into it, the vectors `ζ_b(θ₀)`, `b` above `ℓ`,
are linearly independent. (Induction on the layer of `b`: the entry of `∑_b η_b ζ_b` at an edge
`a → b` with `w_{ab} ≠ 0` is `(η_b - r η_a) w_{ab}`.) -/
theorem zetaMap_injective {ℓ : ℕ} (r : ℝ) {θ₀ : (layered d False).Param}
    (hrow : ∀ v : LayeredVertex d, ℓ < v.1.val → ∃ a, Graph.weight θ₀ a v ≠ 0) :
    Function.Injective (zetaMap ℓ r θ₀) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  suffices key : ∀ n : ℕ, ∀ v : Above d ℓ, v.1.1.val = n → c v = 0 from
    funext fun v => key _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    obtain ⟨a, ha⟩ := hrow v.1 v.2
    have hav : (layered d False).adj a v.1 := by
      by_contra hn; exact ha (Graph.weight_of_not_adj _ hn)
    have hav' : a.1.val + 1 = v.1.1.val := hav
    have hw := weight_zetaMap ℓ r θ₀ c a v.1
    rw [hc, Graph.weight_zero] at hw
    have hv' : extL ℓ v.1 c = c v := by rw [extL_apply, dite_eq_left v.2]
    have ha' : extL ℓ a c = 0 := by
      rw [extL_apply]
      split_ifs with h'
      · exact ih a.1.val (by omega) ⟨a, h'⟩ rfl
      · rfl
    rw [hv', ha', mul_zero, sub_zero] at hw
    exact (mul_eq_zero.1 hw.symm).resolve_right ha

/-- The Gram matrix of the gradients `ζ_b(θ₀)`, `b` above `ℓ`, as a linear map:
`η ↦ (D Λ_v(θ₀)[∑_b η_b ζ_b(θ₀)])_v`. -/
noncomputable def gramMap (ℓ : ℕ) (r : ℝ) (θ₀ : (layered d False).Param) :
    (Above d ℓ → ℝ) →L[ℝ] (Above d ℓ → ℝ) :=
  ContinuousLinearMap.pi fun v =>
    (fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v.1) θ₀).comp (zetaMap ℓ r θ₀)

/-- **The tangent vectors of the rescalings are independent** (paragraph "Next we change `τ`"):
the Gram matrix of the `ζ_b(θ₀)`, `b` above `ℓ`, is invertible. -/
theorem gramMap_surjective {ℓ : ℕ} (r : ℝ) {θ₀ : (layered d False).Param}
    (hrow : ∀ v : LayeredVertex d, ℓ < v.1.val → ∃ a, Graph.weight θ₀ a v ≠ 0) :
    Function.Surjective (gramMap ℓ r θ₀) := by
  have hinj : Function.Injective (gramMap ℓ r θ₀) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply zetaMap_injective r hrow
    rw [map_zero]
    have e1 : ∀ v, gramMap ℓ r θ₀ c v = ⟪Graph.zeta 1 0 r v.1 θ₀, zetaMap ℓ r θ₀ c⟫ := by
      intro v
      simp only [gramMap, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
      exact fderiv_Lambda_eq_inner r v.1 θ₀ _
    have hz : ⟪zetaMap ℓ r θ₀ c, zetaMap ℓ r θ₀ c⟫ = 0 := by
      calc ⟪zetaMap ℓ r θ₀ c, zetaMap ℓ r θ₀ c⟫
          = ⟪∑ v, c v • Graph.zeta 1 0 r v.1 θ₀, zetaMap ℓ r θ₀ c⟫ := by
            rw [← zetaMap_apply]
        _ = ∑ v, c v * gramMap ℓ r θ₀ c v := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [real_inner_smul_left, e1]
        _ = 0 := by rw [hc]; simp
    exact inner_self_eq_zero.1 hz
  exact LinearMap.injective_iff_surjective
    (f := (gramMap ℓ r θ₀ : (Above d ℓ → ℝ) →ₗ[ℝ] (Above d ℓ → ℝ))).1 hinj

/-! ### The direction of Lemma `app-m-lem:free` in the layers `≤ ℓ` -/

section dir

variable (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) (θ₀ : (layered d False).Param)

include hpos in
/-- A direction with zero weights into the layers `≤ m` does not move the pre-activations of
these layers. -/
theorem fderiv_pre_eq_zero_of_weight {m : ℕ} {ξ : (layered d False).Param}
    (hξ : ∀ a b : LayeredVertex d, b.1.val ≤ m → Graph.weight ξ a b = 0) :
    ∀ v : LayeredVertex d, v.1.val ≤ m →
      fderiv ℝ (fun θ => (layered d False).pre (leadAct s) θ (inp 1) v) θ₀ ξ = 0 := by
  intro v
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    intro hv
    rw [Graph.fderiv_pre_eq (differentiable_leadAct s), Graph.bias_of_not_biased _ (not_biased v),
      add_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hξ a v hv, zero_mul, zero_add]
    by_cases hav : (layered d False).adj a v
    · have : a.1.val + 1 = v.1.val := hav
      split_ifs
      · rw [mul_zero]
      · rw [ih a hav (by omega), mul_zero, mul_zero]
    · rw [Graph.weight_of_not_adj _ hav, zero_mul]

variable (r : ℝ) (ℓ : ℕ) (w' : LayeredVertex d → LayeredVertex d → ℝ) (β' P : LayeredVertex d → ℝ)

include hpos in
/-- **Lemma `app-m-lem:free` in the layers `1, …, ℓ`** (with the input layer of width one): if `P`
vanishes outside the layer `ℓ ≥ 2` and the Gram determinants of the layers `2, …, ℓ` do not
vanish, the direction `dir` moves the pre-activations `û` of the layers `1, …, ℓ` with the speeds
`P`. (In the layer `1` the Gram determinant may vanish; then the direction has zero rows there.) -/
theorem fderiv_pre_dir (hℓ : 2 ≤ ℓ) (hP : ∀ v : LayeredVertex d, v.1.val ≠ ℓ → P v = 0)
    (hg : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ ℓ → gramL s θ₀ v ≠ 0) :
    ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ ℓ →
      fderiv ℝ (fun θ => (layered d False).pre (leadAct s) θ (inp 1) v) θ₀
        (skipLayered.dir (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀ (fun _ => 1) r ℓ
          w' β' P) = P v := by
  set D := skipLayered.dir (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀ (fun _ => 1) r ℓ
    w' β' P with hD
  intro v
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    intro hv1 hvℓ
    rw [Graph.fderiv_pre_eq (differentiable_leadAct s), Graph.bias_of_not_biased _ (not_biased v),
      add_zero, Finset.sum_add_distrib]
    have h2 : ∑ a, Graph.weight θ₀ a v * (if (layered d False).IsInput a then 0
          else deriv (leadAct s) ((layered d False).pre (leadAct s) θ₀ (inp 1) a)
            * fderiv ℝ (fun θ => (layered d False).pre (leadAct s) θ (inp 1) a) θ₀ D)
        = ∑ a, Graph.weight θ₀ a v * (if (layered d False).IsInput a then 0
          else deriv (leadAct s) ((layered d False).pre (leadAct s) θ₀ (inp 1) a) * P a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hav : (layered d False).adj a v
      · have hav' : a.1.val + 1 = v.1.val := hav
        split_ifs with hin
        · rfl
        · have ha1 : 1 ≤ a.1.val := by
            by_contra hlt; exact hin ((isInput_iff hpos a).2 (by omega))
          rw [ih a hav ha1 (by omega)]
      · rw [Graph.weight_of_not_adj _ hav, zero_mul, zero_mul]
    have h1 : ∑ a, Graph.weight D a v * (layered d False).act (leadAct s) θ₀ (inp 1) a
        = ∑ a, skipLayered.rowA (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀
            (fun _ => 1) v a * Graph.weight D a v := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hav : (layered d False).adj a v
      · rw [skipLayered.rowA, ite_eq_left hav, act_noSkip hpos]; ring
      · rw [hD, skipLayered.weight_dir, ite_eq_right hav]; ring
    have hlow : ∀ a : LayeredVertex d, (layered d False).adj a v → P a = 0 := fun a hav => by
      have : a.1.val + 1 = v.1.val := hav
      exact hP a (by omega)
    rw [h1, h2]
    by_cases hgv : skipLayered.gram (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀
        (fun _ => 1) v = 0
    · -- the layer `1`: the rows of the direction vanish
      have hv1' : v.1.val = 1 := by
        by_contra hne
        exact hg v (by omega) hvℓ (by rw [← gram_noSkip hpos]; exact hgv)
      have hD0 : ∀ a, Graph.weight D a v = 0 := by
        intro a
        rw [hD, skipLayered.weight_dir]
        split_ifs with hav
        · rw [skipLayered.dirW, ite_eq_right (by omega), skipLayered.coef_eq]
          unfold skipLayered.gram at hgv
          simp only [skipLayered.solve2, hgv, div_zero, zero_mul, add_zero]
        · rfl
      rw [hP v (by omega)]
      simp only [hD0, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hav : (layered d False).adj a v
      · rw [hlow a hav, mul_zero]; simp
      · rw [Graph.weight_of_not_adj _ hav, zero_mul]
    · rw [(skipLayered.dir_row_spec (leadAct s) θ₀ (fun _ => 1) r ℓ w' β' P hvℓ hgv).2,
        skipLayered.gTarget]
      have h3 : ∑ a, Graph.weight θ₀ a v
            * (if (skipLayered d noSkipEdge noSkipEdge_le).IsInput a then 0
              else deriv (leadAct s) ((skipLayered d noSkipEdge noSkipEdge_le).pre (leadAct s)
                (skipLayered.ext θ₀) (fun _ => 1) a) * P a)
          = ∑ a, Graph.weight θ₀ a v * (if (layered d False).IsInput a then 0
            else deriv (leadAct s) ((layered d False).pre (leadAct s) θ₀ (inp 1) a) * P a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.1.val = 0
        · rw [ite_eq_left ((skipLayered.isInput_iff hpos a).2 ha),
            ite_eq_left ((isInput_iff hpos a).2 ha)]
        · rw [ite_eq_right (fun hin => ha ((skipLayered.isInput_iff hpos a).1 hin)),
            ite_eq_right (fun hin => ha ((isInput_iff hpos a).1 hin)), pre_noSkip hpos]
      rw [h3]
      ring

include hpos in
/-- The direction `dir` with `w' = 0` has zero weights into the layers above `ℓ`, so it does not
change the `Λ_v` of the neurons above `ℓ`. -/
theorem fderiv_Lambda_dir_above {v : LayeredVertex d} (hv : ℓ < v.1.val) :
    fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) θ₀
      (skipLayered.dir (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀ (fun _ => 1) r ℓ
        (fun _ _ => 0) β' P) = 0 := by
  rw [skipLayered.fderiv_Lambda_apply]
  have hz : ∀ a b : LayeredVertex d, ℓ < b.1.val →
      Graph.weight (skipLayered.dir (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀
        (fun _ => 1) r ℓ (fun _ _ => 0) β' P) a b = 0 := by
    intro a b hb
    by_cases hab : (layered d False).adj a b
    · exact skipLayered.weight_dir_above _ _ _ _ _ _ _ _ hab hb
    · exact Graph.weight_of_not_adj _ hab
  have h1 : ∀ a, Graph.weight θ₀ a v * Graph.weight (skipLayered.dir (S := noSkipEdge)
      (hS := noSkipEdge_le) (leadAct s) θ₀ (fun _ => 1) r ℓ (fun _ _ => 0) β' P) a v = 0 :=
    fun a => by rw [hz a v hv, mul_zero]
  have h2 : ∀ t, Graph.weight θ₀ v t * Graph.weight (skipLayered.dir (S := noSkipEdge)
      (hS := noSkipEdge_le) (leadAct s) θ₀ (fun _ => 1) r ℓ (fun _ _ => 0) β' P) v t = 0 := by
    intro t
    by_cases hvt : (layered d False).adj v t
    · have : v.1.val + 1 = t.1.val := hvt
      rw [hz v t (by omega), mul_zero]
    · rw [Graph.weight_of_not_adj _ hvt, zero_mul]
  simp only [h1, h2, Finset.sum_const_zero, mul_zero, sub_zero]

end dir

/-! ### The motion map -/

/-- The index set of the motion map: the edges into the layers above `ℓ`, the neurons of the layer
`ℓ`, and the vertices of the layers `≥ 2`. -/
abbrev MIdx (d : Fin (h + 1) → ℕ) (ℓ : ℕ) : Type :=
  {e : (layered d False).Edge // ℓ < e.1.2.1.val} ⊕ {v : LayeredVertex d // v.1.val = ℓ}
    ⊕ {v : LayeredVertex d // 2 ≤ v.1.val}

/-- **The motion map** `(η, θ) ↦ (τ(θ), û(θ), (Λ_v(R(η, θ)))_v)`: the weights into the layers above
`ℓ`, the pre-activations of the layer `ℓ`, and the numbers `Λ_v` of the rescaled parameter for
the vertices of the layers `≥ 2`. -/
noncomputable def motionMap (s : _root_.Polynomial ℝ) (ℓ : ℕ)
    (q : (Above d ℓ → ℝ) × (layered d False).Param) : MIdx d ℓ → ℝ
  | Sum.inl e => Graph.weight q.2 e.1.1.1 e.1.1.2
  | Sum.inr (Sum.inl v) => (layered d False).pre (leadAct s) q.2 (inp 1) v.1
  | Sum.inr (Sum.inr v) =>
      Graph.Lambda 1 0 (s.natDegree : ℝ) v.1 (rescaleAbove ℓ s.natDegree q)

theorem contDiff_motionMap (s : _root_.Polynomial ℝ) (ℓ : ℕ) :
    ContDiff ℝ 1 (motionMap (d := d) s ℓ) := by
  refine contDiff_pi.mpr fun i => ?_
  rcases i with e | v | v
  · exact (Graph.contDiff_weight _ _).comp contDiff_snd
  · exact ((Graph.contDiff_pre (contDiff_leadAct s) (inp 1) v.1).of_le (by simp)).comp contDiff_snd
  · exact (Graph.contDiff_Lambda 1 0 _ v.1).comp (contDiff_rescaleAbove ℓ _)

theorem fderiv_motionMap_apply (s : _root_.Polynomial ℝ) (ℓ : ℕ)
    (q w : (Above d ℓ → ℝ) × (layered d False).Param) (i : MIdx d ℓ) :
    fderiv ℝ (motionMap s ℓ) q w i = fderiv ℝ (fun q => motionMap s ℓ q i) q w := by
  have hd : ∀ i, DifferentiableAt ℝ (fun q => motionMap (d := d) s ℓ q i) q :=
    fun i => ((contDiff_pi.mp (contDiff_motionMap s ℓ) i).differentiable one_ne_zero) q
  rw [fderiv_pi hd]
  rfl

/-- **The differential of the motion map is onto** at `(0, θ₀)`, if the Gram determinants of the
layers `2, …, ℓ` do not vanish at `θ₀` and every neuron above `ℓ` has a nonzero weight into it. -/
theorem fderiv_motionMap_surjective (hpos : ∀ ℓ, 0 < d ℓ) {s : _root_.Polynomial ℝ} {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) {θ₀ : (layered d False).Param}
    (hg : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ ℓ → gramL s θ₀ v ≠ 0)
    (hrow : ∀ v : LayeredVertex d, ℓ < v.1.val → ∃ a, Graph.weight θ₀ a v ≠ 0) :
    Function.Surjective (fderiv ℝ (motionMap s ℓ) ((0 : Above d ℓ → ℝ), θ₀)) := by
  set r : ℝ := (s.natDegree : ℝ) with hr
  set p : (Above d ℓ → ℝ) × (layered d False).Param := ((0 : Above d ℓ → ℝ), θ₀) with hp
  intro f
  -- the weights into the layers above `ℓ`
  set ξτ : (layered d False).Param := Graph.paramOf (fun a b =>
    if hab : (layered d False).adj a b ∧ ℓ < b.1.val then f (Sum.inl ⟨⟨(a, b), hab.1⟩, hab.2⟩)
    else 0) fun _ => 0 with hξτ
  -- the rescaling directions
  obtain ⟨η, hη⟩ := gramMap_surjective r hrow (fun v => f (Sum.inr (Sum.inr ⟨v.1, by
    have := v.2; omega⟩)) - fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v.1) θ₀ ξτ)
  set ξ := ξτ + zetaMap ℓ r θ₀ η with hξ
  -- the direction in the layers `≤ ℓ`
  set β' : LayeredVertex d → ℝ := fun v => if hv : 2 ≤ v.1.val then
    f (Sum.inr (Sum.inr ⟨v, hv⟩)) - fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) θ₀ ξ
    else 0 with hβ'
  set P : LayeredVertex d → ℝ := fun v => if hv : v.1.val = ℓ then f (Sum.inr (Sum.inl ⟨v, hv⟩))
    else 0 with hP
  set D := skipLayered.dir (S := noSkipEdge) (hS := noSkipEdge_le) (leadAct s) θ₀ (fun _ => 1) r ℓ
    (fun _ _ => 0) β' P with hD
  have hPz : ∀ v : LayeredVertex d, v.1.val ≠ ℓ → P v = 0 := fun v hv => by
    simp only [hP, dite_eq_right hv]
  refine ⟨(η, ξτ + D), funext fun i => ?_⟩
  rw [fderiv_motionMap_apply]
  rcases i with e | v | v
  · -- the weights into the layers above `ℓ`
    show fderiv ℝ (fun q : (Above d ℓ → ℝ) × (layered d False).Param =>
      Graph.weight q.2 e.1.1.1 e.1.1.2) p _ = _
    have hW : HasFDerivAt (fun q : (Above d ℓ → ℝ) × (layered d False).Param =>
        Graph.weight q.2 e.1.1.1 e.1.1.2)
        ((Graph.weightL e.1.1.1 e.1.1.2).comp (ContinuousLinearMap.snd ℝ _ _)) p :=
      by
        have h0 := (Graph.hasFDerivAt_weight (G := layered d False) e.1.1.1 e.1.1.2 θ₀).comp p
          (hasFDerivAt_snd (p := p))
        exact h0
    rw [hW.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Graph.weightL_apply,
      Graph.weight_add]
    rw [hD, skipLayered.weight_dir_above _ _ _ _ _ _ _ _ e.1.2 e.2, add_zero, hξτ,
      Graph.weight_paramOf, ite_eq_left e.1.2, dite_eq_left ⟨e.1.2, e.2⟩]
  · -- the pre-activations of the layer `ℓ`
    show fderiv ℝ (fun q : (Above d ℓ → ℝ) × (layered d False).Param =>
      (layered d False).pre (leadAct s) q.2 (inp 1) v.1) p _ = _
    have hU : HasFDerivAt (fun q : (Above d ℓ → ℝ) × (layered d False).Param =>
        (layered d False).pre (leadAct s) q.2 (inp 1) v.1)
        ((fderiv ℝ (fun θ => (layered d False).pre (leadAct s) θ (inp 1) v.1) θ₀).comp
          (ContinuousLinearMap.snd ℝ _ _)) p :=
      by
        have h0 := (Graph.differentiableAt_pre' (differentiable_leadAct s) θ₀ (inp 1)
          v.1).hasFDerivAt.comp p (hasFDerivAt_snd (p := p))
        exact h0
    rw [hU.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_add]
    have hτ : fderiv ℝ (fun θ => (layered d False).pre (leadAct s) θ (inp 1) v.1) θ₀ ξτ = 0 := by
      refine fderiv_pre_eq_zero_of_weight hpos s θ₀ (m := ℓ) (fun a b hb => ?_) v.1 v.2.le
      rw [hξτ, Graph.weight_paramOf]
      have hn : ¬ ((layered d False).adj a b ∧ ℓ < b.1.val) := fun h' => by omega
      simp [hn]
    rw [hτ, zero_add, fderiv_pre_dir hpos s θ₀ r ℓ _ β' P hℓ hPz hg v.1 (by omega) v.2.le]
    simp only [hP, dite_eq_left v.2]
  · -- the numbers `Λ_v`
    show fderiv ℝ ((Graph.Lambda (G := layered d False) 1 0 r v.1) ∘ rescaleAbove ℓ r) p _ = _
    rw [fderiv_comp p ((Graph.contDiff_Lambda 1 0 r v.1).differentiable one_ne_zero _)
      ((contDiff_rescaleAbove ℓ r).differentiable one_ne_zero p)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [hp, fderiv_rescaleAbove, rescaleAbove_zero]
    have e : (ξτ + D) + zetaMap ℓ r θ₀ η = ξ + D := by rw [hξ]; abel
    simp only
    rw [e, map_add]
    by_cases hvℓ : v.1.1.val ≤ ℓ
    · rw [hD, skipLayered.fderiv_Lambda_dir _ _ _ _ _ _ _ _ hvℓ
        (by rw [gram_noSkip hpos]; exact hg v.1 v.2 hvℓ)]
      simp only [hβ', dite_eq_left v.2]
      ring
    · rw [hD, fderiv_Lambda_dir_above hpos s θ₀ r ℓ β' P (by omega), add_zero, hξ, map_add]
      have hv2 := congrFun hη ⟨v.1, by omega⟩
      simp only [gramMap, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply] at hv2
      rw [hv2]
      ring

/-! ### The motion step -/

theorem Lambda_out (r : ℝ) {o : LayeredVertex d}
    (ho : o.1 = Fin.last h) (θ : (layered d False).Param) :
    Graph.Lambda (G := layered d False) 1 0 r o θ = 1 / 2 * outSq θ o := by
  unfold Graph.Lambda outSq
  have ht : ∀ t : LayeredVertex d, Graph.weight θ o t = 0 := fun t =>
    Graph.weight_of_not_adj θ fun hot => by
      have hot' : o.1.val + 1 = t.1.val := hot
      have := t.1.isLt
      rw [ho, Fin.val_last] at hot'
      omega
  simp only [ht, Graph.bias_of_not_biased θ (not_biased o)]
  simp

/-- **The motion step at one generic parameter**: if the Gram determinants of the layers
`2, …, ℓ` do not vanish at `θ₀`, every neuron above `ℓ` has a nonzero weight into it, and
`∑_k c_k Ŝ_k û_k^p` vanishes at the parameters near `θ₀` at which all `Λ_{i,j}`,
`2 ≤ i ≤ h - 1`, and `‖W_h‖²` have their values at `θ₀`, then it vanishes near `θ₀`. -/
theorem isoSum_eventually_eq_zero (hpos : ∀ ℓ, 0 < d ℓ) {s : _root_.Polynomial ℝ}
    (hr : 1 ≤ s.natDegree) (p : ℕ) {o : LayeredVertex d}
    (ho : o.1 = Fin.last h) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓh : ℓ < h) (c : LayeredVertex d → ℝ)
    {θ₀ : (layered d False).Param}
    (hg : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ ℓ → gramL s θ₀ v ≠ 0)
    (hrow : ∀ v : LayeredVertex d, ℓ < v.1.val → ∃ a, Graph.weight θ₀ a v ≠ 0)
    {O : Set (layered d False).Param} (hO : O ∈ 𝓝 θ₀)
    (hzero : ∀ θ ∈ O, (∀ u : UpperHidden d, Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ
        = Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ₀) → outSq θ o = outSq θ₀ o →
      isoSum s p o ℓ c θ = 0) :
    ∀ᶠ θ in 𝓝 θ₀, isoSum s p o ℓ c θ = 0 := by
  set r : ℝ := (s.natDegree : ℝ) with hrdef
  set p₀ : (Above d ℓ → ℝ) × (layered d False).Param := ((0 : Above d ℓ → ℝ), θ₀) with hp₀
  have hstrict : HasStrictFDerivAt (motionMap s ℓ) (fderiv ℝ (motionMap s ℓ) p₀) p₀ :=
    (contDiff_motionMap s ℓ).hasStrictFDerivAt one_ne_zero
  have hmap := hstrict.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 (fderiv_motionMap_surjective hpos hℓ hg hrow))
  have hRc : Continuous (rescaleAbove (d := d) ℓ r) := (contDiff_rescaleAbove ℓ r).continuous
  have hW : rescaleAbove ℓ r ⁻¹' O ∈ 𝓝 p₀ :=
    hRc.continuousAt.preimage_mem_nhds (by rw [hp₀, rescaleAbove_zero]; exact hO)
  have himg : motionMap s ℓ '' (rescaleAbove ℓ r ⁻¹' O) ∈ 𝓝 (motionMap s ℓ p₀) := by
    rw [← hmap]; exact image_mem_map hW
  -- the target values: the weights and `û` of `θ`, the `Λ` of `θ₀`
  set tgt : (layered d False).Param → MIdx d ℓ → ℝ := fun θ i => match i with
    | Sum.inl e => Graph.weight θ e.1.1.1 e.1.1.2
    | Sum.inr (Sum.inl v) => (layered d False).pre (leadAct s) θ (inp 1) v.1
    | Sum.inr (Sum.inr v) => Graph.Lambda 1 0 r v.1 θ₀ with htgt
  have htc : Continuous tgt := by
    refine continuous_pi fun i => ?_
    rcases i with e | v | v
    · exact (Graph.contDiff_weight (n := 0) _ _).continuous
    · exact (Graph.contDiff_pre (contDiff_leadAct s) (inp 1) v.1).continuous
    · exact continuous_const
  have ht0 : tgt θ₀ = motionMap s ℓ p₀ := by
    funext i
    rcases i with e | v | v
    · rfl
    · rfl
    · show Graph.Lambda 1 0 r v.1 θ₀ = Graph.Lambda 1 0 r v.1 (rescaleAbove ℓ r p₀)
      rw [hp₀, rescaleAbove_zero]
  have hev : ∀ᶠ θ in 𝓝 θ₀, tgt θ ∈ motionMap s ℓ '' (rescaleAbove ℓ r ⁻¹' O) :=
    htc.continuousAt.preimage_mem_nhds (by rw [ht0]; exact himg)
  filter_upwards [hev] with θ hθ
  obtain ⟨q, hqO, hq⟩ := hθ
  have hqw : ∀ a b : LayeredVertex d, ℓ < b.1.val → Graph.weight q.2 a b = Graph.weight θ a b := by
    intro a b hb
    by_cases hab : (layered d False).adj a b
    · exact congrFun hq (Sum.inl ⟨⟨(a, b), hab⟩, hb⟩)
    · rw [Graph.weight_of_not_adj _ hab, Graph.weight_of_not_adj _ hab]
  have hqu : ∀ v : LayeredVertex d, v.1.val = ℓ → (layered d False).pre (leadAct s) q.2 (inp 1) v
      = (layered d False).pre (leadAct s) θ (inp 1) v :=
    fun v hv => congrFun hq (Sum.inr (Sum.inl ⟨v, hv⟩))
  have hqΛ : ∀ v : LayeredVertex d, 2 ≤ v.1.val →
      Graph.Lambda 1 0 r v (rescaleAbove ℓ r q) = Graph.Lambda 1 0 r v θ₀ :=
    fun v hv => congrFun hq (Sum.inr (Sum.inr ⟨v, hv⟩))
  have hiso := hzero _ hqO (fun u => hqΛ u.1 u.2.1) (by
    have h1 := hqΛ o (by rw [ho, Fin.val_last]; omega)
    rw [Lambda_out r ho, Lambda_out r ho] at h1
    linarith)
  have hη0 : ∀ a : LayeredVertex d, a.1.val = 0 → extL ℓ a q.1 = 0 :=
    fun a ha => extL_of_le (by omega) _
  have hηℓ : ∀ v : LayeredVertex d, v.1.val = ℓ → extL ℓ v q.1 = 0 :=
    fun v hv => extL_of_le (by omega) _
  rw [rescaleAbove, isoSum_rescale hpos s _ hη0 q.2 hr p o ℓ hηℓ c,
    isoSum_congr hpos s p o (by omega) c hqw hqu] at hiso
  exact (mul_eq_zero.1 hiso).resolve_left (Real.exp_pos _).ne'

/-! ### A generic parameter -/

/-- The activation of every neuron of the layer `n` at the parameter `ϑ1` (all rows
`(1, 0, …, 0)`), for `σ̂` at the input `1`. -/
noncomputable def chainAct (s : _root_.Polynomial ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => leadAct s (chainAct s n)

theorem chainAct_ne_zero {s : _root_.Polynomial ℝ} (hs : s.leadingCoeff ≠ 0) :
    ∀ n, chainAct s n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero hs (pow_ne_zero _ (chainAct_ne_zero hs n))

theorem sum_weight_ϑ1 (hpos : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) (hv : 1 ≤ v.1.val)
    (f : LayeredVertex d → ℝ) :
    ∑ a, Graph.weight (skipLayered.ϑ1 (d := d)) a v * f a
      = f ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hpos _⟩⟩ := by
  have hl : v.1.val - 1 + 1 = v.1.val := by omega
  rw [skipLayered.sum_prev v hv _
      (fun a ha => by rw [skipLayered.weight_ϑ1, ite_eq_right ha, zero_mul]),
    Finset.sum_eq_single ⟨0, hpos _⟩ (fun j _ hj => by
      rw [skipLayered.weight_ϑ1, ite_eq_left hl, ite_eq_right (fun h' => hj (Fin.ext h')),
        zero_mul])
      (fun hm => absurd (Finset.mem_univ _) hm)]
  rw [skipLayered.weight_ϑ1, ite_eq_left hl, ite_eq_left rfl, one_mul]

theorem act_ϑ1_leadAct (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) :
    ∀ a : LayeredVertex d,
      (layered d False).act (leadAct s) skipLayered.ϑ1 (inp 1) a = chainAct s a.1.val := by
  intro a
  induction a using (layered d False).acyclic.induction with
  | _ a ih =>
    by_cases ha : a.1.val = 0
    · rw [act_inp_of_layer_zero hpos _ _ 1 ha, ha]; rfl
    · have hl : a.1.val - 1 + 1 = a.1.val := by omega
      rw [act_layer_pos hpos _ _ _ a (by omega), pre_eq_sum, sum_weight_ϑ1 hpos a (by omega),
        ih ⟨⟨a.1.val - 1, by omega⟩, ⟨0, hpos _⟩⟩ hl]
      obtain ⟨n, hn⟩ : ∃ n, a.1.val = n + 1 := ⟨a.1.val - 1, by omega⟩
      simp only [hn, Nat.add_sub_cancel]
      rfl

theorem sum_weight_sq_ϑ1 (hpos : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) (hv : 1 ≤ v.1.val) :
    ∑ a, Graph.weight (skipLayered.ϑ1 (d := d)) a v ^ 2 = 1 := by
  simp_rw [pow_two]
  rw [sum_weight_ϑ1 hpos v hv, skipLayered.weight_ϑ1, ite_eq_left (by simp only; omega),
    ite_eq_left rfl]

/-- At `ϑ1` the Gram determinant of a neuron of the layer `i ≥ 1` is `(d_{i-1} - 1) κ_{i-1}²`,
where `κ_{i-1} ≠ 0` is the activation of the layer `i - 1`. -/
theorem gramL_ϑ1 (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) (v : LayeredVertex d)
    (hv : 1 ≤ v.1.val) :
    gramL s skipLayered.ϑ1 v
      = ((d ⟨v.1.val - 1, by omega⟩ : ℝ) - 1) * chainAct s (v.1.val - 1) ^ 2 := by
  have hl : v.1.val - 1 + 1 = v.1.val := by omega
  have hrow : ∀ a : LayeredVertex d, rowL s skipLayered.ϑ1 v a
      = if a.1.val + 1 = v.1.val then chainAct s (v.1.val - 1) else 0 := by
    intro a
    unfold rowL
    by_cases hav : a.1.val + 1 = v.1.val
    · rw [ite_eq_left (show (layered d False).adj a v from hav), ite_eq_left hav,
        act_ϑ1_leadAct hpos]
      congr 1; omega
    · rw [ite_eq_right (show ¬ (layered d False).adj a v from hav), ite_eq_right hav]
  have e2 : ∑ a, rowL s skipLayered.ϑ1 v a ^ 2
      = (d ⟨v.1.val - 1, by omega⟩ : ℝ) * chainAct s (v.1.val - 1) ^ 2 := by
    rw [skipLayered.sum_prev v hv _ (fun a ha => by rw [hrow, ite_eq_right ha]; ring)]
    have ht : ∀ j : Fin (d ⟨v.1.val - 1, by omega⟩),
        rowL s skipLayered.ϑ1 v ⟨⟨v.1.val - 1, by omega⟩, j⟩ ^ 2 = chainAct s (v.1.val - 1) ^ 2 :=
      fun j => by rw [hrow, ite_eq_left hl]
    rw [Finset.sum_congr rfl fun j _ => ht j]
    simp
  have e3 : ∑ a, Graph.weight (skipLayered.ϑ1 (d := d)) a v * rowL s skipLayered.ϑ1 v a
      = chainAct s (v.1.val - 1) := by
    rw [sum_weight_ϑ1 hpos v hv, hrow, ite_eq_left hl]
  rw [gramL, sum_weight_sq_ϑ1 hpos v hv, e2, e3]
  ring

theorem analyticAt_act_leadAct (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ)
    (a : LayeredVertex d) (θ : (layered d False).Param) :
    AnalyticAt ℝ (fun θ => (layered d False).act (leadAct s) θ (inp 1) a) θ := by
  by_cases ha : a.1.val = 0
  · have e : (fun θ => (layered d False).act (leadAct s) θ (inp 1) a) = fun _ => 1 :=
      funext fun θ => act_inp_of_layer_zero hpos _ θ 1 ha
    rw [e]; exact analyticAt_const
  · have e : (fun θ => (layered d False).act (leadAct s) θ (inp 1) a)
        = fun θ => leadAct s ((layered d False).pre (leadAct s) θ (inp 1) a) :=
      funext fun θ => act_layer_pos hpos _ θ _ a (by omega)
    rw [e]
    exact (analyticOnNhd_leadAct s _ (mem_univ _)).comp
      (Graph.analyticAt_pre (analyticOnNhd_leadAct s) _ a θ)

theorem analyticAt_gramL (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) (v : LayeredVertex d)
    (θ : (layered d False).Param) : AnalyticAt ℝ (fun θ => gramL s θ v) θ := by
  have hw : ∀ a, AnalyticAt ℝ (fun θ : (layered d False).Param => Graph.weight θ a v) θ :=
    fun a => by rw [Graph.weight_eq_weightL]; exact (Graph.weightL a v).analyticAt θ
  have hrow : ∀ a, AnalyticAt ℝ (fun θ => rowL s θ v a) θ := by
    intro a
    by_cases hav : (layered d False).adj a v
    · have e : (fun θ => rowL s θ v a) = fun θ => (layered d False).act (leadAct s) θ (inp 1) a :=
        funext fun θ => by rw [rowL, ite_eq_left hav]
      rw [e]; exact analyticAt_act_leadAct hpos s a θ
    · have e : (fun θ => rowL s θ v a) = fun _ => 0 :=
        funext fun θ => by rw [rowL, ite_eq_right hav]
      rw [e]; exact analyticAt_const
  unfold gramL
  exact ((Finset.analyticAt_fun_sum _ fun a _ => (hw a).fun_pow 2).fun_mul
    (Finset.analyticAt_fun_sum _ fun a _ => (hrow a).fun_pow 2)).fun_sub
    ((Finset.analyticAt_fun_sum _ fun a _ => (hw a).fun_mul (hrow a)).fun_pow 2)

/-- **The generic function of the motion step**: the product of the Gram determinants of the
layers `2, …, h - 1` and of the squared norms of the rows of the layers `≥ 1`. -/
noncomputable def motionGeneric (s : _root_.Polynomial ℝ) (θ : (layered d False).Param) : ℝ :=
  (∏ v : LayeredVertex d, if 2 ≤ v.1.val ∧ v.1.val < h then gramL s θ v else 1)
    * ∏ v : LayeredVertex d, if 1 ≤ v.1.val then ∑ a, Graph.weight θ a v ^ 2 else 1

theorem analyticOnNhd_motionGeneric (hpos : ∀ ℓ, 0 < d ℓ) (s : _root_.Polynomial ℝ) :
    AnalyticOnNhd ℝ (motionGeneric (d := d) s) univ := by
  intro θ _
  unfold motionGeneric
  refine AnalyticAt.fun_mul (Finset.analyticAt_fun_prod _ fun v _ => ?_)
    (Finset.analyticAt_fun_prod _ fun v _ => ?_)
  · by_cases hv : 2 ≤ v.1.val ∧ v.1.val < h
    · simp only [hv, and_self, ↓reduceIte]
      exact analyticAt_gramL hpos s v θ
    · simp only [hv, ↓reduceIte]
      exact analyticAt_const
  · by_cases hv : 1 ≤ v.1.val
    · simp only [hv, ↓reduceIte]
      refine Finset.analyticAt_fun_sum _ fun a _ => AnalyticAt.fun_pow ?_ 2
      rw [Graph.weight_eq_weightL]; exact (Graph.weightL a v).analyticAt θ
    · simp only [hv, ↓reduceIte]
      exact analyticAt_const

theorem motionGeneric_ϑ1_ne_zero (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} (hr : 1 ≤ s.natDegree) :
    motionGeneric s (skipLayered.ϑ1 (d := d)) ≠ 0 := by
  have hs : s.leadingCoeff ≠ 0 :=
    _root_.Polynomial.leadingCoeff_ne_zero.2
      (_root_.Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < s.natDegree))
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
    (Finset.prod_ne_zero_iff.2 fun v _ => ?_)
  · split_ifs with hv
    · rw [gramL_ϑ1 hpos s v (by omega)]
      have hdv : (2 : ℝ) ≤ d ⟨v.1.val - 1, by omega⟩ := by
        exact_mod_cast hd ⟨v.1.val - 1, by omega⟩ (by simp only; omega) (by simp only; omega)
      exact mul_ne_zero (by linarith) (pow_ne_zero _ (chainAct_ne_zero hs _))
    · exact one_ne_zero
  · split_ifs with hv
    · rw [sum_weight_sq_ϑ1 hpos v hv]; exact one_ne_zero
    · exact one_ne_zero

/-- **The motion step of the proof of Lemma `pt-insert`** (`IsoMotion`), for the network
`(1, d_1, …, d_{h-1}, 1)` without biases with `d_1, …, d_{h-2} ≥ 2` and `σ` of degree `r ≥ 2`.
The generic function is `motionGeneric`; at a parameter where it does not vanish the
differential of the motion map is onto for every layer `2 ≤ ℓ ≤ h - 1`
(`fderiv_motionMap_surjective`), and `∑_k c_k Ŝ_k û_k^p`, analytic, vanishes near the parameter
(`isoSum_eventually_eq_zero`), hence everywhere. -/
theorem isoMotion (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} (hr : 2 ≤ s.natDegree) (p : ℕ) {o : LayeredVertex d}
    (ho : o.1 = Fin.last h) : IsoMotion s p o := by
  refine ⟨motionGeneric s, analyticOnNhd_motionGeneric hpos s,
    ⟨skipLayered.ϑ1, motionGeneric_ϑ1_ne_zero hpos hd (by omega)⟩, ?_⟩
  intro θ₀ hg0 ℓ hℓ hℓh c O hO hzero
  obtain ⟨hg1, hg2⟩ := mul_ne_zero_iff.1 hg0
  have hgram : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ ℓ → gramL s θ₀ v ≠ 0 := by
    intro v hv2 hvℓ
    have := Finset.prod_ne_zero_iff.1 hg1 v (Finset.mem_univ _)
    rwa [ite_eq_left ⟨hv2, by omega⟩] at this
  have hrow : ∀ v : LayeredVertex d, ℓ < v.1.val → ∃ a, Graph.weight θ₀ a v ≠ 0 := by
    intro v hv
    have := Finset.prod_ne_zero_iff.1 hg2 v (Finset.mem_univ _)
    rw [ite_eq_left (by omega)] at this
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    exact this (Finset.sum_eq_zero fun a _ => by rw [hall a]; ring)
  exact isoSum_eq_zero_of_eventually s p o ℓ c
    (isoSum_eventually_eq_zero hpos (by omega) p ho hℓ hℓh c hgram hrow hO hzero)

end layered

end ConservationLaws
