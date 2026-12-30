/-
**Proposition `prop:onepower`**: one hidden layer, `σ(z) = z^r`, no biases.

Let `r ≥ 2`, `d = (d_0, m, 1)` with `d_0 ≥ 2`, no biases: `f(x) = ∑_k a_k ⟨w_k, x⟩^r`, with
`D = m (d_0 + 1)` parameters. The Lie rank satisfies `K ≥ m d_0 = D - m` at some parameter,
hence on the complement of the zero set of a real-analytic function which is not identically
zero; with the `m` balances, `K = D - m` there, i.e. the balances are complete.

The proof follows the argument of the proposition: the training gradients are the fields
`X_{⟨·,x⟩^r}` (`coord_field`), whose Lie algebra contains the fields `X_φ` of the forms
`φ_1 = y^r / r` and `φ_j = y^{r-1} z_j` (polarization); a bracket of `l` fields `X_φ` is `m` copies
of one field, homogeneous of degree `l(r-1)+1`, whose `w`-component is `a^l` times the bracket of
the `∇φ` plus lower powers of `a`; at `(a_k, w_k) = t_k (a, e_1)` with `a` large the brackets
`(ad G_1)^{l-1} G_j`, `[G_j, (ad G_1)^{l-2} G_j]`, `l = 3, 5, …`, and the Vandermonde matrix in
`t_k^{2(r-1)}` give all `m d_0` directions `∂_{w_k}`. The steps are in `OnePower/Model.lean` and
`OnePower/Rank.lean`; this file identifies the network with the fields in coordinates.

* `coord`: the coordinates `(a_k, w_k)_k` of a parameter, a linear isomorphism
  (`coord_injective`, `coord_surjective`);
* `coord_field`: in these coordinates the training gradient at the input `x` is the field
  `a_k' = ⟨w_k, x⟩^r`, `w_k' = a_k r ⟨w_k, x⟩^{r-1} x`;
* `exists_le_lieRank`: `K(θ) + m ≥ D` at some parameter;
* `monomial_partA`: `K(θ) + m = D` outside the zero set of a real-analytic `g ≢ 0`.
-/
import ConservationLaws.OnePower.Rank
import ConservationLaws.PolyRes.NoLawRes
import ConservationLaws.TwoLayer.Resonant
import ConservationLaws.BottleneckLayered
import ConservationLaws.DagRank
import ConservationLaws.Generic

set_option linter.unusedSectionVars false

namespace ConservationLaws.OnePowerProp

open scoped RealInnerProductSpace Gradient ContDiff Classical
open Module TwoLayer PolyRes

variable {d : Fin 3 → ℕ}

/-- The coordinates `(a_k, w_k)_k` of a parameter, as a linear map. -/
noncomputable def coordL (hd : ∀ ℓ, 0 < d ℓ) :
    (layered d False).Param →ₗ[ℝ] (Fin (d 1) → Neuron (layered d False).Input) where
  toFun θ k := (aw hd θ k, fun i => Graph.weight θ i.1 ⟨1, k⟩)
  map_add' θ ξ := by
    funext k
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp [aw]
  map_smul' c θ := by
    funext k
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp [aw]

/-- The coordinates `(a_k, w_k)_k` of a parameter: `a_k` is the weight from the hidden neuron
`k` to the output, `w_k` the vector of the weights from the inputs to `k`. -/
noncomputable def coord (hd : ∀ ℓ, 0 < d ℓ) :
    (layered d False).Param →L[ℝ] (Fin (d 1) → Neuron (layered d False).Input) :=
  LinearMap.toContinuousLinearMap (coordL hd)

theorem coord_apply (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d False).Param) (k : Fin (d 1)) :
    coord hd θ k = (aw hd θ k, fun i => Graph.weight θ i.1 ⟨1, k⟩) := rfl

/-- The weight of an edge, read as an inner product with a coordinate vector. -/
theorem weight_eq_inner {a v : LayeredVertex d} (h : (layered d False).adj a v)
    (θ : (layered d False).Param) :
    Graph.weight θ a v
      = ⟪EuclideanSpace.single (Sum.inl ⟨(a, v), h⟩ : (layered d False).Index) (1 : ℝ), θ⟫ := by
  rw [EuclideanSpace.inner_single_left]
  simp [Graph.weight, h]

/-- The weights of a coordinate vector. -/
theorem weight_single {a₀ v₀ : LayeredVertex d} (h₀ : (layered d False).adj a₀ v₀)
    (a v : LayeredVertex d) :
    Graph.weight (EuclideanSpace.single (Sum.inl ⟨(a₀, v₀), h₀⟩ : (layered d False).Index)
      (1 : ℝ)) a v = if a = a₀ ∧ v = v₀ then 1 else 0 := by
  unfold Graph.weight
  split_ifs with h1 h2 h2
  · obtain ⟨rfl, rfl⟩ := h2
    simp
  · rw [PiLp.single_apply, ite_eq_right]
    intro he
    apply h2
    simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact he
  · exact absurd (h2.1 ▸ h2.2 ▸ h₀) h1
  · rfl

/-- **The training gradients in coordinates**: for `σ(z) = z^r`, in the coordinates
`(a_k, w_k)_k`, the gradient `∇_θ f_θ(x)` is the field `a_k' = ⟨w_k, x⟩^r`,
`w_k' = a_k r ⟨w_k, x⟩^{r-1} x`, i.e. `m` copies of the field `X_{⟨·, x⟩^r}` of one neuron. -/
theorem coord_field (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (r : ℕ) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (o : (layered d False).Output) :
    coord hd (((layered d False).family (fun z => z ^ r) ∅).field θ x o)
      = mField r (d 1) 1 x (coord hd θ) := by
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => differentiableAt_pow r
  have hx : x ∈ (layered d False).admissible (fun z => z ^ r) ∅ θ := fun _ _ => Set.notMem_empty _
  have hwl : ∀ k, wl θ k x = lf x (fun i => Graph.weight θ i.1 ⟨1, k⟩) := by
    intro k
    simp only [wl, lin_apply, lf]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinp : ∀ i : (layered d False).Input, i.1.1 = 0 := fun i =>
    Fin.ext ((layered.isInput_iff hd i.1).mp i.2)
  funext k
  refine Prod.ext ?_ ?_
  · -- the component `a_k`
    have hadj : (layered d False).adj ⟨1, k⟩ (outV hd) := by
      show (1 : Fin 3).val + 1 = (2 : Fin 3).val; rfl
    rw [coord_apply, aw, weight_eq_inner hadj, inner_field_eq hd hout hK hx, T]
    have h1 : ∀ k', aw hd (EuclideanSpace.single (Sum.inl ⟨(⟨1, k⟩, outV hd), hadj⟩ :
        (layered d False).Index) (1 : ℝ)) k' = if k' = k then 1 else 0 := by
      intro k'
      rw [aw, weight_single]
      simp
    have h2 : ∀ k', wl (EuclideanSpace.single (Sum.inl ⟨(⟨1, k⟩, outV hd), hadj⟩ :
        (layered d False).Index) (1 : ℝ)) k' x = 0 := by
      intro k'
      simp only [wl, lin_apply, weight_single]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]
      · ring
      · rintro ⟨-, h⟩
        simp [outV] at h
    simp only [h1, h2, ite_mul, one_mul, zero_mul, mul_zero, add_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [mField, diagField, nField, coord_apply, one_mul, hwl]
  · -- the components `w_k`
    funext i
    have hadj : (layered d False).adj i.1 ⟨1, k⟩ := by
      show i.1.1.val + 1 = (1 : Fin 3).val
      rw [hinp i]; rfl
    show Graph.weight _ i.1 ⟨1, k⟩ = _
    rw [weight_eq_inner hadj, inner_field_eq hd hout hK hx, T]
    have h1 : ∀ k', aw hd (EuclideanSpace.single (Sum.inl ⟨(i.1, ⟨1, k⟩), hadj⟩ :
        (layered d False).Index) (1 : ℝ)) k' = 0 := by
      intro k'
      rw [aw, weight_single, ite_eq_right]
      rintro ⟨-, h⟩
      simp [outV] at h
    have h2 : ∀ k', wl (EuclideanSpace.single (Sum.inl ⟨(i.1, ⟨1, k⟩), hadj⟩ :
        (layered d False).Index) (1 : ℝ)) k' x = if k' = k then x i else 0 := by
      intro k'
      simp only [wl, lin_apply, weight_single]
      by_cases hk : k' = k
      · subst hk
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          rw [ite_eq_right, zero_mul]
          rintro ⟨h, -⟩
          exact hb (Subtype.ext h)
        · simp
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right, zero_mul]
        rintro ⟨-, h⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
        exact hk h
    simp only [h1, h2, zero_mul, zero_add, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [mField, diagField, nField, coord_apply, Pi.smul_apply, smul_eq_mul, hwl,
      deriv_pow_field]

/-- The coordinates determine the parameter. -/
theorem coord_injective (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) :
    Function.Injective (coord hd) := by
  intro θ ξ h
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · by_cases hadj : (layered d False).adj a v
    · obtain ⟨⟨la, hla⟩, ia⟩ := a
      obtain ⟨⟨lv, hlv⟩, iv⟩ := v
      have hl : la + 1 = lv := hadj
      interval_cases la
      · obtain rfl : lv = 1 := by omega
        have hin : (layered d False).IsInput ⟨⟨0, hla⟩, ia⟩ :=
          (layered.isInput_iff hd _).mpr rfl
        exact congrArg (fun q => (q iv).2 ⟨_, hin⟩) h
      · obtain rfl : lv = 2 := by omega
        have hiv : (⟨⟨2, hlv⟩, iv⟩ : LayeredVertex d) = outV hd := by
          simp only [outV, Sigma.mk.inj_iff, heq_iff_eq]
          refine ⟨rfl, Fin.ext ?_⟩
          have := iv.isLt
          have h2 : d ⟨2, hlv⟩ = 1 := hout
          show iv.val = 0
          omega
        rw [hiv]
        exact congrArg (fun q => (q ia).1) h
      · omega
    · rw [Graph.weight_of_not_adj θ hadj, Graph.weight_of_not_adj ξ hadj]
  · have hnb : ¬ (layered d False).biased v := fun hb => hb.1
    rw [Graph.bias_of_not_biased θ hnb, Graph.bias_of_not_biased ξ hnb]

theorem finrank_param_eq (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) :
    finrank ℝ (layered d False).Param = d 1 * (1 + Fintype.card (layered d False).Input) := by
  rw [layered.finrank_param, card_input hd, Fin.sum_univ_two]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, hout]
  ring

theorem finrank_coords :
    finrank ℝ (Fin (d 1) → Neuron (layered d False).Input)
      = d 1 * (1 + Fintype.card (layered d False).Input) := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]

/-- The coordinates `(a_k, w_k)_k` take every value. -/
theorem coord_surjective (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) :
    Function.Surjective (coord hd) := by
  have hinj : Function.Injective ((coord hd : (layered d False).Param →L[ℝ] _) :
      (layered d False).Param →ₗ[ℝ] (Fin (d 1) → Neuron (layered d False).Input)) :=
    coord_injective hd hout
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_param_eq hd hout).trans finrank_coords.symm)).mp hinj

theorem card_hidden_eq (hd : ∀ ℓ, 0 < d ℓ) : Fintype.card (layered d False).Hidden = d 1 := by
  rw [layered.card_hidden hd, Fin.sum_univ_three]
  simp

/-- **Proposition `prop:onepower`, the rank at one parameter**: for `σ(z) = z^r`, `r ≥ 2`, and
`d = (d_0, d_1, d_2)` with positive widths, `d_2 = 1` and `d_0 ≥ 2`, without biases, there is a
parameter with `K(θ) ≥ D - S = d_0 d_1`. This is the case `h = 2` of
`layered.exists_le_lieRank_monomial_unified`, proved by the argument of the proposition. -/
theorem exists_le_lieRank {r : ℕ} (hr : 2 ≤ r) (d : Fin 3 → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last 2) = 1) (hd : ∀ ℓ : Fin 3, ℓ.val + 1 < 2 → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden := by
  have hout : d 2 = 1 := hlast
  have h0 : 2 ≤ d 0 := hd 0 (by norm_num)
  have hn : ∃ i j : (layered d False).Input, i ≠ j := by
    refine ⟨inp hpos ⟨0, by omega⟩, inp hpos ⟨1, by omega⟩, fun h => ?_⟩
    have := congrArg (fun v => v.1.2.val) h
    simp [inp] at this
  obtain ⟨q, hq⟩ := exists_le_lieDim_mField_one (m := d 1) (ι := (layered d False).Input) hr hn
  obtain ⟨θ, rfl⟩ := coord_surjective hpos hout q
  refine ⟨θ, ?_⟩
  set F := (layered d False).family (fun z => z ^ r) ∅ with hFdef
  have hF : ∀ k, ContDiff ℝ ∞ (F.gens k) := fun k =>
    (layered d False).contDiff_field (fun z _ => analyticAt_id.pow r) k.1 k.2
  have hrel := lieDim_le_of_related (coord hpos) 0 (B := F.gens)
    (B' := fun k : ((layered d False).Input → ℝ) × (layered d False).Output =>
      mField r (d 1) 1 k.1) hF (fun k => contDiff_mField r (d 1) 1 k.1)
    (fun k θ' => by rw [add_zero]; exact coord_field hpos hout r θ' k.1 k.2) θ
  rw [add_zero] at hrel
  have o₀ : (layered d False).Output := ⟨outV hpos, outV_isOutput hpos⟩
  have hidx : lieDim (fun x => mField r (d 1) 1 x) (coord hpos θ)
      ≤ lieDim (fun k : ((layered d False).Input → ℝ) × (layered d False).Output =>
          mField r (d 1) 1 k.1) (coord hpos θ) := by
    unfold lieDim
    exact Submodule.finrank_mono (lieEval_mono (fun x => LieSpan.gen (B := fun k :
      ((layered d False).Input → ℝ) × (layered d False).Output => mField r (d 1) 1 k.1)
      (x, o₀)) _)
  rw [Family.lieRank_eq, finrank_param_eq hpos hout, card_hidden_eq hpos]
  have := hq.trans (hidx.trans hrel)
  rw [mul_add, mul_one]
  omega

/-- **Proposition `prop:onepower`** (the case `h = 2` of Theorem `app-thm:monomial` (A),
`layered.monomial_partA_unified`), by the argument of the proposition: for `σ(z) = z^r`,
`r ≥ 2`, and `d = (d_0, d_1, 1)` with `d_0 ≥ 2`, without biases, there is a real-analytic function
`g` on the parameter space, not identically zero, such that `K(θ) + S = D` for every `θ` with
`g(θ) ≠ 0`: the `S = d_1` balances are complete. -/
theorem monomial_partA {r : ℕ} (hr : 2 ≤ r) (d : Fin 3 → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last 2) = 1) (hd : ∀ ℓ : Fin 3, ℓ.val + 1 < 2 → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden = finrank ℝ (layered d False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank hr d hpos hlast hd
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
    (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
  have := hgK θ hθ
  omega

/-- **Proposition `prop:onepower`** for `f(x) = ∑_{k=1}^m a_k ⟨w_k, x⟩^r` on `ℝ^{d_0}`: for `r ≥ 2`,
`d_0 ≥ 2` and `m ≥ 1` there is a parameter at which the Lie rank is at least `m d_0 = D - m`. -/
theorem exists_mul_le_lieRank {r : ℕ} (hr : 2 ≤ r) {d₀ m : ℕ} (hd₀ : 2 ≤ d₀) (hm : 1 ≤ m) :
    ∃ θ : (layered ![d₀, m, 1] False).Param,
      m * d₀ ≤ ((layered ![d₀, m, 1] False).family (fun z => z ^ r) ∅).lieRank θ := by
  have hpos : ∀ ℓ, 0 < (![d₀, m, 1] : Fin 3 → ℕ) ℓ := by
    intro ℓ
    fin_cases ℓ <;> simp <;> omega
  obtain ⟨θ, h⟩ := exists_le_lieRank hr ![d₀, m, 1] hpos rfl fun ℓ hℓ => by
    obtain rfl : ℓ = 0 := Fin.ext (by omega)
    simpa using hd₀
  refine ⟨θ, ?_⟩
  rw [finrank_param_eq hpos rfl, card_hidden_eq hpos, card_input hpos] at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [mul_add, mul_one] at h
  omega

end ConservationLaws.OnePowerProp
