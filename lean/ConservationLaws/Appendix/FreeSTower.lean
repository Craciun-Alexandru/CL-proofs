/-
Lemma `app-m-lem:free` for the network of case (S), with the activation `σ_r z^r` in the first
layer and `z^r` in the other hidden layers.
Paper: Appendix D (`appendix/d-monomial.tex`), "Truncated power series as inputs", case (S), and
"Changing the pre-activations".

In case (S) the parameters are the weight matrices, `d_0 = 1`, the input is `1`, and the first
layer has the activations `a^1 = ∑_i σ_i δ^{r-i} W_1^i ∈ 𝒜^{d_1}` (equation
`app-m-eq:first-layer`), the other hidden layers `z^r`. The lemma concerns the constant
coefficients `u^ℓ_0`, `a^ℓ_0` only. The constant coefficient of a product in `𝒜 = ℝ[δ]/(δ^N)` is
the product of the constant coefficients, so
`u^1_0 = W_1 · 1`, `a^1_0 = σ_r (u^1_0)^r`, and `u^ℓ_0 = W_ℓ a^{ℓ-1}_0`, `a^ℓ_0 = (u^ℓ_0)^r` for
`ℓ ≥ 2`. This recursion is `pre0` (the vector `u_0`) and `act0` (the vector `a_0`), for the
layered graph without biases and the input `(1, …, 1)` (`d_0 = 1` in the paper).

The change of variables. Let `c = |σ_r|^{1/r}` and `ε = ±1` the sign of `σ_r`, so that
`σ_r z^r = ε (c z)^r`. The map `L θ = (c W_1, ε W_2, W_3, …, W_h)` is linear and invertible, it
preserves every law `Λ_{ℓ,k}` with `ℓ ≥ 2`, and the network with the single activation `z^r` at
`L θ` has the pre-activations `c u^1_0(θ)` in the first layer and `u^ℓ_0(θ)` in the layers `ℓ ≥ 2`
(`changeOfVariables`). This reduces the lemma to `FreeS.free_one`:

* `free`: **Lemma `app-m-lem:free`** in case (S), first statement;
* `free_generic`: its second statement.
-/
import ConservationLaws.Appendix.FreeS

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.FreeSTower

open scoped Topology Classical
open Set Module MonoFree

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### The constant coefficients of the network of case (S) -/

/-- The activation of the constant coefficients in case (S): `σ_r z^r` in the first layer and
`z^r` in the other layers. -/
noncomputable def actFn (σr : ℝ) (r : ℕ) (a : LayeredVertex d) (z : ℝ) : ℝ :=
  if a.1.val = 1 then σr * z ^ r else z ^ r

/-- The constant coefficients `u^ℓ_0` of the pre-activations of the network of case (S), at the
input `1`: `u_{0,v} = ∑_a w_{av} a_{0,a}` with `a_{0,a} = 1` at the inputs. -/
noncomputable def pre0 (σr : ℝ) (r : ℕ) (θ : (layered d False).Param) : LayeredVertex d → ℝ :=
  (layered d False).acyclic.fix fun v rec =>
    ∑ a, if hav : (layered d False).adj a v then
      Graph.weight θ a v * (if (layered d False).IsInput a then 1 else actFn σr r a (rec a hav))
      else 0

/-- The constant coefficients `a^ℓ_0` of the activations of the network of case (S): `1` at the
inputs, `σ_r (u^1_0)^r` in the first layer and `(u^ℓ_0)^r` in the layers `ℓ ≥ 2`. -/
noncomputable def act0 (σr : ℝ) (r : ℕ) (θ : (layered d False).Param) (a : LayeredVertex d) : ℝ :=
  if (layered d False).IsInput a then 1 else actFn σr r a (pre0 σr r θ a)

/-- The forward recursion `u^ℓ_0 = W_ℓ a^{ℓ-1}_0`. -/
theorem pre0_eq (σr : ℝ) (r : ℕ) (θ : (layered d False).Param) (v : LayeredVertex d) :
    pre0 σr r θ v = ∑ a, Graph.weight θ a v * act0 σr r θ a := by
  rw [pre0, WellFounded.fix_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hav : (layered d False).adj a v
  · rw [dif_pos hav]; rfl
  · rw [dif_neg hav, Graph.weight_of_not_adj θ hav, zero_mul]

/-- The vector `a^{ℓ-1}_0` of the constant coefficients of the activations of the antecedents of
`v`, indexed by all neurons (zero outside the layer `ℓ - 1`). -/
noncomputable def actRow0 (σr : ℝ) (r : ℕ) (θ : (layered d False).Param) (v : LayeredVertex d) :
    LayeredVertex d → ℝ :=
  fun a => if (layered d False).adj a v then act0 σr r θ a else 0

/-! ### Rescaling the rows of the weight matrices -/

/-- The parameter whose row into the neuron `v` is `μ_v` times that of `θ`. -/
noncomputable def scale (μ : LayeredVertex d → ℝ) (θ : (layered d False).Param) :
    (layered d False).Param :=
  Graph.paramOf (fun a v => μ v * Graph.weight θ a v) (fun _ => 0)

theorem weight_scale (μ : LayeredVertex d → ℝ) (θ : (layered d False).Param)
    (a v : LayeredVertex d) : Graph.weight (scale μ θ) a v = μ v * Graph.weight θ a v := by
  rw [scale, Graph.weight_paramOf]
  split_ifs with hav
  · rfl
  · rw [Graph.weight_of_not_adj θ hav, mul_zero]

theorem bias_eq_zero (θ : (layered d False).Param) (v : LayeredVertex d) : Graph.bias θ v = 0 :=
  Graph.bias_of_not_biased θ fun hv => hv.1

theorem scale_scale {μ μ' : LayeredVertex d → ℝ} (hμ : ∀ v, μ v * μ' v = 1)
    (θ : (layered d False).Param) : scale μ (scale μ' θ) = θ :=
  Graph.ext_weight_bias (fun a v => by rw [weight_scale, weight_scale, ← mul_assoc, hμ, one_mul])
    (fun v => by rw [bias_eq_zero, bias_eq_zero])

/-- The rescaling as a continuous linear equivalence of the parameter space. -/
noncomputable def scaleEquiv (μ μ' : LayeredVertex d → ℝ) (hμ : ∀ v, μ v * μ' v = 1)
    (hμ' : ∀ v, μ' v * μ v = 1) : (layered d False).Param ≃L[ℝ] (layered d False).Param :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := scale μ
      invFun := scale μ'
      map_add' := fun θ ξ => Graph.ext_weight_bias
        (fun a v => by simp only [weight_scale, Graph.weight_add]; ring)
        (fun v => by rw [bias_eq_zero, bias_eq_zero])
      map_smul' := fun s θ => Graph.ext_weight_bias
        (fun a v => by simp only [weight_scale, Graph.weight_smul, RingHom.id_apply]; ring)
        (fun v => by rw [bias_eq_zero, bias_eq_zero])
      left_inv := scale_scale hμ'
      right_inv := scale_scale hμ }

theorem scaleEquiv_apply (μ μ' : LayeredVertex d → ℝ) (hμ : ∀ v, μ v * μ' v = 1)
    (hμ' : ∀ v, μ' v * μ v = 1) (θ : (layered d False).Param) :
    scaleEquiv μ μ' hμ hμ' θ = scale μ θ := rfl

theorem scaleEquiv_symm_apply (μ μ' : LayeredVertex d → ℝ) (hμ : ∀ v, μ v * μ' v = 1)
    (hμ' : ∀ v, μ' v * μ v = 1) (θ : (layered d False).Param) :
    (scaleEquiv μ μ' hμ hμ').symm θ = scale μ' θ := rfl

/-! ### The change of variables of case (S) -/

/-- `c = |σ_r|^{1/r}`. -/
noncomputable def cS (σr : ℝ) (r : ℕ) : ℝ := |σr| ^ ((r : ℝ)⁻¹)

/-- `ε = ±1`, the sign of `σ_r`. -/
noncomputable def εS (σr : ℝ) : ℝ := if 0 < σr then 1 else -1

/-- The factors of the rows: `c` in the first layer, `ε` in the second layer, `1` elsewhere. -/
noncomputable def μS (c ε : ℝ) (v : LayeredVertex d) : ℝ :=
  if v.1.val = 1 then c else if v.1.val = 2 then ε else 1

theorem cS_pos {σr : ℝ} (hσr : σr ≠ 0) (r : ℕ) : 0 < cS σr r :=
  Real.rpow_pos_of_pos (abs_pos.2 hσr) _

theorem cS_pow {σr : ℝ} {r : ℕ} (hr : r ≠ 0) : cS σr r ^ r = |σr| := by
  rw [cS, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg σr),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hr), Real.rpow_one]

theorem εS_mul_self (σr : ℝ) : εS σr * εS σr = 1 := by
  unfold εS; split_ifs <;> norm_num

theorem εS_mul_cS_pow {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    εS σr * cS σr r ^ r = σr := by
  rw [cS_pow hr, εS]
  split_ifs with h
  · rw [abs_of_pos h, one_mul]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hσr)]; ring

/-- `σ_r z^r = ε (c z)^r`. -/
theorem actFn_one_eq {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0) (z : ℝ) :
    σr * z ^ r = εS σr * (cS σr r * z) ^ r := by
  rw [mul_pow, ← mul_assoc, εS_mul_cS_pow hσr hr]

theorem μS_mul {c ε : ℝ} (hc : c ≠ 0) (hε : ε * ε = 1) (v : LayeredVertex d) :
    μS c ε v * μS c⁻¹ ε v = 1 := by
  unfold μS; split_ifs
  · exact mul_inv_cancel₀ hc
  · exact hε
  · exact one_mul 1

theorem μS_mul' {c ε : ℝ} (hc : c ≠ 0) (hε : ε * ε = 1) (v : LayeredVertex d) :
    μS c⁻¹ ε v * μS c ε v = 1 := by
  rw [mul_comm]; exact μS_mul hc hε v

/-- The change of variables `L θ = (c W_1, ε W_2, W_3, …, W_h)`. -/
noncomputable def L (σr : ℝ) (hσr : σr ≠ 0) (r : ℕ) :
    (layered d False).Param ≃L[ℝ] (layered d False).Param :=
  scaleEquiv (μS (cS σr r) (εS σr)) (μS (cS σr r)⁻¹ (εS σr))
    (μS_mul (cS_pos hσr r).ne' (εS_mul_self σr)) (μS_mul' (cS_pos hσr r).ne' (εS_mul_self σr))

theorem weight_L {σr : ℝ} (hσr : σr ≠ 0) (r : ℕ) (θ : (layered d False).Param)
    (a v : LayeredVertex d) :
    Graph.weight (L σr hσr r θ) a v = μS (cS σr r) (εS σr) v * Graph.weight θ a v :=
  weight_scale _ θ a v

theorem weight_L_symm {σr : ℝ} (hσr : σr ≠ 0) (r : ℕ) (θ : (layered d False).Param)
    (a v : LayeredVertex d) :
    Graph.weight ((L σr hσr r).symm θ) a v = μS (cS σr r)⁻¹ (εS σr) v * Graph.weight θ a v :=
  weight_scale _ θ a v

/-- The pre-activations of the network with the activation `z^r` at `L θ` are `c u^1_0(θ)` in the
first layer and `u^ℓ_0(θ)` in the layers `ℓ ≥ 2`. -/
theorem pre_L (hd : ∀ ℓ, 0 < d ℓ) {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0)
    (θ : (layered d False).Param) (v : LayeredVertex d) (hv : 1 ≤ v.1.val) :
    (layered d False).pre (fun z => z ^ r) (L σr hσr r θ) oneIn v
      = (if v.1.val = 1 then cS σr r else 1) * pre0 σr r θ v := by
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    rw [Graph.pre_eq, pre0_eq, bias_eq_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [weight_L]
    by_cases hav : (layered d False).adj a v
    · have hav' : a.1.val + 1 = v.1.val := hav
      by_cases hv1 : v.1.val = 1
      · have ha : (layered d False).IsInput a := (layered.isInput_iff hd a).2 (by omega)
        rw [Graph.act_of_isInput _ _ _ ha, act0, if_pos ha, μS, if_pos hv1, if_pos hv1]
        simp [oneIn]
      · have ha : ¬ (layered d False).IsInput a := fun h' =>
          absurd ((layered.isInput_iff hd a).1 h') (by omega)
        rw [Graph.act_of_not_isInput _ _ _ ha, ih a hav (by omega), act0, if_neg ha, actFn,
          if_neg hv1, μS, if_neg hv1]
        by_cases hv2 : v.1.val = 2
        · have ha1 : a.1.val = 1 := by omega
          rw [if_pos hv2, if_pos ha1, if_pos ha1, actFn_one_eq hσr hr]
          ring
        · have ha1 : a.1.val ≠ 1 := by omega
          rw [if_neg hv2, if_neg ha1, if_neg ha1]
          ring
    · rw [Graph.weight_of_not_adj θ hav]; ring

/-- The laws `Λ_{ℓ,k}` with `ℓ ≥ 2` are invariant under `L`. -/
theorem Lambda_L {σr : ℝ} (hσr : σr ≠ 0) (r : ℕ) (θ : (layered d False).Param)
    (v : LayeredVertex d) (hv : 2 ≤ v.1.val) :
    Graph.Lambda (G := layered d False) 1 0 r v (L σr hσr r θ)
      = Graph.Lambda (G := layered d False) 1 0 r v θ := by
  have hsq : (μS (cS σr r) (εS σr) v) ^ 2 = 1 := by
    rw [μS, if_neg (by omega)]
    split_ifs
    · rw [sq, εS_mul_self]
    · norm_num
  have hcol : ∀ t, Graph.weight (L σr hσr r θ) v t = Graph.weight θ v t := by
    intro t
    rw [weight_L]
    by_cases hvt : (layered d False).adj v t
    · have : v.1.val + 1 = t.1.val := hvt
      rw [μS, if_neg (by omega), if_neg (by omega), one_mul]
    · rw [Graph.weight_of_not_adj θ hvt, mul_zero]
  simp only [Graph.Lambda, hcol, bias_eq_zero, weight_L, mul_pow, hsq, one_mul]

/-- **The change of variables of case (S).** Let `σ_r ≠ 0`, `r ≥ 1`, `c = |σ_r|^{1/r} > 0` and
`ε = ±1` the sign of `σ_r`. Then `σ_r z^r = ε (c z)^r`, and the map
`L θ = (c W_1, ε W_2, W_3, …, W_h)` is a linear isomorphism of the parameter space which preserves
every law `Λ_{ℓ,k}` with `ℓ ≥ 2`, and the pre-activations of the network with the activation `z^r`
at `L θ` and the input `1` are `c u^1_0(θ)` in the first layer and `u^ℓ_0(θ)` in the layers
`ℓ ≥ 2`, where `u_0` are the constant coefficients of the pre-activations of the network of
case (S). -/
theorem changeOfVariables (hd : ∀ ℓ, 0 < d ℓ) {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    0 < cS σr r ∧ (εS σr = 1 ∨ εS σr = -1) ∧ (∀ z, σr * z ^ r = εS σr * (cS σr r * z) ^ r) ∧
      (∀ θ a v, Graph.weight (L (d := d) σr hσr r θ) a v =
        (if v.1.val = 1 then cS σr r else if v.1.val = 2 then εS σr else 1) *
          Graph.weight θ a v) ∧
      (∀ θ v, 2 ≤ v.1.val → Graph.Lambda (G := layered d False) 1 0 r v (L σr hσr r θ)
        = Graph.Lambda (G := layered d False) 1 0 r v θ) ∧
      (∀ θ v, v.1.val = 1 →
        (layered d False).pre (fun z => z ^ r) (L σr hσr r θ) oneIn v = cS σr r * pre0 σr r θ v) ∧
      ∀ θ v, 2 ≤ v.1.val →
        (layered d False).pre (fun z => z ^ r) (L σr hσr r θ) oneIn v = pre0 σr r θ v := by
  refine ⟨cS_pos hσr r, ?_, actFn_one_eq hσr hr, weight_L hσr r, fun θ v hv => Lambda_L hσr r θ v hv,
    fun θ v hv => ?_, fun θ v hv => ?_⟩
  · unfold εS; split_ifs <;> simp
  · rw [pre_L hd hσr hr θ v (by omega), if_pos hv]
  · rw [pre_L hd hσr hr θ v (by omega), if_neg (by omega), one_mul]

/-! ### The lemma -/

/-- Rescaling two vectors by nonzero numbers preserves their linear independence. -/
theorem linearIndependent_pair_smul {ι : Type*} {f g : ι → ℝ} {α β : ℝ} (hα : α ≠ 0)
    (hβ : β ≠ 0) (hfg : LinearIndependent ℝ ![f, g]) : LinearIndependent ℝ ![α • f, β • g] := by
  rw [LinearIndependent.pair_iff] at hfg ⊢
  intro s t hst
  have := hfg (s * α) (t * β) (by rw [mul_smul, mul_smul]; exact hst)
  exact ⟨(mul_eq_zero.1 this.1).resolve_right hα, (mul_eq_zero.1 this.2).resolve_right hβ⟩

/-- The vector `a^{ℓ-1}` of the network with the activation `z^r` at `L θ` is `ε a^1_0(θ)` for
`ℓ = 2` and `a^{ℓ-1}_0(θ)` for `ℓ ≥ 3`. -/
theorem actRow_L (hd : ∀ ℓ, 0 < d ℓ) {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0)
    (θ : (layered d False).Param) (v : LayeredVertex d) (hv : 2 ≤ v.1.val) :
    actRow (fun z => z ^ r) (L σr hσr r θ) oneIn v
      = (if v.1.val = 2 then εS σr else 1) • actRow0 σr r θ v := by
  funext a
  simp only [actRow, actRow0, Pi.smul_apply, smul_eq_mul]
  split_ifs with hav hv2 hv2
  · have hav' : a.1.val + 1 = v.1.val := hav
    have ha : ¬ (layered d False).IsInput a := fun h' =>
      absurd ((layered.isInput_iff hd a).1 h') (by omega)
    rw [Graph.act_of_not_isInput _ _ _ ha, pre_L hd hσr hr θ a (by omega), act0, if_neg ha,
      actFn, if_pos (by omega), if_pos (by omega), mul_pow]
    have e1 := εS_mul_cS_pow hσr hr
    have e2 := εS_mul_self σr
    linear_combination (εS σr * pre0 σr r θ a ^ r) * e1 - (cS σr r ^ r * pre0 σr r θ a ^ r) * e2
  · have hav' : a.1.val + 1 = v.1.val := hav
    have ha : ¬ (layered d False).IsInput a := fun h' =>
      absurd ((layered.isInput_iff hd a).1 h') (by omega)
    rw [Graph.act_of_not_isInput _ _ _ ha, pre_L hd hσr hr θ a (by omega), act0, if_neg ha,
      actFn, if_neg (by omega), if_neg (by omega), one_mul, one_mul]
  · rw [mul_zero]
  · rw [mul_zero]

/-- The assumption of the lemma at `θ` for the network of case (S) is the assumption of
`FreeS.free_one` at `L θ`. -/
theorem linearIndependent_L_iff (hd : ∀ ℓ, 0 < d ℓ) {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0)
    (θ : (layered d False).Param) (v : LayeredVertex d) (hv : 2 ≤ v.1.val) :
    LinearIndependent ℝ ![fun a => Graph.weight (L σr hσr r θ) a v,
        actRow (fun z => z ^ r) (L σr hσr r θ) oneIn v] ↔
      LinearIndependent ℝ ![fun a => Graph.weight θ a v, actRow0 σr r θ v] := by
  set α := μS (cS σr r) (εS σr) v
  set β : ℝ := if v.1.val = 2 then εS σr else 1
  have hε : εS σr ≠ 0 := fun h0 => by have := εS_mul_self σr; rw [h0, zero_mul] at this; simp at this
  have hα : α ≠ 0 := by
    simp only [α, μS, if_neg (show v.1.val ≠ 1 by omega)]
    split_ifs
    · exact hε
    · exact one_ne_zero
  have hβ : β ≠ 0 := by
    simp only [β]; split_ifs
    · exact hε
    · exact one_ne_zero
  have e1 : (fun a => Graph.weight (L σr hσr r θ) a v) = α • fun a => Graph.weight θ a v := by
    funext a; rw [weight_L]; rfl
  rw [e1, actRow_L hd hσr hr θ v hv]
  refine ⟨fun hli => ?_, linearIndependent_pair_smul hα hβ⟩
  have := linearIndependent_pair_smul (inv_ne_zero hα) (inv_ne_zero hβ) hli
  rwa [inv_smul_smul₀ hα, inv_smul_smul₀ hβ] at this

/-- **Lemma `app-m-lem:free` in case (S).** Let `σ_r ≠ 0` be the leading coefficient of the
activation of the first layer and `r ≥ 1` its degree, let `1 ≤ j`, and let `θ` be such that the
vectors `W_ℓ[k, :]` and `a^{ℓ-1}_0` are linearly independent for all homogeneous layers
`2 ≤ ℓ ≤ j` and all `k`, where `u_0`, `a_0` are the constant coefficients of the network of
case (S) at the input `1`. Then for all prescribed speeds `p_v` there is a vector `τ ∈ 𝒯_θ` (the
intersection of the kernels of the differentials of the laws
`Λ_{ℓ,k} = ½ ‖W_ℓ[k, :]‖² - r/2 ‖W_{ℓ+1}[:, k]‖²` of the homogeneous layers `ℓ ≥ 2`), with zero
entries at the matrices `W_{j+1}, …, W_h`, such that `∂_τ u^ℓ_{0,k} = p_{ℓ,k}` for all `ℓ ≤ j`. -/
theorem free (hd : ∀ ℓ, 0 < d ℓ) {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0) {j : ℕ}
    (hj : 1 ≤ j) (θ : (layered d False).Param)
    (hli : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
      LinearIndependent ℝ ![fun a => Graph.weight θ a v, actRow0 σr r θ v])
    (p : LayeredVertex d → ℝ) :
    ∃ τ : (layered d False).Param,
      (∀ v, (layered d False).IsHidden v → 2 ≤ v.1.val →
        fderiv ℝ (Graph.Lambda (G := layered d False) 1 0 r v) θ τ = 0) ∧
      (∀ a v : LayeredVertex d, j < v.1.val → Graph.weight τ a v = 0) ∧
      ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val ≤ j →
        fderiv ℝ (fun θ' => pre0 σr r θ' v) θ τ = p v := by
  set m : LayeredVertex d → ℝ := fun v => if v.1.val = 1 then cS σr r else 1
  have hm : ∀ v, m v ≠ 0 := fun v => by
    simp only [m]; split_ifs
    · exact (cS_pos hσr r).ne'
    · exact one_ne_zero
  obtain ⟨τ', hΛ, habove, hpre⟩ := FreeS.free_one hd (differentiable_pow r) (r : ℝ) hj ((L (d := d) σr hσr r) θ)
    (fun v h1 h2 => (linearIndependent_L_iff hd hσr hr θ v h1).2 (hli v h1 h2))
    (fun v => m v * p v)
  refine ⟨(L (d := d) σr hσr r).symm τ', fun v hv hv2 => ?_, fun a v hv => ?_, fun v h1 h2 => ?_⟩
  · have := hΛ v hv hv2
    rw [skipLayered.fderiv_Lambda_apply] at this ⊢
    rw [← this]
    have hcol : ∀ (ξ : (layered d False).Param) t,
        Graph.weight ξ v t * Graph.weight ((L σr hσr r).symm τ') v t
          = Graph.weight ((L (d := d) σr hσr r) ξ) v t * Graph.weight τ' v t := by
      intro ξ t
      rw [weight_L_symm, weight_L]
      by_cases hvt : (layered d False).adj v t
      · have : v.1.val + 1 = t.1.val := hvt
        simp only [μS, if_neg (show t.1.val ≠ 1 by omega), if_neg (show t.1.val ≠ 2 by omega)]
        ring
      · rw [Graph.weight_of_not_adj ξ hvt]; ring
    have hrow : ∀ a, Graph.weight θ a v * Graph.weight ((L σr hσr r).symm τ') a v
        = Graph.weight ((L (d := d) σr hσr r) θ) a v * Graph.weight τ' a v := by
      intro a
      rw [weight_L_symm, weight_L]
      have : μS (cS σr r)⁻¹ (εS σr) v = μS (cS σr r) (εS σr) v := by
        simp only [μS, show v.1.val ≠ 1 by omega, if_false]
      rw [this]; ring
    simp only [hcol, hrow]
  · rw [weight_L_symm, habove a v hv, mul_zero]
  · have e : (fun θ' => pre0 σr r θ' v)
        = fun θ' => (m v)⁻¹ * (layered d False).pre (fun z => z ^ r) ((L (d := d) σr hσr r) θ') oneIn v := by
      funext θ'
      rw [pre_L hd hσr hr θ' v h1, ← mul_assoc, inv_mul_cancel₀ (hm v), one_mul]
    have hD : HasFDerivAt (fun θ' => (m v)⁻¹ * (layered d False).pre (fun z => z ^ r) ((L (d := d) σr hσr r) θ')
        oneIn v) ((m v)⁻¹ • (fderiv ℝ (fun ϑ' => (layered d False).pre (fun z => z ^ r) ϑ' oneIn v)
          ((L (d := d) σr hσr r) θ)).comp ((L (d := d) σr hσr r : _ ≃L[ℝ] _) : (layered d False).Param →L[ℝ] (layered d False).Param)) θ :=
      (((Graph.differentiableAt_pre' (differentiable_pow r) ((L (d := d) σr hσr r) θ) oneIn v).hasFDerivAt).comp θ
        ((L (d := d) σr hσr r : _ ≃L[ℝ] _) : (layered d False).Param →L[ℝ] (layered d False).Param).hasFDerivAt).const_mul _
    rw [e, hD.fderiv]
    change (m v)⁻¹ * fderiv ℝ (fun ϑ' => (layered d False).pre (fun z => z ^ r) ϑ' oneIn v)
      ((L (d := d) σr hσr r) θ) ((L (d := d) σr hσr r) ((L (d := d) σr hσr r).symm τ')) = p v
    rw [ContinuousLinearEquiv.apply_symm_apply, hpre v h1 h2, ← mul_assoc, inv_mul_cancel₀ (hm v), one_mul]

/-- **Lemma `app-m-lem:free` in case (S), second statement.** If `d_{ℓ-1} ≥ 2` for all homogeneous
layers `2 ≤ ℓ ≤ j`, the assumption of `free` holds for generic `θ`: there is a real-analytic
function `g` of `θ`, not identically zero, such that the vectors `W_ℓ[k, :]` and `a^{ℓ-1}_0` are
linearly independent for `2 ≤ ℓ ≤ j` and all `k` wherever `g(θ) ≠ 0`. -/
theorem free_generic (hd : ∀ ℓ, 0 < d ℓ) {σr : ℝ} (hσr : σr ≠ 0) {r : ℕ} (hr : r ≠ 0) (j : ℕ)
    (hw : ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
      2 ≤ d ⟨v.1.val - 1, by omega⟩) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ∀ v : LayeredVertex d, 2 ≤ v.1.val → v.1.val ≤ j →
        LinearIndependent ℝ ![fun a => Graph.weight θ a v, actRow0 σr r θ v] := by
  obtain ⟨g, hg, ⟨ϑ0, h0⟩, hgood⟩ := FreeS.free_one_generic hd r j hw
  refine ⟨fun θ => g (L (d := d) σr hσr r θ), fun θ _ => ?_, ⟨(L (d := d) σr hσr r).symm ϑ0, ?_⟩,
    fun θ hθ v h1 h2 => (linearIndependent_L_iff hd hσr hr θ v h1).1 (hgood _ hθ v h1 h2)⟩
  · exact (hg _ (mem_univ _)).comp
      ((L (d := d) σr hσr r : (layered d False).Param →L[ℝ] (layered d False).Param).analyticAt θ)
  · simpa using h0

end ConservationLaws.Appendix.FreeSTower
