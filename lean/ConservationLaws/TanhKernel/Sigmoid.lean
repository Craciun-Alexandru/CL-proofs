/-
**The sigmoid network as a `tanh` network** (proof of Corollary `app-s-cor:tanh`,
sections/appendix/c-no-laws.tex).

Since `ς(z) = 1/2 + 1/2 tanh(z/2)` (`sigmoid_eq_tanh`), the sigmoid network at `θ = (W_ℓ, b_ℓ)`
(with or without biases) is the `tanh` network *with biases* at `sigToTanh θ`, whose
pre-activations are `ũ^ℓ = u^ℓ/2` for the hidden layers and `ũ^h = u^h`:
* `W̃_1 = s_1 W_1`, `b̃_1 = s_1 b_1`,
* `W̃_ℓ = s_ℓ W_ℓ / 2`, `b̃_ℓ = s_ℓ (b_ℓ + W_ℓ 𝟙 / 2)` for `ℓ ≥ 2`,
with `s_ℓ = 1/2` for `ℓ < h` and `s_h = 1`. This is the paper's map
(`W̃_1 = W_1/2`, `b̃_1 = b_1/2`, `W̃_ℓ = W_ℓ/4`, `b̃_ℓ = b_ℓ/2 + W_ℓ𝟙/4`, `W̃_h = W_h/2`,
`b̃_h = b_h + W_h𝟙/2`); the uniform formula also covers `h = 1`, where the paper's formulas
for `ℓ = 1` and `ℓ = h` conflict (there `W̃_1 = W_1`, `b̃_1 = b_1`).

* `sigToTanh`: the map, continuous linear and injective (`sigToTanh_injective`);
* `pre_sigToTanh`: `ũ^ℓ = s_ℓ u^ℓ` for `ℓ ≥ 1`; `out_sigToTanh`: the outputs agree;
* `kernel_sigmoid_eq_bot`: if `N^{tanh}(sigToTanh θ) = 0` then `N^{ς}(θ) = 0`.
-/
import ConservationLaws.TanhKernel.Reparam
import ConservationLaws.Dilation.Examples
import Mathlib.Analysis.SpecialFunctions.Sigmoid

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Set

/-- `ς(z) = 1/2 + tanh(z/2)/2`. -/
theorem sigmoid_eq_tanh (z : ℝ) : Real.sigmoid z = 1 / 2 + 1 / 2 * Real.tanh (z / 2) := by
  rw [Real.sigmoid_def, Real.tanh_eq]
  have e1 : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1]
  have ha := Real.exp_pos (z / 2)
  have hb := Real.exp_pos (-(z / 2))
  have h1 : 1 + Real.exp (-(z / 2)) * Real.exp (-(z / 2)) ≠ 0 := by positivity
  have h2 : Real.exp (z / 2) + Real.exp (-(z / 2)) ≠ 0 := by positivity
  field_simp
  linear_combination (-(2 : ℝ) * Real.exp (-(z / 2))) * e2

namespace TanhKernel

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-- The factor `s_ℓ`: `1` on the output layer, `1/2` otherwise. -/
noncomputable def sc (v : LayeredVertex d) : ℝ := if v.1.val = h then 1 else 1 / 2

/-- `δ_ℓ`: `0` for `ℓ ≤ 1`, `1/2` for `ℓ ≥ 2`. -/
noncomputable def dl (v : LayeredVertex d) : ℝ := if v.1.val ≤ 1 then 0 else 1 / 2

/-- The weights of `sigToTanh θ`. -/
noncomputable def sigW (θ : (layered d wb).Param) (a v : LayeredVertex d) : ℝ :=
  sc v * (1 - dl v) * Graph.weight θ a v

/-- The biases of `sigToTanh θ`. -/
noncomputable def sigB (θ : (layered d wb).Param) (v : LayeredVertex d) : ℝ :=
  sc v * (Graph.bias θ v + dl v * ∑ a, Graph.weight θ a v)

/-- The map `θ ↦ θ̃` of the proof of `app-s-cor:tanh`, as a function. -/
noncomputable def sigToTanhFun (θ : (layered d wb).Param) : (layered d True).Param :=
  Graph.paramOf (sigW θ) (sigB θ)

/-- The map `θ ↦ θ̃` of the proof of `app-s-cor:tanh`, continuous linear. -/
noncomputable def sigToTanh : (layered d wb).Param →L[ℝ] (layered d True).Param :=
  LinearMap.toContinuousLinearMap
    { toFun := sigToTanhFun
      map_add' := fun θ ξ => by
        unfold sigToTanhFun
        rw [← Graph.paramOf_add]
        congr 1
        · funext a v; simp only [sigW, Graph.weight_add]; ring
        · funext v; simp only [sigB, Graph.bias_add, Graph.weight_add, Finset.sum_add_distrib]
          ring
      map_smul' := fun c θ => by
        unfold sigToTanhFun
        simp only [RingHom.id_apply]
        rw [← Graph.paramOf_smul]
        congr 1
        · funext a v; simp only [sigW, Graph.weight_smul]; ring
        · funext v; simp only [sigB, Graph.bias_smul, Graph.weight_smul, ← Finset.mul_sum]
          ring }

theorem sigToTanh_apply (θ : (layered d wb).Param) : sigToTanh θ = sigToTanhFun θ := rfl

theorem sc_ne (v : LayeredVertex d) : sc v ≠ 0 := by unfold sc; split_ifs <;> norm_num

theorem one_sub_dl_ne (v : LayeredVertex d) : 1 - dl v ≠ 0 := by
  unfold dl; split_ifs <;> norm_num

theorem weight_sigToTanh (θ : (layered d wb).Param) (a v : LayeredVertex d) :
    Graph.weight (sigToTanh θ) a v = sigW θ a v := by
  rw [sigToTanh_apply, sigToTanhFun, Graph.weight_paramOf]
  split_ifs with hadj
  · rfl
  · rw [sigW, Graph.weight_of_not_adj θ hadj, mul_zero]

theorem eq_zero_of_sigToTanh (θ : (layered d wb).Param) (hθ : sigToTanh θ = 0) : θ = 0 := by
  have hw : ∀ a v, Graph.weight θ a v = 0 := by
    intro a v
    have := weight_sigToTanh θ a v
    rw [show sigToTanh θ = 0 from hθ, Graph.weight_zero, sigW] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (mul_ne_zero (sc_ne v) (one_sub_dl_ne v))
  refine Graph.ext_weight_bias (fun a v => by rw [hw, Graph.weight_zero]) (fun v => ?_)
  rw [Graph.bias_zero]
  by_cases hb : (layered d wb).biased v
  · have := congrArg (fun p => Graph.bias p v) (show sigToTanh θ = 0 from hθ)
    simp only [sigToTanh_apply, sigToTanhFun, Graph.bias_paramOf, Graph.bias_zero] at this
    rw [if_pos (show (layered d True).biased v from ⟨trivial, hb.2⟩), sigB] at this
    simp only [hw, Finset.sum_const_zero, mul_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (sc_ne v)
  · exact Graph.bias_of_not_biased θ hb

theorem sigToTanh_injective : Function.Injective (sigToTanh (d := d) (wb := wb)) := by
  intro θ ξ e
  have := eq_zero_of_sigToTanh (θ - ξ) (by rw [map_sub, e, sub_self])
  exact sub_eq_zero.mp this

/-- **The pre-activations of the `tanh` network at `sigToTanh θ`**: `ũ^ℓ = s_ℓ u^ℓ` for
`ℓ ≥ 1`, where `u^ℓ` are those of the sigmoid network at `θ`. -/
theorem pre_sigToTanh (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (v : LayeredVertex d) (hv : 0 < v.1.val) :
    (layered d True).pre Real.tanh (sigToTanh θ) x v
      = sc v * (layered d wb).pre Real.sigmoid θ x v := by
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    have hbv : (layered d True).biased v :=
      ⟨trivial, ⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega⟩
    have hterm : ∀ a, Graph.weight (sigToTanh θ) a v * (layered d True).act Real.tanh (sigToTanh θ) x a
        = sc v * (Graph.weight θ a v * (layered d wb).act Real.sigmoid θ x a)
          - sc v * dl v * Graph.weight θ a v := by
      intro a
      rw [weight_sigToTanh, sigW]
      by_cases hadj : (layered d wb).adj a v
      · have hav : a.1.val + 1 = v.1.val := hadj
        by_cases h1 : v.1.val ≤ 1
        · have hin : (layered d wb).IsInput a := (layered.isInput_iff hd a).mpr (by omega)
          have hx : (layered d True).act Real.tanh (sigToTanh θ) x a
              = (layered d wb).act Real.sigmoid θ x a :=
            (Graph.act_of_isInput (G := layered d True) Real.tanh _ x hin).trans
              (Graph.act_of_isInput Real.sigmoid θ x hin).symm
          rw [hx]
          simp only [dl, h1, ↓reduceIte]
          ring
        · have hin : ¬ (layered d wb).IsInput a := fun hin =>
            (by have := (layered.isInput_iff hd a).mp hin; omega)
          rw [Graph.act_of_not_isInput Real.sigmoid θ x hin,
            Graph.act_of_not_isInput (G := layered d True) Real.tanh _ x hin,
            ih a hadj (by omega), sigmoid_eq_tanh]
          have hsa : sc a = 1 / 2 := by
            unfold sc; rw [ite_eq_right_iff.mpr (fun h' => by have := v.1.isLt; omega)]
          simp only [dl, h1, ↓reduceIte, hsa]
          ring_nf
      · rw [Graph.weight_of_not_adj θ hadj]; ring
    refine (Graph.pre_eq (G := layered d True) Real.tanh (sigToTanh θ) x v).trans ?_
    rw [Graph.pre_eq Real.sigmoid θ x v, Finset.sum_congr rfl fun a _ => hterm a,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sigToTanh_apply,
      sigToTanhFun, Graph.bias_paramOf, ite_cond_eq_true _ _ (eq_true hbv), sigB]
    ring

/-- **The outputs agree**: `f^{tanh}_{sigToTanh θ} = f^{ς}_θ`. -/
theorem out_sigToTanh (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) (θ : (layered d wb).Param)
    (x : (layered d wb).Input → ℝ) (o : (layered d wb).Output) :
    (layered d wb).pre Real.sigmoid θ x o = (layered d True).pre Real.tanh (sigToTanh θ) x o := by
  have ho : (o : LayeredVertex d).1.val = h := (layered.isOutput_iff hd hh _).mp o.2
  rw [pre_sigToTanh hd θ x _ (by omega)]
  simp [sc, ho]

/-- **Lemma `app-s-lem:sub` (b) for the sigmoid**: if the `tanh` network with biases has
`N(sigToTanh θ) = 0`, then the sigmoid network (with or without biases) has `N(θ) = 0`. -/
theorem kernel_sigmoid_eq_bot (hd : ∀ ℓ, 0 < d ℓ) (hh : 0 < h) {θ : (layered d wb).Param}
    (h0 : ((layered d True).family Real.tanh ∅).kernel (sigToTanh θ) = ⊥) :
    ((layered d wb).family Real.sigmoid ∅).kernel θ = ⊥ :=
  layered.kernel_eq_bot_of_reparam (fun z => (Dilation.analyticOnNhd_tanh z (mem_univ z)).differentiableAt) sigToTanh
    sigToTanh_injective (out_sigToTanh hd hh) h0

end TanhKernel

end ConservationLaws
