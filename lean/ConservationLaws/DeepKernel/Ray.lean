/-
**Proof of Theorem `app-s-thm:deep`: the network along a ray** (sections/appendix/c-no-laws.tex,
"The set `𝒪` and the ray", Steps 1 and 2).

For a layered network with biases, a parameter `θ`, and the ray `x(t) = t e_{i₀}` (the `i₀`-th
input), with prescribed positive numbers `c_v` such that `C^1_k = W_1[k, i₀] = c_{1,k}` and
`C^{ℓ+1} = A W_{ℓ+1} C^ℓ` (`C^ℓ_k = c_{ℓ,k}`):
* `pre_affine`: the network with the affine activation `z ↦ A z + B` has the pre-activations
  `c_v t + D_v` (`D_v` its value at `t = 0`), the paper's `C^ℓ t + D^ℓ`;
* `mkScales`: the exponential scales `E_v(t) = exp(-κ (c_v t + D_v)^p)`, with rates `κ c_v^p`
  (injective weights if the `c_v^p` are independent over `ℚ`);
* `pre_layer_one`, `dpre_layer_one`, `dpre_layer`: the first layer and the variation formula
  `app-s-eq:var` along the ray.
-/
import ConservationLaws.DeepKernel.Step
import ConservationLaws.ForMathlib.RealRatIndep
import ConservationLaws.TwoLayer.Network
import ConservationLaws.TanhKernel.Deep
import ConservationLaws.ExpKernel.Tower

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Real Asymptotics Asymptotics.ExpScales

/-! ### The scales -/

/-- `|κ (c t + D)^p - κ c^p t^p| ≤ K t^{p-1}` for `t ≥ 1`, `p ∈ {1, 2}`. -/
theorem abs_pow_affine_sub_le {p : ℕ} (hp : p = 1 ∨ p = 2) {κ c D : ℝ} (hκ : 0 < κ)
    (hc : 0 < c) {t : ℝ} (ht : 1 ≤ t) :
    |κ * (c * t + D) ^ p - κ * c ^ p * t ^ p|
      ≤ κ * (2 * c * |D| + D ^ 2 + |D|) * t ^ (p - 1) := by
  have hD := abs_nonneg D
  rcases hp with rfl | rfl
  · simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    have : κ * (c * t + D) - κ * c * t = κ * D := by ring
    rw [this, abs_mul, abs_of_pos hκ]
    have : 0 ≤ κ * (2 * c * |D| + D ^ 2) := by positivity
    nlinarith
  · simp only [show 2 - 1 = 1 from rfl, pow_one]
    have : κ * (c * t + D) ^ 2 - κ * c ^ 2 * t ^ 2 = κ * (2 * c * D * t + D ^ 2) := by ring
    rw [this, abs_mul, abs_of_pos hκ]
    have hX : |2 * c * D * t + D ^ 2| ≤ (2 * c * |D| + D ^ 2 + |D|) * t := by
      have h1 : |2 * c * D * t + D ^ 2| ≤ 2 * c * |D| * t + D ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        have : |2 * c * D * t| = 2 * c * |D| * t := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (by linarith : (0 : ℝ) < t)]
          norm_num
        rw [this, abs_of_nonneg (sq_nonneg D)]
      have h2 : D ^ 2 ≤ D ^ 2 * t := le_mul_of_one_le_right (sq_nonneg D) ht
      have h3 : 0 ≤ |D| * t := by positivity
      nlinarith
    calc κ * |2 * c * D * t + D ^ 2| ≤ κ * ((2 * c * |D| + D ^ 2 + |D|) * t) :=
          mul_le_mul_of_nonneg_left hX hκ.le
      _ = κ * (2 * c * |D| + D ^ 2 + |D|) * t := by ring

/-- **The scales of the proof**: `E_v(t) = 𝔢(c_v t + D_v) = exp(-κ (c_v t + D_v)^p)`, with the
rates `λ_v = κ c_v^p`; the weights are injective since the `c_v^p` are independent over `ℚ`
(condition `app-s-eq:G`). -/
noncomputable def mkScales {ι : Type*} [Fintype ι] {p : ℕ} (hp : p = 1 ∨ p = 2) {κ : ℝ}
    (hκ : 0 < κ) (c D : ι → ℝ) (hc : ∀ v, 0 < c v)
    (hind : LinearIndependent ℚ fun v => c v ^ p) : ExpScales ι where
  p := p
  one_le_p := by rcases hp with rfl | rfl <;> norm_num
  lam := fun v => κ * c v ^ p
  lam_pos := fun v => mul_pos hκ (pow_pos (hc v) p)
  inj := fun n m h => Real.sum_nat_mul_injective_of_linearIndependent hind hκ.ne' n m h
  E := fun v t => Real.exp (-κ * (c v * t + D v) ^ p)
  K := ∑ v, κ * (2 * c v * |D v| + D v ^ 2 + |D v|)
  E_bounds := fun v => by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1 := abs_pow_affine_sub_le hp hκ (hc v) (D := D v) ht
    have hK : κ * (2 * c v * |D v| + D v ^ 2 + |D v|) * t ^ (p - 1)
        ≤ (∑ v, κ * (2 * c v * |D v| + D v ^ 2 + |D v|)) * t ^ (p - 1) :=
      mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun v =>
        κ * (2 * c v * |D v| + D v ^ 2 + |D v|)) (fun w _ => by have := hc w; positivity)
        (Finset.mem_univ v)) (by positivity)
    have h2 := abs_le.mp (h1.trans hK)
    constructor <;> refine Real.exp_le_exp.mpr ?_ <;> nlinarith [h2.1, h2.2]

theorem mkScales_E {ι : Type*} [Fintype ι] {p : ℕ} (hp : p = 1 ∨ p = 2) {κ : ℝ}
    (hκ : 0 < κ) (c D : ι → ℝ) (hc : ∀ v, 0 < c v)
    (hind : LinearIndependent ℚ fun v => c v ^ p) (v : ι) :
    (mkScales hp hκ c D hc hind).E v = fun t => Real.exp (-κ * (c v * t + D v) ^ p) := rfl

theorem mkScales_p {ι : Type*} [Fintype ι] {p : ℕ} (hp : p = 1 ∨ p = 2) {κ : ℝ}
    (hκ : 0 < κ) (c D : ι → ℝ) (hc : ∀ v, 0 < c v)
    (hind : LinearIndependent ℚ fun v => c v ^ p) :
    (mkScales hp hκ c D hc hind).p = p := rfl

/-! ### The ray -/

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

local notation "𝓖" => layered d True

/-- The input vertex `⟨0, i⟩`. -/
abbrev inV (i : Fin (d 0)) : LayeredVertex d := ⟨0, i⟩

/-- **The ray** `x(t) = t e_{i₀}`. -/
noncomputable def ray (i₀ : Fin (d 0)) (t : ℝ) : (𝓖).Input → ℝ :=
  fun x => if x.1 = inV i₀ then t else 0

/-- The previous layer of a vertex of positive layer. -/
def prevLayer (v : LayeredVertex d) (hv : 0 < v.1.val) : Fin (h + 1) :=
  ⟨v.1.val - 1, by have := v.1.isLt; omega⟩

theorem prevLayer_succ (v : LayeredVertex d) (hv : 0 < v.1.val) :
    (prevLayer v hv).val + 1 = v.1.val := by simp [prevLayer]; omega

/-- The first layer: `u^1_k = W_1[k, i₀] t + b_{1,k}` along the ray. -/
theorem pre_layer_one (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (𝓖).Param) (i₀ : Fin (d 0)) (t : ℝ)
    (v : LayeredVertex d) (hv : v.1.val = 1) :
    (𝓖).pre σ θ (ray i₀ t) v = Graph.weight θ (inV i₀) v * t + Graph.bias θ v := by
  obtain ⟨ℓ, k⟩ := v
  have hℓ : (0 : Fin (h + 1)).val + 1 = ℓ.val := by simp at hv ⊢; omega
  rw [layered.pre_eq_layer σ θ (ray i₀ t) hℓ k]
  congr 1
  rw [Finset.sum_eq_single i₀]
  · rw [layered.act_layer_zero hd σ θ _ _ rfl]
    simp [ray, inV]
  · intro j _ hj
    rw [layered.act_layer_zero hd σ θ _ _ rfl]
    have : (⟨0, j⟩ : LayeredVertex d) ≠ inV i₀ := by
      intro e; exact hj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
    simp [ray, this]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- The variation of the first layer along the ray: `\dot u^1_k = \dot W_1[k, i₀] t + \dot b_{1,k}`. -/
theorem dpre_layer_one (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ ξ : (𝓖).Param) (i₀ : Fin (d 0))
    (t : ℝ) (v : LayeredVertex d) (hv : v.1.val = 1) :
    (𝓖).dpre σ θ (ray i₀ t) ξ v = Graph.weight ξ (inV i₀) v * t + Graph.bias ξ v := by
  rw [Graph.dpre_eq_of_parents_input σ θ (ray i₀ t) ξ v (fun a ha => by
    rw [layered.isInput_iff hd]; have : a.1.val + 1 = v.1.val := ha; omega)]
  congr 1
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (0 : Fin (h + 1))]
  · rw [Finset.sum_eq_single i₀]
    · have hadj : (𝓖).adj ⟨0, i₀⟩ v := by show (0 : ℕ) + 1 = v.1.val; omega
      rw [if_pos hadj, layered.act_layer_zero hd σ θ _ _ rfl]
      simp [ray, inV]
    · intro j _ hj
      have : (⟨0, j⟩ : LayeredVertex d) ≠ inV i₀ := by
        intro e; exact hj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
      split_ifs
      · rw [layered.act_layer_zero hd σ θ _ _ rfl]; simp [ray, this]
      · rfl
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · intro m _ hm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hadj
    have : m.val + 1 = v.1.val := hadj
    exact hm (Fin.ext (by simp only [Fin.val_zero]; omega))
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **The variation formula `app-s-eq:var`** for a layer `ℓ ≥ 2`:
`\dot u^ℓ_k = ∑_j [\dot W_ℓ[k, j] σ(u^{ℓ-1}_j) + W_ℓ[k, j] σ'(u^{ℓ-1}_j) \dot u^{ℓ-1}_j] + \dot b_{ℓ,k}`. -/
theorem dpre_layer (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (θ ξ : (𝓖).Param)
    (x : (𝓖).Input → ℝ) {ℓ' ℓ : Fin (h + 1)} (hℓ : ℓ'.val + 1 = ℓ.val) (hℓ' : 0 < ℓ'.val)
    (k : Fin (d ℓ)) :
    (𝓖).dpre σ θ x ξ ⟨ℓ, k⟩
      = ∑ j : Fin (d ℓ'), (Graph.weight ξ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * σ ((𝓖).pre σ θ x ⟨ℓ', j⟩)
          + Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * deriv σ ((𝓖).pre σ θ x ⟨ℓ', j⟩)
            * (𝓖).dpre σ θ x ξ ⟨ℓ', j⟩) + Graph.bias ξ ⟨ℓ, k⟩ := by
  rw [Graph.dpre_eq_of_admissible (K := ∅) (fun z _ => hσ z)
    (by rw [layered.admissible_empty]; exact Set.mem_univ _) _ ξ]
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single ℓ']
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hadj : (𝓖).adj ⟨ℓ', j⟩ ⟨ℓ, k⟩ := hℓ
    have hin : ¬ (𝓖).IsInput ⟨ℓ', j⟩ := by rw [layered.isInput_iff hd]; show ¬ ℓ'.val = 0; omega
    rw [if_pos hadj, if_neg hin, layered.act_layer_pos hd σ θ x _ hℓ']
    ring
  · intro m _ hm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    intro hadj
    have : m.val + 1 = ℓ.val := hadj
    exact hm (Fin.ext (by omega))
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- The forward recursion for a layer `ℓ ≥ 2` with activations: `u^ℓ_k = ∑_j W_ℓ[k,j] σ(u^{ℓ-1}_j) + b`. -/
theorem pre_layer (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (𝓖).Param) (x : (𝓖).Input → ℝ)
    {ℓ' ℓ : Fin (h + 1)} (hℓ : ℓ'.val + 1 = ℓ.val) (hℓ' : 0 < ℓ'.val) (k : Fin (d ℓ)) :
    (𝓖).pre σ θ x ⟨ℓ, k⟩
      = ∑ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * σ ((𝓖).pre σ θ x ⟨ℓ', j⟩)
        + Graph.bias θ ⟨ℓ, k⟩ := by
  rw [layered.pre_eq_layer σ θ x hℓ k]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [layered.act_layer_pos hd σ θ x _ hℓ']

/-- **The affine network** (`C^ℓ t + D^ℓ` of the paper): if `W_1[k, i₀] = c_{1,k}` and
`∑_j W_{ℓ+1}[k, j] A c_{ℓ,j} = c_{ℓ+1,k}`, then the network with activation `z ↦ A z + B` has the
pre-activations `c_v t + D_v` along the ray, `D_v` being their value at `t = 0`. -/
theorem pre_affine (hd : ∀ ℓ, 0 < d ℓ) (A B : ℝ) (θ : (𝓖).Param) (i₀ : Fin (d 0))
    (c : LayeredVertex d → ℝ) (hW1 : ∀ v : LayeredVertex d, v.1.val = 1 →
      Graph.weight θ (inV i₀) v = c v)
    (hWl : ∀ (ℓ' ℓ : Fin (h + 1)), ℓ'.val + 1 = ℓ.val → 0 < ℓ'.val → ∀ k : Fin (d ℓ),
      ∑ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (A * c ⟨ℓ', j⟩) = c ⟨ℓ, k⟩)
    (t : ℝ) : ∀ v : LayeredVertex d, 0 < v.1.val →
      (𝓖).pre (fun z => A * z + B) θ (ray i₀ t) v
        = c v * t + (𝓖).pre (fun z => A * z + B) θ (ray i₀ 0) v := by
  intro v
  induction v using (𝓖).acyclic.induction with
  | _ v ih =>
  intro hv
  obtain ⟨ℓ, k⟩ := v
  by_cases h1 : ℓ.val = 1
  · rw [pre_layer_one hd _ θ i₀ t _ h1, pre_layer_one hd _ θ i₀ 0 _ h1, hW1 _ h1]
    ring
  · have hv' : 0 < ℓ.val - 1 := by simp at hv; omega
    set ℓ' : Fin (h + 1) := ⟨ℓ.val - 1, by have := ℓ.isLt; omega⟩
    have hℓ : ℓ'.val + 1 = ℓ.val := by simp [ℓ']; omega
    rw [pre_layer hd _ θ _ hℓ hv' k, pre_layer hd _ θ _ hℓ hv' k, ← hWl ℓ' ℓ hℓ hv' k]
    beta_reduce
    have hsum : ∀ j : Fin (d ℓ'), Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩
        * (A * (𝓖).pre (fun z => A * z + B) θ (ray i₀ t) ⟨ℓ', j⟩ + B)
        = Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩ * (A * c ⟨ℓ', j⟩) * t + Graph.weight θ ⟨ℓ', j⟩ ⟨ℓ, k⟩
          * (A * (𝓖).pre (fun z => A * z + B) θ (ray i₀ 0) ⟨ℓ', j⟩ + B) := by
      intro j; rw [ih ⟨ℓ', j⟩ hℓ hv']; ring
    rw [Finset.sum_congr rfl fun j _ => hsum j, Finset.sum_add_distrib, Finset.sum_mul]
    ring

end DeepKernel

end ConservationLaws
