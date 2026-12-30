/-
**Theorem `app-s-thm:deep` (i), kernel part, for an activation with a regular tail**
(sections/appendix/c-no-laws.tex, Subsubsection "Proof of Theorem `app-s-thm:deep`").

* `kernel_eq_bot_of_rayHyp`: if `θ` satisfies the conditions `RayHyp` along every input ray
  (with the same `c_v`), then `N(θ) = 0` for the network with biases.
* `exists_rayParam`: such a parameter exists, with zero biases: the weights
  `W_1[k, i] = c_{1,k}` and `W_ℓ[k, j] = c_{ℓ,k} / (A d_{ℓ-1} c_{ℓ-1,j})` for `ℓ ≥ 2`, with
  positive `c_v` whose `p`-th powers are independent over `ℚ`.
* `deepKernelAt_of_tailHyp`: hence `TanhKernel.DeepKernelAt σ` for every `σ` with a regular tail.
-/
import ConservationLaws.DeepKernel.StepVar

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace DeepKernel

open Filter Finset Real Asymptotics Asymptotics.ExpScales

open scoped Classical

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

local notation "𝓖" => layered d True

theorem weight_zero_param {wb : Prop} (a v : LayeredVertex d) :
    Graph.weight (0 : (layered d wb).Param) a v = 0 := by
  unfold Graph.weight; split_ifs <;> rfl

theorem bias_zero_param {wb : Prop} (v : LayeredVertex d) :
    Graph.bias (0 : (layered d wb).Param) v = 0 := by
  unfold Graph.bias; split_ifs <;> rfl

/-- **The kernel vanishes at a parameter satisfying the ray conditions for every input.** -/
theorem kernel_eq_bot_of_rayHyp (hd : ∀ ℓ, 0 < d ℓ) (hh : 1 ≤ h) {σ : ℝ → ℝ}
    {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ} (hσ : TailHyp σ A B κ p a b) {θ : (𝓖).Param}
    {c : LayeredVertex d → ℝ} (hR : ∀ i₀, RayHyp A p θ i₀ c) :
    ((𝓖).family σ ∅).kernel θ = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  -- the variations of the outputs vanish
  have hout : ∀ (x : (𝓖).Input → ℝ) (v : LayeredVertex d), v.1.val = h →
      (𝓖).dpre σ θ x ξ v = 0 := fun x v hv =>
    (Family.mem_kernel_iff_fderiv _).mp hξ x (by show x ∈ (𝓖).admissible σ ∅ θ; rw [layered.admissible_empty]; trivial)
      ⟨v, (layered.isOutput_iff hd (by omega) v).mpr hv⟩
  have hZ : ∀ i₀, ZeroUpTo ξ i₀ h := fun i₀ =>
    (step_var hd hσ (hR i₀) ξ h hh le_rfl).2 fun v hv =>
      ⟨0, hasExp_zero.congr (Eventually.of_forall fun t => hout _ v hv),
        fun n => by simp⟩
  refine Graph.ext_weight_bias (fun u v => ?_) (fun v => ?_)
  · rw [weight_zero_param]
    by_cases hadj : (𝓖).adj u v
    · have hadj' : u.1.val + 1 = v.1.val := hadj
      obtain ⟨L, i⟩ := u
      by_cases hL : L.val = 0
      · obtain rfl : L = 0 := Fin.ext hL
        exact ((hZ i) v (by omega) (by omega)).2.1 (by simp at hadj'; omega)
      · exact ((hZ ⟨0, hd 0⟩) v (by omega) (by omega)).2.2 L i hadj' (by omega)
    · exact Graph.weight_of_not_adj ξ hadj
  · rw [bias_zero_param]
    by_cases hv : v.1.val = 0
    · exact Graph.bias_of_not_biased ξ fun hb => by obtain ⟨-, u, hu⟩ := hb; omega
    · exact ((hZ ⟨0, hd 0⟩) v (by omega) (by omega)).1

/-- The weights of the proof: `W_1[k, i] = c_{1,k}`, `W_ℓ[k, j] = c_{ℓ,k} / (A d_{ℓ-1} c_{ℓ-1,j})`
for `ℓ ≥ 2`. -/
noncomputable def rayWeight (A : ℝ) (c : LayeredVertex d → ℝ) (u v : LayeredVertex d) : ℝ :=
  if u.1.val = 0 then c v else c v / (A * d u.1 * c u)

/-- The parameter `(W, 0)` without biases. -/
noncomputable def rayParam (A : ℝ) (c : LayeredVertex d → ℝ) : (layered d False).Param :=
  Graph.paramOf (rayWeight A c) fun _ => 0

theorem weight_toBiased_rayParam (A : ℝ) (c : LayeredVertex d → ℝ) {u v : LayeredVertex d}
    (huv : u.1.val + 1 = v.1.val) :
    Graph.weight (layered.toBiased (rayParam A c)) u v = rayWeight A c u v := by
  rw [layered.toBiased_apply, layered.weight_toBiasedFun, rayParam, Graph.weight_paramOf,
    if_pos (show (layered d False).adj u v from huv)]

/-- **The ray conditions hold at `(W, 0)`** for every input `i₀`. -/
theorem rayHyp_rayParam (hd : ∀ ℓ, 0 < d ℓ) {A : ℝ} (hA : A ≠ 0) {p : ℕ}
    {c : LayeredVertex d → ℝ} (hc : ∀ v, 0 < c v) (hind : LinearIndependent ℚ fun v => c v ^ p)
    (i₀ : Fin (d 0)) : RayHyp A p (layered.toBiased (rayParam A c)) i₀ c where
  pos := hc
  indep := hind
  w1 v hv := by
    rw [weight_toBiased_rayParam A c (by simp [hv]), rayWeight,
      if_pos (show (inV (d := d) i₀).1.val = 0 from rfl)]
  wl ℓ' ℓ hℓ hℓ' k := by
    have hne : ℓ'.val ≠ 0 := by omega
    have hdℓ : (d ℓ' : ℝ) ≠ 0 := by exact_mod_cast (hd ℓ').ne'
    simp_rw [weight_toBiased_rayParam A c (u := ⟨ℓ', _⟩) (v := ⟨ℓ, k⟩) hℓ, rayWeight,
      if_neg hne]
    have : ∀ j : Fin (d ℓ'), c ⟨ℓ, k⟩ / (A * d ℓ' * c ⟨ℓ', j⟩) * (A * c ⟨ℓ', j⟩)
        = c ⟨ℓ, k⟩ / d ℓ' := fun j => by
      have := (hc ⟨ℓ', j⟩).ne'
      field_simp
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  wne ℓ' ℓ hℓ hℓ' j k := by
    have hne : ℓ'.val ≠ 0 := by omega
    have hdℓ : (d ℓ' : ℝ) ≠ 0 := by exact_mod_cast (hd ℓ').ne'
    rw [weight_toBiased_rayParam A c hℓ, rayWeight, if_neg hne]
    exact div_ne_zero (hc _).ne' (mul_ne_zero (mul_ne_zero hA hdℓ) (hc _).ne')

/-- Positive numbers `c_v` whose `p`-th powers (`p = 1, 2`) are independent over `ℚ`. -/
theorem exists_c {ι : Type*} [Fintype ι] {p : ℕ} (hp : p = 1 ∨ p = 2) :
    ∃ c : ι → ℝ, (∀ v, 0 < c v) ∧ LinearIndependent ℚ fun v => c v ^ p := by
  obtain ⟨y, hy, hind⟩ := exists_pos_linearIndependent_rat (Fintype.card ι)
  have hind' : LinearIndependent ℚ fun v => y (Fintype.equivFin ι v) :=
    hind.comp _ (Fintype.equivFin ι).injective
  rcases hp with rfl | rfl
  · exact ⟨fun v => y (Fintype.equivFin ι v), fun v => hy _, by simpa using hind'⟩
  · refine ⟨fun v => Real.sqrt (y (Fintype.equivFin ι v)), fun v => Real.sqrt_pos.2 (hy _), ?_⟩
    simpa [Real.sq_sqrt (hy _).le] using hind'

/-- **Theorem `app-s-thm:deep` (i), kernel part.** For an activation with a regular tail and any
architecture with `h ≥ 1` hidden-to-output steps, the network with biases has `N((W, 0)) = 0` at
the parameter `rayParam`. -/
theorem kernel_rayParam_eq_bot (hd : ∀ ℓ, 0 < d ℓ) (hh : 1 ≤ h) {σ : ℝ → ℝ}
    {A B κ : ℝ} {p : ℕ} {a b : ℕ → ℝ → ℝ} (hσ : TailHyp σ A B κ p a b) :
    ∃ c : LayeredVertex d → ℝ,
      ((𝓖).family σ ∅).kernel (layered.toBiased (rayParam A c)) = ⊥ := by
  obtain ⟨c, hc, hind⟩ := exists_c (ι := LayeredVertex d) hσ.p_mem
  exact ⟨c, kernel_eq_bot_of_rayHyp hd hh hσ (rayHyp_rayParam hd hσ.A_ne hc hind)⟩

/-- **`DeepKernelAt σ` for every activation with a regular tail** (Theorem `app-s-thm:deep` (i),
in the form used for `app-thm:known` (2)). -/
theorem deepKernelAt_of_hasRegularTail {σ : ℝ → ℝ} (hσ : HasRegularTail σ) :
    TanhKernel.DeepKernelAt σ := by
  intro h d hh hd
  obtain ⟨A, B, κ, p, a, b, hT⟩ := hσ
  obtain ⟨c, hc⟩ := kernel_rayParam_eq_bot hd (by omega) hT
  exact ⟨rayParam A c, hc⟩

end DeepKernel

end ConservationLaws
