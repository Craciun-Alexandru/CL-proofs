/-
**Remark `app-rem:two-count` (2)** (sections/appendix/g-other.tex): in case (b) of Theorem
`app-thm:two-count` the assumption `d_0 ≥ 2` cannot be dropped. For `d_0 = 1` the function
`f_θ` is determined by two vectors in `ℝ^n`, the coefficients of `max(x, 0)^r` and of
`max(-x, 0)^r`, so the kernel has dimension at least `m(n + 1) - 2n`, which is larger than `m`
for `m ≥ 3`.

The argument only uses that `σ` is positively homogeneous of a degree `r ≠ 0`. For such `σ` and
the two-layer network `(d_0, m, n)` without biases, `f_θ(c x) = c^r f_θ(x)` for `c > 0`, so every
vector `∇_θ f^o_θ(x)` is a multiple of `∇_θ f^o_θ(e)` or of `∇_θ f^o_θ(-e)` when `d_0 = 1`
(`e = 1`). These are `2n` vectors, and `N(θ)` contains their orthogonal complement.

* `Kinks.pre_two_smul`: `f_θ(c x) = c^r f_θ(x)` for `c > 0`, any `d_0`.
* `Kinks.finrank_param_le_oneInput`: `D ≤ dim N(θ) + 2n` at every `θ`, for `d_0 = 1`.
* `Kinks.oneInput_count`: `m(n + 1) ≤ dim N(θ) + 2n`, and `m < dim N(θ)` if `m ≥ 3`.
* `Kinks.oneInput_kernel_ne_zetaSpan`: for `σ = c_± |z|^r` and `m ≥ 3`,
  `N(θ) ≠ span{ζ_1(θ), …, ζ_m(θ)}` at every `θ`.
-/
import ConservationLaws.TwoLayer.Resonant
import ConservationLaws.BottleneckLayered
import ConservationLaws.ForMathlib.PosHomogeneous

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Kinks

open scoped Classical Gradient RealInnerProductSpace
open Finset Module TwoLayer

variable {d : Fin 3 → ℕ}

/-- `∇ (c • g) = c • ∇ g` for real `c`, without differentiability. -/
theorem gradient_const_smul' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (g : E → ℝ) (θ : E) : ∇ (c • g) θ = c • ∇ g θ := by
  by_cases hc : c = 0
  · subst hc
    have : (0 : ℝ) • g = fun _ => (0 : ℝ) := funext fun _ => by simp
    rw [this, zero_smul]
    simp [gradient]
  · have := invertibleOfNonzero hc
    simp [gradient, fderiv_const_smul_of_invertible]

theorem lin_smul {I : Type*} [Fintype I] (W : I → ℝ) (c : ℝ) (x : I → ℝ) :
    lin W (c • x) = c * lin W x := by
  simp [lin_apply, Finset.mul_sum]

/-- The output `o` of the two-layer network without biases:
`f^o_θ(x) = ∑_k a_{k,o} σ(⟨w_k, x⟩)`. -/
theorem pre_two (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (o : Fin (d 2)) :
    (layered d False).pre σ θ x ⟨2, o⟩
      = ∑ k : Fin (d 1), Graph.weight θ ⟨1, k⟩ ⟨2, o⟩ *
          σ (lin (fun i : (layered d False).Input => Graph.weight θ i.1 ⟨1, k⟩) x) := by
  rw [Graph.pre_eq_sum_ite, sum_hidden_out o
    (fun a => Graph.weight θ a ⟨2, o⟩ * (layered d False).act σ θ x a),
    Graph.bias_of_not_biased θ (fun h => h.1), add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered d False).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [Graph.act_of_not_isInput σ θ x hnin, pre_one hd,
    Graph.bias_of_not_biased θ (fun h => h.1), add_zero]

/-- **Homogeneity in the input**: `f_θ(c x) = c^r f_θ(x)` for `c > 0`, if `σ` is positively
homogeneous of degree `r` and there are no biases. -/
theorem pre_two_smul (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {r : ℝ} (hhom : IsPosHomogeneous σ r)
    (θ : (layered d False).Param) (x : (layered d False).Input → ℝ) {c : ℝ} (hc : 0 < c)
    (o : Fin (d 2)) :
    (layered d False).pre σ θ (c • x) ⟨2, o⟩ = c ^ r * (layered d False).pre σ θ x ⟨2, o⟩ := by
  rw [pre_two hd, pre_two hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lin_smul, hhom c hc]
  ring

theorem isOutput_two (hd : ∀ ℓ, 0 < d ℓ) (o : Fin (d 2)) :
    (layered d False).IsOutput ⟨2, o⟩ :=
  (layered.isOutput_iff hd (by norm_num) _).mpr rfl

/-- The output `o` as an element of `Output`. -/
def outO (hd : ∀ ℓ, 0 < d ℓ) (o : Fin (d 2)) : (layered d False).Output :=
  ⟨⟨2, o⟩, isOutput_two hd o⟩

theorem field_smul (hd : ∀ ℓ, 0 < d ℓ) {σ : ℝ → ℝ} {r : ℝ} (hhom : IsPosHomogeneous σ r)
    (K : Set ℝ) (θ : (layered d False).Param) (x : (layered d False).Input → ℝ) {c : ℝ}
    (hc : 0 < c) (o : Fin (d 2)) :
    ((layered d False).family σ K).field θ (c • x) (outO hd o)
      = c ^ r • ((layered d False).family σ K).field θ x (outO hd o) := by
  have e : (fun θ' : (layered d False).Param => (layered d False).pre σ θ' (c • x) ⟨2, o⟩)
      = c ^ r • fun θ' => (layered d False).pre σ θ' x ⟨2, o⟩ :=
    funext fun θ' => by rw [pre_two_smul hd hhom θ' x hc o]; rfl
  show ∇ (fun θ' : (layered d False).Param => (layered d False).pre σ θ' (c • x) ⟨2, o⟩) θ = _
  rw [e, gradient_const_smul']
  rfl

theorem two_rpow_ne_one {r : ℝ} (hr : r ≠ 0) : (2 : ℝ) ^ r ≠ 1 := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h).ne
  · exact (Real.one_lt_rpow (by norm_num) h).ne'

/-- Every output of the two-layer network is some `outO hd o`. -/
theorem output_eq (hd : ∀ ℓ, 0 < d ℓ) (o : (layered d False).Output) :
    ∃ o' : Fin (d 2), o = outO hd o' := by
  obtain ⟨⟨ℓ, o'⟩, ho⟩ := o
  have h2 := (layered.isOutput_iff hd (by norm_num) _).mp ho
  have hℓ : ℓ = 2 := Fin.ext h2
  subst hℓ
  exact ⟨o', rfl⟩

/-- **Remark `app-rem:two-count` (2), dimension bound.** For the two-layer network `(1, m, n)`
without biases and a positively homogeneous `σ` of degree `r ≠ 0` (any kink set `K`), the
gradients `∇_θ f^o_θ(x)` lie in the span of the `2n` vectors `∇_θ f^o_θ(±1)`. Hence
`D ≤ dim N(θ) + 2n` at every parameter `θ`. -/
theorem finrank_param_le_oneInput (hd : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) {σ : ℝ → ℝ} {r : ℝ}
    (hhom : IsPosHomogeneous σ r) (hr : r ≠ 0) (K : Set ℝ) (θ : (layered d False).Param) :
    finrank ℝ (layered d False).Param
      ≤ finrank ℝ (((layered d False).family σ K).kernel θ) + 2 * d 2 := by
  set F := (layered d False).family σ K with hF
  let i0 : (layered d False).Input := inp hd ⟨0, by omega⟩
  have hsub : ∀ i : (layered d False).Input, i = i0 := by
    rintro ⟨⟨ℓ, j⟩, hi⟩
    have hℓ : ℓ = 0 := Fin.ext ((layered.isInput_iff hd _).mp hi)
    subst hℓ
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega)
    subst hj
    rfl
  let e : Bool → (layered d False).Input → ℝ := fun b _ => if b then 1 else -1
  let g : Bool × Fin (d 2) → (layered d False).Param := fun p => F.field θ (e p.1) (outO hd p.2)
  set W := Submodule.span ℝ (Set.range g) with hW
  have hmem : ∀ x o, F.field θ x o ∈ W := by
    intro x o
    obtain ⟨o', rfl⟩ := output_eq hd o
    have hx : ∀ c : ℝ, ∀ b : Bool, (∀ i, x i = c * e b i) → x = c • e b := fun c b h =>
      funext fun i => by rw [h i]; rfl
    rcases lt_trichotomy (x i0) 0 with hneg | hzero | hpos
    · have h := hx (-x i0) false fun i => by rw [hsub i]; simp [e]
      rw [h, field_smul hd hhom K θ _ (by linarith) o']
      exact W.smul_mem _ (Submodule.subset_span ⟨(false, o'), rfl⟩)
    · have hx0 : x = (2 : ℝ) • x := funext fun i => by
        rw [hsub i]; simp [hzero]
      have h2 := field_smul hd hhom K θ x (c := 2) (by norm_num) o'
      rw [← hx0] at h2
      have : F.field θ x (outO hd o') = 0 := by
        have h3 : ((2 : ℝ) ^ r - 1) • F.field θ x (outO hd o') = 0 := by
          rw [sub_smul, one_smul, ← h2, sub_self]
        exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr (two_rpow_ne_one hr))
      rw [this]
      exact W.zero_mem
    · have h := hx (x i0) true fun i => by rw [hsub i]; simp [e]
      rw [h, field_smul hd hhom K θ _ hpos o']
      exact W.smul_mem _ (Submodule.subset_span ⟨(true, o'), rfl⟩)
  have hle : Wᗮ ≤ F.kernel θ := by
    intro ξ hξ
    rw [Family.mem_kernel_iff]
    intro x _ o
    exact (Submodule.mem_orthogonal' W ξ).mp hξ _ (hmem x o)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_finrank_orthogonal W
  have h3 : finrank ℝ W ≤ 2 * d 2 := by
    refine (finrank_range_le_card g).trans ?_
    simp [Fintype.card_prod]
  omega

/-- **Remark `app-rem:two-count` (2).** For the two-layer network `(1, m, n)` without biases and a
positively homogeneous `σ` of degree `r ≠ 0` (for instance `c_± |z|^r`), at every `θ` the kernel
has dimension at least `m(n + 1) - 2n`, and this is larger than `m` if `m ≥ 3`. -/
theorem oneInput_count (hd : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) {σ : ℝ → ℝ} {r : ℝ}
    (hhom : IsPosHomogeneous σ r) (hr : r ≠ 0) (K : Set ℝ) (θ : (layered d False).Param) :
    d 1 * (d 2 + 1) ≤ finrank ℝ (((layered d False).family σ K).kernel θ) + 2 * d 2 ∧
      (3 ≤ d 1 → d 1 < finrank ℝ (((layered d False).family σ K).kernel θ)) := by
  have h := finrank_param_le_oneInput hd h0 hhom hr K θ
  rw [layered.finrank_param, Fin.sum_univ_two] at h
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    h0, one_mul] at h
  have h2 := hd 2
  refine ⟨by nlinarith, fun hm => ?_⟩
  nlinarith

/-- `c_± |z|^r` is positively homogeneous of degree `r`. -/
theorem isPosHomogeneous_powerAbout (cp cm r : ℝ) : IsPosHomogeneous (powerAbout cp cm 0 r) r := by
  intro t ht z
  rcases le_or_gt 0 z with hz | hz
  · rw [powerAbout_of_le (mul_nonneg ht.le hz), powerAbout_of_le hz, sub_zero, sub_zero,
      Real.mul_rpow ht.le hz]
    ring
  · rw [powerAbout_of_lt (mul_neg_of_pos_of_neg ht hz), powerAbout_of_lt hz, zero_sub, zero_sub,
      show -(t * z) = t * -z by ring, Real.mul_rpow ht.le (by linarith)]
    ring

/-- The span of the generators has dimension at most `m`. -/
theorem finrank_zetaSpan_le {wb : Prop} (hd : ∀ ℓ, 0 < d ℓ) (p q r : ℝ)
    (θ : (layered d wb).Param) : finrank ℝ (layered.zetaSpan p q r θ) ≤ d 1 := by
  have hsub : {ξ | ∃ v, (layered d wb).IsHidden v ∧ ξ = Graph.zeta p q r v θ}
      ⊆ Set.range fun k : Fin (d 1) => Graph.zeta p q r (⟨1, k⟩ : LayeredVertex d) θ := by
    rintro ξ ⟨⟨ℓ, k⟩, hv, rfl⟩
    have h1 := (layered.isHidden_iff hd _).mp hv
    have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
    subst hℓ
    exact ⟨k, rfl⟩
  calc finrank ℝ (layered.zetaSpan p q r θ)
      ≤ finrank ℝ (Submodule.span ℝ (Set.range fun k : Fin (d 1) =>
          Graph.zeta p q r (⟨1, k⟩ : LayeredVertex d) θ)) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
    _ ≤ d 1 := (finrank_range_le_card _).trans (by simp)

/-- **Remark `app-rem:two-count` (2), conclusion.** For `σ = c_± |z|^r` (`r > 0`), the
network `(1, m, n)` without biases and `m ≥ 3`, `N(θ)` is not the span of the generators
`ζ_1(θ), …, ζ_m(θ)` at any parameter `θ`: case (b) of Theorem `app-thm:two-count` fails for
`d_0 = 1`. -/
theorem oneInput_kernel_ne_zetaSpan (hd : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) (hm : 3 ≤ d 1)
    (cp cm : ℝ) {r : ℝ} (hr : 0 < r) (θ : (layered d False).Param) :
    ((layered d False).family (powerAbout cp cm 0 r) {0}).kernel θ
      ≠ layered.zetaSpan 1 0 r θ := by
  intro h
  have h1 := (oneInput_count hd h0 (isPosHomogeneous_powerAbout cp cm r) hr.ne' {0} θ).2 hm
  rw [h] at h1
  have := finrank_zetaSpan_le hd 1 0 r θ
  omega

end Kinks

end ConservationLaws
