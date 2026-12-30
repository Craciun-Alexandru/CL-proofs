/-
**Two-layer networks without biases: the fields in coordinates, and Lemma `app-s-lem:split`**
(sections/appendix/c-no-laws.tex, subsection "Sums of homogeneous activations in two-layer
networks").

The network is `layered d False` with `d = (d_0, m, 1)`: `f_θ(x) = ∑_k a_k σ(w_k^T x)`, with
`a_k = weight θ ⟨1, k⟩ out` (`PolyRes.aw`) and `w_k^T x = PolyRes.wl θ k x`. The activation may
have a kink at `0`; the admissible inputs are those with all `w_k^T x ≠ 0` (kink set `{0}`).

* `PolyRes.inner_field_eq`: `⟨ξ, ∇_θ f_θ(x)⟩ = ∑_k [ξ_{a_k} σ(w_k^T x) + a_k σ'(w_k^T x) ξ_{w_k}^T x]`
  at an admissible input.
* `PolyRes.isLaw_split`: **Lemma `app-s-lem:split`**.
-/
import ConservationLaws.TwoCount.Generic
import ConservationLaws.TwoLayer.Kernel
import ConservationLaws.NetworkRegularity
import ConservationLaws.ForMathlib.PosHomogeneous
import ConservationLaws.ForMathlib.RpowIndep

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace PolyRes

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Set TwoLayer

variable {d : Fin 3 → ℕ}

/-- The outgoing weight `a_k` of the hidden neuron `k`. -/
noncomputable def aw (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d False).Param) (k : Fin (d 1)) : ℝ :=
  Graph.weight θ ⟨1, k⟩ (outV hd)

/-- The linear form `x ↦ w_k^T x` of the hidden neuron `k`. -/
noncomputable def wl (θ : (layered d False).Param) (k : Fin (d 1)) :
    Module.Dual ℝ ((layered d False).Input → ℝ) :=
  lin fun i : (layered d False).Input => Graph.weight θ i.1 ⟨1, k⟩

/-- The pairing `⟨ξ, ∇_θ f_θ(x)⟩` in coordinates:
`∑_k [ξ_{a_k} σ(w_k^T x) + a_k σ'(w_k^T x) ξ_{w_k}^T x]`. -/
noncomputable def T (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ ξ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) : ℝ :=
  ∑ k, (aw hd ξ k * σ (wl θ k x) + aw hd θ k * deriv σ (wl θ k x) * wl ξ k x)

theorem output_eq (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) (o : (layered d False).Output) :
    o.1 = outV hd := by
  obtain ⟨⟨ℓ, j⟩, ho⟩ := o
  have h2 := ((layered.isOutput_iff hd (by norm_num) _).mp ho)
  have hℓ : ℓ = 2 := Fin.ext (by simpa using h2)
  subst hℓ
  simp only [outV]
  congr
  ext
  have := j.isLt
  simp only
  omega

theorem pre_hidden (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) (k : Fin (d 1)) :
    (layered d False).pre σ θ x ⟨1, k⟩ = wl θ k x := by
  have hnb : ¬ (layered d False).biased ⟨1, k⟩ := fun h => h.1
  rw [pre_one hd, Graph.bias_of_not_biased _ hnb, add_zero]
  rfl

theorem hidden_eq (hd : ∀ ℓ, 0 < d ℓ) (v : LayeredVertex d) (hv : (layered d False).IsHidden v) :
    ∃ k : Fin (d 1), v = ⟨1, k⟩ := by
  obtain ⟨ℓ, k⟩ := v
  have h1 := (layered.isHidden_iff hd _).mp hv
  have hℓ : ℓ = 1 := Fin.ext (by simp at h1 ⊢; omega)
  subst hℓ
  exact ⟨k, rfl⟩

theorem isHidden_one (hd : ∀ ℓ, 0 < d ℓ) (k : Fin (d 1)) :
    (layered d False).IsHidden (⟨1, k⟩ : LayeredVertex d) :=
  (layered.isHidden_iff hd _).mpr ⟨by simp, by simp⟩

/-- The admissible inputs for the kink set `{0}`: all `w_k^T x ≠ 0`. -/
theorem mem_admissible_iff (hd : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d False).Param)
    (x : (layered d False).Input → ℝ) :
    x ∈ (layered d False).admissible σ {0} θ ↔ ∀ k, wl θ k x ≠ 0 := by
  constructor
  · intro hx k
    have := hx ⟨1, k⟩ (isHidden_one hd k)
    rwa [pre_hidden hd, Set.mem_singleton_iff] at this
  · intro hx v hv
    obtain ⟨k, rfl⟩ := hidden_eq hd v hv
    rw [pre_hidden hd, Set.mem_singleton_iff]
    exact hx k

/-- **The fields in coordinates.** At an admissible input,
`⟨ξ, ∇_θ f^o_θ(x)⟩ = ∑_k [ξ_{a_k} σ(w_k^T x) + a_k σ'(w_k^T x) ξ_{w_k}^T x]`. -/
theorem inner_field_eq (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ} {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {θ : (layered d False).Param}
    {x : (layered d False).Input → ℝ} (hx : x ∈ (layered d False).admissible σ K θ)
    (ξ : (layered d False).Param) (o : (layered d False).Output) :
    ⟪ξ, ((layered d False).family σ K).field θ x o⟫ = T hd σ θ ξ x := by
  have key : ⟪ξ, ((layered d False).family σ K).field θ x o⟫
      = (layered d False).dpre σ θ x ξ o.1 := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [key, output_eq hd hout o, Graph.dpre_eq_of_admissible hK hx, sum_hidden hd]
  have hnb : ¬ (layered d False).biased (outV hd) := fun h => h.1
  rw [Graph.bias_of_not_biased _ hnb, add_zero, T]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnin : ¬ (layered d False).IsInput ⟨1, k⟩ := fun h => by
    have := (layered.isInput_iff hd _).mp h; simp at this
  rw [if_neg hnin, Graph.act_of_not_isInput σ θ x hnin, pre_hidden hd]
  have hdp : (layered d False).dpre σ θ x ξ ⟨1, k⟩ = wl ξ k x := by
    have hnb' : ¬ (layered d False).biased ⟨1, k⟩ := fun h => h.1
    rw [dpre_one hd, Graph.bias_of_not_biased _ hnb', add_zero]
    rfl
  rw [hdp, aw, aw]
  ring

theorem wl_smul (θ : (layered d False).Param) (k : Fin (d 1)) (t : ℝ)
    (x : (layered d False).Input → ℝ) : wl θ k (t • x) = t * wl θ k x := by
  rw [map_smul, smul_eq_mul]

/-- `w_k ≠ 0` (some coordinate is nonzero) means that the linear form `w_k^T x` is nonzero. -/
theorem wl_ne_zero (hd : ∀ ℓ, 0 < d ℓ) {θ : (layered d False).Param} {k : Fin (d 1)}
    (hw : ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) : wl θ k ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := hw
  have := LinearMap.congr_fun h (Pi.single (inp hd i) 1)
  simp only [wl, lin_single, LinearMap.zero_apply] at this
  exact hi this

/-- **An admissible input with a prescribed value `w_k^T x = z₀ ≠ 0`**, if all `w_j ≠ 0`. -/
theorem exists_admissible_eq (hd : ∀ ℓ, 0 < d ℓ) {θ : (layered d False).Param}
    (hw : ∀ k : Fin (d 1), ∃ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ ⟨1, k⟩ ≠ 0) (k : Fin (d 1))
    {z₀ : ℝ} (hz₀ : z₀ ≠ 0) : ∃ x, (∀ j, wl θ j x ≠ 0) ∧ wl θ k x = z₀ := by
  obtain ⟨x, hxk, hxj⟩ := TwoCount.exists_generic_aff (fun j => wl θ j)
    (fun j => if j = k then -z₀ else 0) k (wl_ne_zero hd (hw k)) (by
      intro j hjk s
      by_cases hs : wl θ j = s • wl θ k
      · right
        rw [if_neg hjk, if_pos rfl]
        have hs0 : s ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hs
          exact wl_ne_zero hd (hw j) hs
        intro h
        exact mul_ne_zero hs0 (neg_ne_zero.mpr hz₀) h.symm
      · exact Or.inl hs)
  have hk0 : wl θ k x = z₀ := by simp only [↓reduceIte] at hxk; linarith
  refine ⟨x, fun j => ?_, hk0⟩
  by_cases hj : j = k
  · subst hj; rw [hk0]; exact hz₀
  · have := hxj j hj
    rwa [if_neg hj, add_zero] at this

/-! ### Lemma `app-s-lem:split` -/

variable {s : ℕ}

theorem hasDerivAt_sum_of_ne {σ : ℝ → ℝ} {σs : Fin s → ℝ → ℝ} {r : Fin s → ℝ}
    (hhom : ∀ i, IsPosHomogeneous (σs i) (r i)) (hσ : ∀ z, z ≠ 0 → σ z = ∑ i, σs i z)
    {z : ℝ} (hz : z ≠ 0) : HasDerivAt σ (∑ i, deriv (σs i) z) z := by
  have h : HasDerivAt (fun y => ∑ i, σs i y) (∑ i, deriv (σs i) z) z :=
    HasDerivAt.fun_sum fun i _ => ((hhom i).differentiableAt hz).hasDerivAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy using hσ y hy

/-- **Lemma `app-s-lem:split` (Splitting by degree).** Let `σ = σ_1 + ⋯ + σ_s` on `ℝ \ {0}`, where
`σ_i` is positively homogeneous of degree `r_i` and the `r_i` are pairwise distinct. Then every
conservation law of the two-layer network `(d_0, m, 1)` without biases with activation `σ` (kink
set `{0}`) is a conservation law of the network with activation `σ_i`, for every `i`.
(Neither `σ_i ≠ 0` nor `r_i ≥ 0` nor continuity is needed.) -/
theorem isLaw_split (hd : ∀ ℓ, 0 < d ℓ) (hout : d 2 = 1) {σ : ℝ → ℝ} {σs : Fin s → ℝ → ℝ}
    {r : Fin s → ℝ} (hr : Function.Injective r) (hhom : ∀ i, IsPosHomogeneous (σs i) (r i))
    (hσ : ∀ z, z ≠ 0 → σ z = ∑ i, σs i z) {U : Set (layered d False).Param}
    {H : (layered d False).Param → ℝ} (hH : ((layered d False).family σ {0}).IsLaw U H)
    (i : Fin s) : ((layered d False).family (σs i) {0}).IsLaw U H := by
  have hKσ : ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ σ z := fun z hz =>
    (hasDerivAt_sum_of_ne hhom hσ (by simpa using hz)).differentiableAt
  have hKi : ∀ j, ∀ z, z ∉ ({0} : Set ℝ) → DifferentiableAt ℝ (σs j) z := fun j z hz =>
    (hhom j).differentiableAt (by simpa using hz)
  refine ⟨hH.isOpen, hH.contDiffOn, fun θ hθ x hx o => ?_⟩
  rw [inner_field_eq hd hout (hKi i) hx]
  have hx' : ∀ k, wl θ k x ≠ 0 := (mem_admissible_iff hd _ θ x).mp hx
  -- the relation at `t • x`, `t > 0`
  have hrel : ∀ t ∈ Ioi (0 : ℝ), ∑ j, T hd (σs j) θ (∇ H θ) x * t ^ r j = 0 := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hxt : t • x ∈ (layered d False).admissible σ {0} θ := by
      rw [mem_admissible_iff hd]
      intro k
      rw [wl_smul]
      exact mul_ne_zero ht'.ne' (hx' k)
    have h0 := hH.orth θ hθ (t • x) hxt o
    simp only [Graph.family] at h0
    change ⟪∇ H θ, ((layered d False).family σ {0}).field θ (t • x) o⟫ = 0 at h0
    rw [inner_field_eq hd hout hKσ hxt] at h0
    rw [← h0, T]
    simp only [T, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz := hx' k
    have hzt : t * wl θ k x ≠ 0 := mul_ne_zero ht'.ne' hz
    simp only [wl_smul]
    rw [hσ _ hzt, (hasDerivAt_sum_of_ne hhom hσ hzt).deriv, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hhom j) t ht' _]
    have := (hhom j).mul_deriv_mul ht' hz
    linear_combination (-(aw hd θ k * wl (∇ H θ) k x)) * this
  have := Real.eq_zero_of_sum_mul_rpow_eq_zero Finset.univ r
    (fun j => T hd (σs j) θ (∇ H θ) x) (hr.injOn) isOpen_Ioi subset_rfl ⟨1, Set.mem_Ioi.mpr one_pos⟩ hrel
  exact this i (Finset.mem_univ i)

end PolyRes

end ConservationLaws
