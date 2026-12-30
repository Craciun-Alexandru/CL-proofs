/-
Theorem `app-thm:analytic` for polynomial activations without biases: the case "No inner layer
of width one".
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Theorem
`app-thm:analytic` for polynomials without biases, paragraph "No inner layer of width one".

Let `σ = s` be a polynomial of degree `r ≥ 2` which is not a monomial, `p < r` the second largest
exponent with `σ_p ≠ 0`, and let the network `(1, d_1, …, d_{h-1}, 1)` without biases have
`h ≥ 2` and `d_1, …, d_{h-2} ≥ 2`. Near a generic parameter a law `H` satisfies
`∇H = ∑ t_{ℓ,k} ζ_{ℓ,k}` with continuous coefficients which are functions of the `Λ_{i,j}`
(`layered.gradient_eq_sum_zeta_of_poly`). By equation `pt-defect` (`Graph.inner_zeta_field_poly`)
the equation of the law reads `∑ t_{ℓ,k} S_{ℓ,k}(x) Δ(u_{ℓ,k}(x)) = 0`, and Lemma `pt-insert`
with `β = 0` gives `∇H = 0`.

* `layered.gradient_eq_zero_noWidthOne`: `∇H = 0` at every parameter of `U`.
* `layered.noLaw_noWidthOne`: every `C¹` law on a connected open set is constant.

Both assume the motion step `layered.IsoMotion` of the proof of Lemma `pt-insert`, which is not
proved here.
-/
import ConservationLaws.Poly.InsertLemma

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped Classical RealInnerProductSpace Gradient

namespace layered

variable {h : ℕ}

/-- **No inner layer of width one** (proof of Theorem `app-thm:analytic` for polynomials without
biases), assuming the motion step `IsoMotion` of Lemma `pt-insert`: a `C¹` law `H` on an open
set `U` of the network `(1, d_1, …, d_{h-1}, 1)` without biases, with `h ≥ 2` and
`d_1, …, d_{h-2} ≥ 2`, has `∇H = 0` on `U`. -/
theorem gradient_eq_zero_noWidthOne (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hmot : ∀ o : LayeredVertex d, o.1 = Fin.last h → IsoMotion s p o)
    {U : Set (layered d False).Param} (hU : IsOpen U) {H : (layered d False).Param → ℝ}
    (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ₁ : (layered d False).Param} (hθ₁ : θ₁ ∈ U) : ∇ H θ₁ = 0 := by
  obtain ⟨g, hg, ⟨θg, hθg⟩, hgen⟩ :=
    gradient_eq_sum_zeta_of_poly hh d hfirst hlast hpos hd hr hp hsp hgap
  refine Family.gradient_eq_zero_of_dense hU hH (S := {θ | g θ ≠ 0}) ?_ (fun θ₀ hg0 hθ₀ => ?_) hθ₁
  · rw [(Family.dense_ne_zero_of_analytic hg hθg).closure_eq]
    exact subset_univ _
  obtain ⟨V, hV, hθ₀V, hVU, W, -, T, hT, hVW⟩ := hgen θ₀ hg0 U hU hθ₀ H hH horth
  set r : ℝ := (s.natDegree : ℝ) with hrdef
  set Λ : (layered d False).Param → UpperHidden d → ℝ :=
    fun θ u => Graph.Lambda 1 0 r u.1 θ with hΛ
  set P : LayeredVertex d → Prop := fun v => 2 ≤ v.1.val ∧ v.1.val < h with hP
  set t : LayeredVertex d → (layered d False).Param → ℝ :=
    fun v θ => if hv : P v then T ⟨v, hv⟩ (Λ θ) else 0 with ht
  have hsupp : ∀ v θ, t v θ ≠ 0 → 2 ≤ v.1.val ∧ v.1.val < h := by
    intro v θ hv
    by_contra hnot
    exact hv (by simp only [ht]; exact dite_eq_right (show ¬ P v from hnot))
  have hgrad : ∀ θ ∈ V, ∇ H θ = ∑ v, t v θ • Graph.zeta 1 0 r v θ := by
    intro θ hθ
    rw [(hVW θ hθ).2]
    symm
    rw [← Finset.sum_filter_of_ne (p := P) fun v _ hv => by
      by_contra hnot
      exact hv (by simp only [ht, dite_eq_right hnot, zero_smul])]
    rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun v => by simp)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [ht]
    rw [dite_eq_left u.2]
  have hΛc : Continuous Λ :=
    continuous_pi fun u => (Graph.contDiff_Lambda (n := 0) 1 0 r u.1).continuous
  have hcont : ∀ v, ContinuousOn (t v) V := by
    intro v
    by_cases hv : P v
    · have e : t v = fun θ => T ⟨v, hv⟩ (Λ θ) := funext fun θ => by simp only [ht, dite_eq_left hv]
      rw [e]
      exact (hT ⟨v, hv⟩).comp hΛc.continuousOn fun θ hθ => (hVW θ hθ).1
    · have e : t v = fun _ => 0 := funext fun θ => by simp only [ht, dite_eq_right hv]
      rw [e]
      exact continuousOn_const
  let o : LayeredVertex d := ⟨Fin.last h, ⟨0, by rw [hlast]; exact one_pos⟩⟩
  have ho : o.1 = Fin.last h := rfl
  have hoOut : (layered d False).IsOutput o :=
    (isOutput_iff hpos (by omega) o).2 (by simp [o])
  have hdep : ∀ v, ∀ θ ∈ V, ∀ θ' ∈ V,
      (∀ u : UpperHidden d, Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ
        = Graph.Lambda 1 0 (s.natDegree : ℝ) u.1 θ') → outSq θ o = outSq θ' o →
      t v θ = t v θ' := by
    intro v θ _ θ' _ hΛeq _
    have e : Λ θ = Λ θ' := funext fun u => hΛeq u
    show (if hv : P v then T ⟨v, hv⟩ (Λ θ) else 0) = (if hv : P v then T ⟨v, hv⟩ (Λ θ') else 0)
    rw [e]
  have hsum : ∀ θ ∈ V, ∀ x, ∑ v, t v θ * (backSum (fun z => s.eval z) θ x o v
      * (defectPoly s).eval ((layered d False).pre (fun z => s.eval z) θ (inp x) v)) = 0 := by
    intro θ hθ x
    have h0 := horth θ (hVU hθ) (inp x) ⟨o, hoOut⟩
    rw [hgrad θ hθ, sum_inner] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [real_inner_smul_left]
    by_cases hv : P v
    · have hv1 : 2 ≤ v.1.val := hv.1
      rw [Graph.inner_zeta_field_poly s r ((isHidden_iff hpos v).2 ⟨by omega, hv.2⟩)]
      rfl
    · simp only [ht, dite_eq_right hv, zero_mul]
  have ht0 := ptInsert hpos hlast hr hp hsp hgap o ho (hmot o ho) hV t (fun _ => 0) hsupp hcont
    hdep hsum (Or.inl fun _ _ => rfl)
  rw [hgrad θ₀ hθ₀V]
  exact Finset.sum_eq_zero fun v _ => by rw [ht0 v θ₀ hθ₀V, zero_smul]

/-- **No inner layer of width one**, in the form about `C¹` laws (compare
`AnalyticStatement.noLaw_withoutBiases_main`), assuming the motion step `IsoMotion` of Lemma
`pt-insert`: for the network `(1, d_1, …, d_{h-1}, 1)` without biases with `h ≥ 2`,
`d_1, …, d_{h-2} ≥ 2` and a polynomial activation of degree `r ≥ 2` which is not a monomial,
every `C¹` law on a connected open set is constant. -/
theorem noLaw_noWidthOne (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : _root_.Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hmot : ∀ o : LayeredVertex d, o.1 = Fin.last h → IsoMotion s p o)
    {U : Set (layered d False).Param} (hU : IsOpen U) (hconn : IsPreconnected U)
    {H : (layered d False).Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o,
      ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  Family.eq_of_gradient_eq_zero_of_isPreconnected hU hconn hH
    (fun _ hθ₁ => gradient_eq_zero_noWidthOne hh d hfirst hlast hpos hd hr hp hsp hgap hmot hU hH
      horth hθ₁) hθ hθ'

end layered

end ConservationLaws
