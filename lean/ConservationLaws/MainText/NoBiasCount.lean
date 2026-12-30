/-
Theorem `thm:monomial` (Networks without biases) of the main text, last sentence: for scalar
output and `σ(z) = c z^r`, `c ≠ 0`, `r ≥ 2`, the number of independent laws near a generic
parameter is `S + ∑_{ℓ = ℓ₁+1}^{h} d_ℓ (d_{ℓ-1} - 1)`, where `ℓ₁` is the first layer of width one.

For `z^r`, `layered.monomial_count_laws` gives a generic `θ₀` at which the Lie rank `K` is locally
constant with `D - K(θ₀)` equal to this number; for `c z^r` the Lie rank is the same
(`layered.lieRank_const_mul_pow`). The count of laws is then Theorem `app-thm:MGP`
(`Family.exists_complete_laws`, `Family.mgp_count`) with `Family.exists_eq_comp_of_laws` for the
completeness of the laws it produces.
-/
import ConservationLaws.BalanceCount
import ConservationLaws.LawCount
import ConservationLaws.MainText.ConstMul
import ConservationLaws.MainText.Classification
import ConservationLaws.MainText.Basic

namespace ConservationLaws.MainText.FC

open Set Filter Module
open scoped RealInnerProductSpace Gradient Topology Classical ContDiff

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- **Exactly `N` independent laws near `θ₀`**, for a family with smooth fields, all inputs
admissible, and Lie rank locally constant at `θ₀` with `D - K(θ₀) = N`: there are `N` laws on an
open neighbourhood of `θ₀` with linearly independent gradients at every point; every law on an open
set containing `θ₀` is, near `θ₀`, a `C¹` function of them; and near `θ₀`, laws with linearly
independent gradients at a point number at most `N`. -/
theorem count_laws_of_lieRank {F : Family E X ι} (hF : ∀ x i, ContDiff ℝ ∞ fun θ => F.field θ x i)
    (hdom : ∀ θ, F.dom θ = univ) {θ₀ : E}
    (hK : ∀ᶠ θ in 𝓝 θ₀, F.lieRank θ = F.lieRank θ₀) {N : ℕ}
    (hN : finrank ℝ E - F.lieRank θ₀ = N) :
    (∃ U : Set E, IsOpen U ∧ θ₀ ∈ U ∧ ∃ Λ : Fin N → E → ℝ,
      (∀ j, F.IsLaw U (Λ j)) ∧ (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
      CompleteNear F Λ θ₀) ∧
    ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set E) (κ : Type) [Fintype κ] (H : κ → E → ℝ),
      (∀ j, F.IsLaw U' (H j)) → θ ∈ U' → LinearIndependent ℝ (fun j => ∇ (H j) θ) →
        Fintype.card κ ≤ N := by
  have orth : ∀ {U : Set E} {H : E → ℝ}, F.IsLaw U H →
      ∀ θ ∈ U, ∀ x i, ⟪∇ H θ, F.field θ x i⟫ = 0 := fun hL θ hθ x i =>
    hL.orth θ hθ x (by rw [hdom]; exact mem_univ x) i
  have hle : F.lieRank θ₀ ≤ finrank ℝ E := Submodule.finrank_le _
  refine ⟨?_, ?_⟩
  · obtain ⟨U, -, hUo, hθ₀U, H, hH, horth, hli, -, -⟩ :=
      Family.exists_complete_laws hF hK (s := univ) univ_mem
    let Λ : Fin N → E → ℝ := fun j => H (Fin.cast hN.symm j)
    have hΛ : ∀ j, F.IsLaw U (Λ j) := fun j =>
      ⟨hUo, (hH _).of_le (by exact_mod_cast le_top), fun θ hθ x _ i => horth _ θ hθ x i⟩
    have hΛli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ := fun θ hθ =>
      (hli θ hθ).comp _ (Fin.cast_injective _)
    refine ⟨U, hUo, hθ₀U, Λ, hΛ, hΛli, fun U' G hG hθ₀U' => ?_⟩
    exact Family.exists_eq_comp_of_laws hF hK (hUo.inter hG.isOpen) ⟨hθ₀U, hθ₀U'⟩
      (fun j => (hΛ j).contDiffOn.mono inter_subset_left)
      (fun j θ hθ => orth (hΛ j) θ hθ.1) (hΛli θ₀ hθ₀U) (by simp; omega)
      (hG.contDiffOn.mono inter_subset_right) (fun θ hθ => orth hG θ hθ.2)
  · filter_upwards [(Family.mgp_count hF hK).2] with θ hθ U' κ _ H hH hθU' hli
    rw [← hN]
    cases isEmpty_or_nonempty κ with
    | inl _ => simp
    | inr _ =>
    exact hθ U' (hH (Classical.arbitrary κ)).isOpen hθU' κ H (fun j => (hH j).contDiffOn)
      (fun j => orth (hH j)) hli

/-- **Theorem `thm:monomial`, last sentence.** Let `σ(z) = c z^r` with `c ≠ 0` and an integer
`r ≥ 2`, and consider the fully connected network `d = (d_0, …, d_h)`, `h ≥ 2`, positive widths,
without biases, with scalar output `d_h = 1`. Let `ℓ₁` be the first layer of width one (the input
and the output layer included). Then near a generic parameter there are exactly
`N = S + ∑_{ℓ=ℓ₁+1}^{h} d_ℓ (d_{ℓ-1} - 1)` independent laws: there is a real-analytic `g ≢ 0`
such that for every `θ₀` with `g(θ₀) ≠ 0` there are `N` laws on an open neighbourhood of `θ₀` with
linearly independent gradients at every point, every law on an open set containing `θ₀` is near
`θ₀` a `C¹` function of them, and near `θ₀` any laws with linearly independent gradients at a point
number at most `N`. (The sum is written over `ℓ : Fin h`, with `ℓ + 1` for the paper's `ℓ`.) -/
theorem monomial_count {c : ℝ} (hc : c ≠ 0) {r : ℕ} (hr : 2 ≤ r) {h : ℕ} (hh : 2 ≤ h)
    (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    (ℓ₁ : Fin (h + 1)) (hℓ₁ : d ℓ₁ = 1) (hfirst : ∀ ℓ : Fin (h + 1), ℓ < ℓ₁ → d ℓ ≠ 1) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ₀, g θ₀ ≠ 0 →
        let F := (layered d False).family (fun z => c * z ^ r) ∅
        let N := Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if ℓ₁.val ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
        (∃ U : Set (layered d False).Param, IsOpen U ∧ θ₀ ∈ U ∧
          ∃ Λ : Fin N → (layered d False).Param → ℝ,
          (∀ j, F.IsLaw U (Λ j)) ∧ (∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Λ j) θ) ∧
          CompleteNear F Λ θ₀) ∧
        ∀ᶠ θ in 𝓝 θ₀, ∀ (U' : Set (layered d False).Param) (κ : Type) [Fintype κ]
          (H : κ → (layered d False).Param → ℝ),
          (∀ j, F.IsLaw U' (H j)) → θ ∈ U' → LinearIndependent ℝ (fun j => ∇ (H j) θ) →
            Fintype.card κ ≤ N := by
  obtain ⟨g, hg, hg0, hK⟩ := layered.monomial_count_laws hr (by omega) d hpos hlast
    (q := ℓ₁.val) (by omega) hℓ₁ (fun ℓ hℓ => by
      have h1 := hpos ℓ
      have h2 := hfirst ℓ hℓ
      omega)
  refine ⟨g, hg, hg0, fun θ₀ hθ₀ => ?_⟩
  obtain ⟨hloc, hN⟩ := hK θ₀ hθ₀
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => c * z ^ r) univ :=
    fun z _ => analyticAt_const.mul (analyticAt_id.pow r)
  have hrk := layered.lieRank_const_mul_pow hpos (by omega) hc r (d := d)
  refine count_laws_of_lieRank (fun x o => (layered d False).contDiff_field hσ x o)
    (fun θ => layered.admissible_empty _ θ) ?_ ?_
  · simpa only [hrk] using hloc
  · rw [hrk]; exact hN

end ConservationLaws.MainText.FC
