/-
**The theorem of Frobenius for an involutive frame: a complete set of first integrals.**

Project-independent; a candidate for Mathlib.

Let `Z_i`, `i ∈ ι` (finite, `k = card ι`), be `C^n` vector fields (`n ≥ 1`) on a real normed space
`E` of finite dimension `D`, linearly independent at `x₀`, whose Lie brackets near `x₀` lie in the
span of the `Z_k`. Then there is `H = (H_1, …, H_{D-k}) : E → ℝ^{D-k}`, `C^n` near `x₀`, with

* `DH(x) (Z_i x) = 0` near `x₀` (the `H_j` are first integrals),
* the differentials `DH_1(x), …, DH_{D-k}(x)` linearly independent near `x₀`,
* `ker DH(x) = span {Z_i x}` near `x₀`,
* completeness: arbitrarily small open neighbourhoods `U` of `x₀` carry a smooth map
  `σ : ℝ^{D-k} → E` with `σ (H x) ∈ U` and `H (σ (H x)) = H x` for `x ∈ U`, such that every `G`
  differentiable on `U` with `DG(x) (Z_i x) = 0` on `U` satisfies `G = G ∘ σ ∘ H` on `U`; so `G` is
  a function of `H_1, …, H_{D-k}` on all of `U`, through a function (`G ∘ σ`) as regular as `G`.

Derived from `Frobenius.exists_firstIntegrals_of_involutive_subspace` (`Frame.lean`).
-/
import ConservationLaws.ForMathlib.Frobenius.Frame

open Set Filter Topology Module
open scoped ContDiff

namespace Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rows of a surjective continuous linear map to `ℝ^m` are linearly independent. -/
theorem linearIndependent_proj_comp_of_surjective {m : ℕ} {L : E →L[ℝ] (Fin m → ℝ)}
    (hL : Function.Surjective L) :
    LinearIndependent ℝ fun j => (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp L := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨v, hv⟩ := hL (Pi.single j 1)
  have := DFunLike.congr_fun hc v
  simpa [hv, Pi.single_apply] using this

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- **The theorem of Frobenius for an involutive frame: `D - k` independent first integrals, and
they are complete.** Let `Z_i`, `i ∈ ι`, be `k = card ι` vector fields of class `C^n` (`n ≥ 1`,
possibly `∞`) on a real normed space `E` of finite dimension `D`, linearly independent at `x₀`,
whose Lie brackets near `x₀` lie in the span of the `Z_k`. Then there is
`H : E → ℝ^{D-k}`, `C^n` near `x₀`, killed by the fields near `x₀`, whose component differentials
are linearly independent near `x₀` (`DH(x)` is onto), with `ker DH(x) = span {Z_i x}` near `x₀`;
and arbitrarily
small open neighbourhoods `U` of `x₀` carry a smooth `σ : ℝ^{D-k} → E` (a section of `H` over
`H(U)`) such that every `G` differentiable on `U` and killed by the fields on `U` is `G ∘ σ ∘ H`
on `U`. -/
theorem exists_firstIntegrals_of_involutive {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} (hn : n ≠ 0) {Z : ι → E → E}
    (hZ : ∀ i, ContDiff ℝ n (Z i)) {x₀ : E} (hli : LinearIndependent ℝ fun i => Z i x₀)
    (hinv : ∀ᶠ x in 𝓝 x₀, ∀ i j, VectorField.lieBracket ℝ (Z i) (Z j) x ∈
      Submodule.span ℝ (range fun k => Z k x)) :
    ∃ H : E → (Fin (finrank ℝ E - Fintype.card ι) → ℝ),
      (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n H x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ i, fderiv ℝ H x (Z i x) = 0) ∧
      (∀ᶠ x in 𝓝 x₀, Function.Surjective (fderiv ℝ H x)) ∧
      (∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ fun j => fderiv ℝ (fun y => H y j) x) ∧
      (∀ᶠ x in 𝓝 x₀, LinearMap.ker
          (fderiv ℝ H x : E →ₗ[ℝ] Fin (finrank ℝ E - Fintype.card ι) → ℝ) =
        Submodule.span ℝ (range fun i => Z i x)) ∧
      ∀ s ∈ 𝓝 x₀, ∃ U ⊆ s, IsOpen U ∧ x₀ ∈ U ∧
        ∃ σ : (Fin (finrank ℝ E - Fintype.card ι) → ℝ) → E, ContDiff ℝ ∞ σ ∧
          (∀ x ∈ U, σ (H x) ∈ U ∧ H (σ (H x)) = H x) ∧
          ∀ (G : E → F), DifferentiableOn ℝ G U → (∀ x ∈ U, ∀ i, fderiv ℝ G x (Z i x) = 0) →
            ∀ x ∈ U, G x = G (σ (H x)) := by
  classical
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  set m := finrank ℝ E - Fintype.card ι with hm
  obtain ⟨K, H, hdim, hHcd, hHZ, hHk, hloc⟩ :=
    exists_firstIntegrals_of_involutive_subspace (F := F) hn hZ hli hinv
  let e : K ≃L[ℝ] (Fin m → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp; omega)
  let H' : E → Fin m → ℝ := fun x => e (H x)
  have hH'cd : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n H' x := by
    filter_upwards [hHcd] with x hx
    exact e.contDiff.contDiffAt.comp x hx
  have hH'd : ∀ᶠ x in 𝓝 x₀, fderiv ℝ H' x = (e : K →L[ℝ] (Fin m → ℝ)).comp (fderiv ℝ H x) := by
    filter_upwards [hHcd] with x hx
    exact ((e : K →L[ℝ] (Fin m → ℝ)).hasFDerivAt.comp x
      (hx.differentiableAt hn0).hasFDerivAt).fderiv
  have hH'Z : ∀ᶠ x in 𝓝 x₀, ∀ i, fderiv ℝ H' x (Z i x) = 0 := by
    filter_upwards [hH'd, hHZ] with x hx hxZ i
    rw [hx, ContinuousLinearMap.comp_apply, hxZ i, map_zero]
  -- `DH'(x)` is onto near `x₀`
  let v : Fin m → E := fun j => (e.symm (Pi.single j 1) : E)
  have hv0 : ∀ j, fderiv ℝ H' x₀ (v j) = Pi.single j 1 := by
    intro j
    rw [hH'd.self_of_nhds, ContinuousLinearMap.comp_apply, hHk]
    simp
  have hcont : ContinuousAt (fun x => fun j => fderiv ℝ H' x (v j)) x₀ :=
    continuousAt_pi.2 fun j =>
      (hH'cd.self_of_nhds.continuousAt_fderiv hn0).clm_apply continuousAt_const
  have hli0 : LinearIndependent ℝ fun j => fderiv ℝ H' x₀ (v j) := by
    simp only [hv0]
    have h := (Pi.basisFun ℝ (Fin m)).linearIndependent
    convert h using 1
    funext j
    rw [Pi.basisFun_apply]
  have hsurj : ∀ᶠ x in 𝓝 x₀, Function.Surjective (fderiv ℝ H' x) := by
    filter_upwards [hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli0)]
      with x hx
    have htop := hx.span_eq_top_of_card_eq_finrank' (by simp)
    intro w
    have hw : w ∈ Submodule.span ℝ (range fun j => fderiv ℝ H' x (v j)) := by
      rw [htop]; exact Submodule.mem_top
    have hle : Submodule.span ℝ (range fun j => fderiv ℝ H' x (v j)) ≤
        LinearMap.range (fderiv ℝ H' x : E →ₗ[ℝ] (Fin m → ℝ)) :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨v j, rfl⟩)
    exact hle hw
  -- independence of the frame near `x₀`
  have hZcont : ContinuousAt (fun x => fun i => Z i x) x₀ :=
    continuousAt_pi.2 fun i => (hZ i).continuous.continuousAt
  have hliZ : ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ fun i => Z i x :=
    hZcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  refine ⟨H', hH'cd, hH'Z, hsurj, ?_, ?_, ?_⟩
  · filter_upwards [hsurj, hH'cd] with x hx hxcd
    have hcomp : ∀ j, fderiv ℝ (fun y => H' y j) x =
        (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ H' x) := fun j =>
      ((ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
        (hxcd.differentiableAt hn0).hasFDerivAt).fderiv
    simp only [hcomp]
    exact linearIndependent_proj_comp_of_surjective hx
  · filter_upwards [hsurj, hH'Z, hliZ] with x hx hxZ hxli
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact hxZ i
    · rw [finrank_span_eq_card hxli]
      have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H' x : E →ₗ[ℝ] (Fin m → ℝ))
      rw [LinearMap.range_eq_top.2 hx, finrank_top, Module.finrank_fin_fun] at h1
      omega
  · intro s hs
    obtain ⟨U, hUs, hUo, hx₀U, hUH, hUG⟩ := hloc s hs
    refine ⟨U, hUs, hUo, hx₀U, fun w => x₀ + (e.symm w : E), ?_, ?_, ?_⟩
    · exact contDiff_const.add (K.subtypeL.contDiff.comp e.symm.contDiff)
    · intro x hx
      simp only [H', ContinuousLinearEquiv.symm_apply_apply]
      exact ⟨(hUH x hx).1, by rw [(hUH x hx).2]⟩
    · intro G hGd hGZ x hx
      simp only [H', ContinuousLinearEquiv.symm_apply_apply]
      exact hUG G hGd hGZ x hx

end Frobenius
