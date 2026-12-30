/-
**The theorem of Frobenius for an involutive frame**: a first integral.

Project-independent; a candidate for Mathlib.

Let `Z_i`, `i ∈ ι` (finite), be `C^n` vector fields (`n ≥ 1`) on a finite-dimensional real
normed space `E`, linearly independent at `x₀`, whose Lie brackets near `x₀` lie in the span of the
`Z_k`, with `card ι < dim E`. Then there is a function `H`, `C^n` near `x₀`, with `DH(x) (Z_i x) = 0`
near `x₀` and `DH(x₀) ≠ 0`.

Proof: write `Ẑ(x) c = ∑ c_i Z_i(x)`; choose `P` with `P ∘ Ẑ(x₀) = id` and normalize
`Y(x) = Ẑ(x) ∘ (P ∘ Ẑ(x))⁻¹` (cut off by a bump function to get a global field). Involutivity and
`P ∘ Y = id` give `[Y a, Y b] = 0`; apply `Frobenius.exists_firstIntegrals_of_commute` and a linear
form on `ker P ≠ 0`.
-/
import ConservationLaws.ForMathlib.Frobenius.Commuting
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Module.HahnBanach

open Set Filter Topology Module
open scoped ContDiff

namespace Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The frame `c ↦ ∑ c_i Z_i` of a family of vectors, as a continuous linear map. -/
noncomputable def frame (Z : ι → E) : (ι → ℝ) →L[ℝ] E :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) E (ContinuousLinearMap.proj i) (Z i)

theorem frame_apply (Z : ι → E) (c : ι → ℝ) : frame Z c = ∑ i, c i • Z i := by
  simp [frame]

theorem frame_single [DecidableEq ι] (Z : ι → E) (i : ι) : frame Z (Pi.single i 1) = Z i := by
  simp [frame_apply, Pi.single_apply]

theorem hasFDerivAt_frame {Z : ι → E → E} {x : E} (hZ : ∀ i, DifferentiableAt ℝ (Z i) x) :
    HasFDerivAt (fun y => frame fun i => Z i y)
      (∑ i, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) E (ContinuousLinearMap.proj i)).comp
        (fderiv ℝ (Z i) x)) x := by
  have := HasFDerivAt.sum (u := Finset.univ) fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) E (ContinuousLinearMap.proj i)).hasFDerivAt.comp
      x (hZ i).hasFDerivAt
  convert this using 1
  ext y
  simp [frame]

theorem contDiff_frame {n : WithTop ℕ∞} {Z : ι → E → E} (hZ : ∀ i, ContDiff ℝ n (Z i)) :
    ContDiff ℝ n fun y => frame fun i => Z i y := by
  have : (fun y => frame fun i => Z i y) = fun y => ∑ i,
      ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ι → ℝ) E (ContinuousLinearMap.proj i) (Z i y) := by
    funext y; simp [frame]
  rw [this]
  exact ContDiff.sum fun i _ => (ContinuousLinearMap.contDiff _).comp (hZ i)

theorem fderiv_frame_apply {Z : ι → E → E} {x : E} (hZ : ∀ i, DifferentiableAt ℝ (Z i) x)
    (v : E) (d : ι → ℝ) :
    fderiv ℝ (fun y => frame fun i => Z i y) x v d = ∑ i, d i • fderiv ℝ (Z i) x v := by
  rw [(hasFDerivAt_frame hZ).fderiv]
  simp

/-- **Involutivity of a frame**: if the Lie brackets of the fields `Z_i` at `x` lie in the span
of the `Z_k x`, then so does `DẐ(x)(Ẑ(x) c) d - DẐ(x)(Ẑ(x) d) c` for all `c`, `d`. -/
theorem fderiv_frame_sub_mem_span {Z : ι → E → E} {x : E}
    (hZ : ∀ i, DifferentiableAt ℝ (Z i) x)
    (hinv : ∀ i j, VectorField.lieBracket ℝ (Z i) (Z j) x ∈
      Submodule.span ℝ (range fun k => Z k x)) (c d : ι → ℝ) :
    fderiv ℝ (fun y => frame fun i => Z i y) x (frame (fun i => Z i x) c) d -
        fderiv ℝ (fun y => frame fun i => Z i y) x (frame (fun i => Z i x) d) c ∈
      Submodule.span ℝ (range fun k => Z k x) := by
  rw [fderiv_frame_apply hZ, fderiv_frame_apply hZ, frame_apply, frame_apply]
  have : (∑ j, d j • fderiv ℝ (Z j) x (∑ i, c i • Z i x)) -
      ∑ i, c i • fderiv ℝ (Z i) x (∑ j, d j • Z j x) =
      ∑ i, ∑ j, (c i * d j) • VectorField.lieBracket ℝ (Z i) (Z j) x := by
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, VectorField.lieBracket, smul_sub,
      Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun j i => (d j * c i) • fderiv ℝ (Z j) x (Z i x))]
    simp only [mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (hinv i j)

section main

variable [FiniteDimensional ℝ E]

/-- **The theorem of Frobenius for an involutive frame, complete form.** Let `Z_i`, `i ∈ ι`
(finite), be `C^n` vector fields (`n ≥ 1`, possibly `∞`) on a finite-dimensional real normed
space `E`, linearly independent at `x₀`, whose Lie brackets near `x₀` lie in the span of the
`Z_k`. Then there are a subspace `K` of dimension `dim E - card ι` and a map `H : E → K`, `C^n`
near `x₀`, with `DH(x) (Z_i x) = 0` near `x₀` and `DH(x₀) k = k` for `k ∈ K` (so `DH(x₀)` is
onto). Moreover arbitrarily small open neighbourhoods `U` of `x₀` are plaque neighbourhoods:
`x₀ + H x ∈ U` and `H (x₀ + H x) = H x` for `x ∈ U`, and every `G` differentiable on `U` with
`DG(x) (Z_i x) = 0` on `U` satisfies `G x = G (x₀ + H x)` on `U`. -/
theorem exists_firstIntegrals_of_involutive_subspace {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞} (hn : n ≠ 0) {Z : ι → E → E}
    (hZ : ∀ i, ContDiff ℝ n (Z i)) {x₀ : E} (hli : LinearIndependent ℝ fun i => Z i x₀)
    (hinv : ∀ᶠ x in 𝓝 x₀, ∀ i j, VectorField.lieBracket ℝ (Z i) (Z j) x ∈
      Submodule.span ℝ (range fun k => Z k x)) :
    ∃ (K : Submodule ℝ E) (H : E → K), finrank ℝ K + Fintype.card ι = finrank ℝ E ∧
      (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n H x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ i, fderiv ℝ H x (Z i x) = 0) ∧
      (∀ k : K, fderiv ℝ H x₀ (k : E) = k) ∧
      ∀ s ∈ 𝓝 x₀, ∃ U ⊆ s, IsOpen U ∧ x₀ ∈ U ∧
        (∀ x ∈ U, x₀ + (H x : E) ∈ U ∧ H (x₀ + H x) = H x) ∧
        ∀ (G : E → F), DifferentiableOn ℝ G U → (∀ x ∈ U, ∀ i, fderiv ℝ G x (Z i x) = 0) →
          ∀ x ∈ U, G x = G (x₀ + H x) := by
  classical
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hZ1 : ∀ i, ContDiff ℝ 1 (Z i) := fun i =>
    (hZ i).of_le (ENat.one_le_iff_ne_zero_withTop.2 hn0)
  have hZd : ∀ i x, DifferentiableAt ℝ (Z i) x := fun i x =>
    (hZ1 i).differentiable one_ne_zero x
  let Zh : E → (ι → ℝ) →L[ℝ] E := fun y => frame fun i => Z i y
  have hZh : ContDiff ℝ n Zh := contDiff_frame hZ
  have hZh_apply : ∀ y c, Zh y c = ∑ i, c i • Z i y := fun y c => frame_apply _ c
  -- a left inverse `P` of `Ẑ(x₀)`
  have hker : LinearMap.ker (Zh x₀ : (ι → ℝ) →ₗ[ℝ] E) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h := Fintype.linearIndependent_iff.1 hli c (by rw [← hZh_apply]; exact hc)
    funext i
    exact h i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Zh x₀ : (ι → ℝ) →ₗ[ℝ] E) hker
  let P : E →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap g
  have hP : ∀ c, P (Zh x₀ c) = c := fun c => LinearMap.congr_fun hg c
  -- the normalized frame `Y = Ẑ ∘ (P ∘ Ẑ)⁻¹`
  let M : E → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun y => P ∘L Zh y
  have hM : ContDiff ℝ n M := (ContinuousLinearMap.compL ℝ (ι → ℝ) E (ι → ℝ) P).contDiff.comp hZh
  have hM0 : M x₀ = ContinuousLinearMap.id ℝ (ι → ℝ) := by
    refine ContinuousLinearMap.ext fun c => ?_
    exact hP c
  let O := {y | (M y).IsInvertible}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hM.continuous
  have hx₀O : x₀ ∈ O := by
    show (M x₀).IsInvertible
    rw [hM0]
    exact ⟨ContinuousLinearEquiv.refl ℝ (ι → ℝ), rfl⟩
  let N : E → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun y => (M y).inverse
  let Y : E → (ι → ℝ) →L[ℝ] E := fun y => Zh y ∘L N y
  have hNcd : ∀ y ∈ O, ContDiffAt ℝ n N y := by
    intro y hy
    obtain ⟨e, he⟩ := id hy
    have : ContDiffAt ℝ n ContinuousLinearMap.inverse (M y) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact this.comp y hM.contDiffAt
  have hYcd : ∀ y ∈ O, ContDiffAt ℝ n Y y := fun y hy =>
    hZh.contDiffAt.clm_comp (hNcd y hy)
  have hPY : ∀ y ∈ O, ∀ a, P (Y y a) = a := by
    intro y hy a
    have h := ContinuousLinearMap.IsInvertible.self_comp_inverse (f := M y) hy
    exact DFunLike.congr_fun h a
  have hYM : ∀ y ∈ O, ∀ c, Y y (M y c) = Zh y c := by
    intro y hy c
    have h := ContinuousLinearMap.IsInvertible.inverse_comp_self (f := M y) hy
    show Zh y (N y (M y c)) = Zh y c
    rw [show N y (M y c) = c from DFunLike.congr_fun h c]
  -- cut off
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO x₀ hx₀O
  have hr4 : 0 < r / 4 := by linarith
  let χ : ContDiffBump x₀ := ⟨r / 4, r / 2, hr4, by linarith⟩
  have hχ1 : ∀ y ∈ Metric.ball x₀ (r / 4), χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hχsupp : tsupport χ ⊆ O := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrO
  let Yt : E → (ι → ℝ) →L[ℝ] E := fun y => χ y • Y y
  have hYt : ContDiff ℝ n Yt := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact (χ.contDiff.contDiffAt).smul (hYcd y hy)
    · have hy' : y ∉ tsupport χ := fun h => hy (hχsupp h)
      have hev : Yt =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy'] with z hz
        show χ z • Y z = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hball : Metric.ball x₀ (r / 4) ⊆ O :=
    (Metric.ball_subset_ball (by linarith)).trans hrO
  have hYtY : ∀ y ∈ Metric.ball x₀ (r / 4), Yt =ᶠ[𝓝 y] Y := by
    intro y hy
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    simp [Yt, hχ1 z hz]
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ (r / 4) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr4)
  -- the normalized fields commute
  have hcomm : ∀ᶠ x in 𝓝 x₀, ∀ a b, fderiv ℝ Yt x (Yt x a) b = fderiv ℝ Yt x (Yt x b) a := by
    filter_upwards [hinv, hnear] with x hx hxb a b
    have hxO : x ∈ O := hball hxb
    rw [(hYtY x hxb).fderiv_eq, (hYtY x hxb).self_of_nhds, ← sub_eq_zero]
    -- `P` kills the derivative of `Y`
    have hPD : ∀ v w, P (fderiv ℝ Y x v w) = 0 := by
      have hconst : (fun y => P ∘L Y y) =ᶠ[𝓝 x] fun _ => ContinuousLinearMap.id ℝ (ι → ℝ) := by
        filter_upwards [hO.mem_nhds hxO] with y hy
        exact ContinuousLinearMap.ext fun a => hPY y hy a
      have h1 : HasFDerivAt (fun y => P ∘L Y y)
          ((ContinuousLinearMap.compL ℝ (ι → ℝ) E (ι → ℝ) P).comp (fderiv ℝ Y x)) x :=
        (ContinuousLinearMap.compL ℝ (ι → ℝ) E (ι → ℝ) P).hasFDerivAt.comp x
          ((hYcd x hxO).differentiableAt hn0).hasFDerivAt
      have h2 := (h1.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const _ x)
      intro v w
      have := DFunLike.congr_fun (DFunLike.congr_fun h2 v) w
      simpa using this
    -- the bracket lies in the span of the `Z_k x`
    have hYd : ∀ v w, fderiv ℝ Y x v w =
        Zh x (fderiv ℝ N x v w) + fderiv ℝ Zh x v (N x w) := by
      have h := hZh.contDiffAt.differentiableAt hn0 |>.hasFDerivAt.clm_comp
        ((hNcd x hxO).differentiableAt hn0).hasFDerivAt
      intro v w
      rw [h.fderiv]
      simp
    set S := Submodule.span ℝ (range fun k => Z k x) with hS
    have hZhS : ∀ c, Zh x c ∈ S := fun c => by
      rw [hZh_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmem : fderiv ℝ Y x (Y x a) b - fderiv ℝ Y x (Y x b) a ∈ S := by
      rw [hYd, hYd]
      have hB := fderiv_frame_sub_mem_span (fun i => hZd i x) hx (N x a) (N x b)
      have e1 : Y x a = Zh x (N x a) := rfl
      have e2 : Y x b = Zh x (N x b) := rfl
      rw [e1, e2]
      have : Zh x (fderiv ℝ N x (Zh x (N x a)) b) + fderiv ℝ Zh x (Zh x (N x a)) (N x b) -
          (Zh x (fderiv ℝ N x (Zh x (N x b)) a) + fderiv ℝ Zh x (Zh x (N x b)) (N x a)) =
          (Zh x (fderiv ℝ N x (Zh x (N x a)) b) - Zh x (fderiv ℝ N x (Zh x (N x b)) a)) +
          (fderiv ℝ Zh x (Zh x (N x a)) (N x b) - fderiv ℝ Zh x (Zh x (N x b)) (N x a)) := by
        abel
      rw [this]
      exact S.add_mem (S.sub_mem (hZhS _) (hZhS _)) hB
    -- an element of the span killed by `P` is zero
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    rw [← hc]
    have hPc : M x c = 0 := by
      show P (Zh x c) = 0
      rw [hZh_apply, hc, map_sub, hPD, hPD, sub_zero]
    obtain ⟨e, he⟩ := id hxO
    have hc0 : c = 0 := by
      have : (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) c = 0 := by rw [he]; exact hPc
      simpa using this
    simp [hc0]
  have hYZ : ∀ x ∈ Metric.ball x₀ (r / 4), ∀ i, Z i x = Yt x (M x (Pi.single i 1)) := by
    intro x hxb i
    rw [(hYtY x hxb).self_of_nhds, hYM x (hball hxb), hZh_apply]
    simp [Pi.single_apply]
  have hYtZ : ∀ x ∈ Metric.ball x₀ (r / 4), ∀ a, Yt x a = ∑ i, N x a i • Z i x := by
    intro x hxb a
    rw [(hYtY x hxb).self_of_nhds]
    exact hZh_apply x (N x a)
  -- dimension of `ker P`
  have hdim : finrank ℝ (LinearMap.ker (P : E →ₗ[ℝ] (ι → ℝ))) + Fintype.card ι =
      finrank ℝ E := by
    have hsurj : LinearMap.range (P : E →ₗ[ℝ] (ι → ℝ)) = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨Zh x₀ c, hP c⟩
    have := LinearMap.finrank_range_add_finrank_ker (P : E →ₗ[ℝ] (ι → ℝ))
    rw [hsurj, finrank_top, Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨H, hHcd, hHY, hHk, hloc⟩ := exists_firstIntegrals_of_commute (F := F) hn hYt hcomm P
    (fun a => by
      rw [(hYtY x₀ (Metric.mem_ball_self hr4)).self_of_nhds]
      exact hPY x₀ hx₀O a)
  refine ⟨LinearMap.ker (P : E →ₗ[ℝ] (ι → ℝ)), H, hdim, hHcd, ?_, hHk, ?_⟩
  · filter_upwards [hHY, hnear] with x hxY hxb i
    rw [hYZ x hxb i, hxY]
  · intro s hs
    obtain ⟨U, hUs, hUo, hx₀U, hUH, hUG⟩ := hloc (s ∩ Metric.ball x₀ (r / 4))
      (inter_mem hs (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr4)))
    refine ⟨U, fun x hx => (hUs hx).1, hUo, hx₀U, hUH, fun G hGd hGZ x hx => ?_⟩
    refine hUG G hGd (fun y hy a => ?_) x hx
    rw [hYtZ y (hUs hy).2 a, map_sum]
    simp [map_smul, hGZ y hy]

/-- **The theorem of Frobenius for an involutive frame.** Let `Z_i`, `i ∈ ι` (finite), be `C^n`
vector fields (`n ≥ 1`, possibly `∞`) on a finite-dimensional real normed space, linearly
independent at `x₀`, whose Lie brackets near `x₀` lie in the span of the `Z_k`, with
`card ι < dim E`. Then there is a function `H`, `C^n` on a neighbourhood of `x₀`, with
`DH(x) (Z_i x) = 0` near `x₀` and `DH(x₀) ≠ 0`. -/
theorem exists_firstIntegral_of_involutive {n : ℕ∞} (hn : n ≠ 0) {Z : ι → E → E}
    (hZ : ∀ i, ContDiff ℝ n (Z i)) {x₀ : E} (hli : LinearIndependent ℝ fun i => Z i x₀)
    (hinv : ∀ᶠ x in 𝓝 x₀, ∀ i j, VectorField.lieBracket ℝ (Z i) (Z j) x ∈
      Submodule.span ℝ (range fun k => Z k x))
    (hcard : Fintype.card ι < finrank ℝ E) :
    ∃ H : E → ℝ, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ n H x) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ i, fderiv ℝ H x (Z i x) = 0) ∧ fderiv ℝ H x₀ ≠ 0 := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  obtain ⟨K, H, hdim, hHcd, hHZ, hHk, -⟩ :=
    exists_firstIntegrals_of_involutive_subspace (F := ℝ) hn hZ hli hinv
  have hKne : K ≠ ⊥ := by
    intro hK0
    rw [hK0, finrank_bot] at hdim
    omega
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  let k' : K := ⟨k, hkK⟩
  have hk'0 : ‖k'‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h => hk0 (congrArg Subtype.val h)
  obtain ⟨ℓ, -, hℓk⟩ := exists_dual_vector ℝ k' hk'0
  refine ⟨fun x => ℓ (H x), ?_, ?_, ?_⟩
  · filter_upwards [hHcd] with x hx
    exact ℓ.contDiff.contDiffAt.comp x hx
  · filter_upwards [hHcd, hHZ] with x hx hxZ i
    have hd : HasFDerivAt (fun x => ℓ (H x)) (ℓ.comp (fderiv ℝ H x)) x :=
      ℓ.hasFDerivAt.comp x (hx.differentiableAt hn0).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hxZ i, map_zero]
  · intro h0
    have hd : HasFDerivAt (fun x => ℓ (H x)) (ℓ.comp (fderiv ℝ H x₀)) x₀ :=
      ℓ.hasFDerivAt.comp x₀ (hHcd.self_of_nhds.differentiableAt hn0).hasFDerivAt
    have := DFunLike.congr_fun (hd.fderiv.symm.trans h0) k
    rw [ContinuousLinearMap.comp_apply, show fderiv ℝ H x₀ k = k' from hHk k', hℓk] at this
    exact hk'0 (by simpa using this)

end main

end Frobenius
