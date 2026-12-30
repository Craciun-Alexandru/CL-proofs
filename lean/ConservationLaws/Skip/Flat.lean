/-
Functions whose iterated derivatives along a set of vector fields vanish at a point.

Project-independent. Used in the proof of Theorem `dag-thm:skip` (sections/appendix/h-dag.tex)
in place of the flows along the level set of the balances: the paper shows that a function `F`
all of whose iterated derivatives `Z_1 ⋯ Z_k F` along elements `Z_i` of a Lie algebra vanish at
`ϑ_*` vanishes on the level set through `ϑ_*`, using the flows of the `Z_i` as analytic
coordinates. Here the flows are not used. Instead:

* `iterD [Z_1, …, Z_k] H = Z_1 (Z_2 (⋯ (Z_k H)))`, and `IsFlat 𝓑 x₀ H` says that all these
  vanish at `x₀` for fields `Z_i` in the set `𝓑`;
* `IsFlat.mul`: flatness is preserved by multiplication with functions which are smooth near
  `x₀` (Leibniz rule), hence (`IsFlat.fderiv_comb`) by the derivative along any field which is,
  near `x₀`, a combination `∑ a_i Z_i` with smooth coefficients `a_i` and `Z_i ∈ 𝓑`;
* `IsFlat.eq_zero_line`: if `F(ϑ) = Φ(ψ(ϑ), ϑ)`, where `Φ` does not change in the directions of a
  subspace `W`, and the derivative along such a field `Y` with values in `W` moves `ψ` with the
  constant speed `v`, then all derivatives of `t ↦ Φ(ψ(x₀) + t v, x₀)` vanish at `0`; if this
  function is analytic, it vanishes.
-/
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open scoped ContDiff

namespace Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Iterated derivatives along vector fields -/

/-- `iterD [Z_1, …, Z_k] H = Z_1 (Z_2 (⋯ (Z_k H)))`, where `Z H = fun x => DH(x) (Z x)`. -/
noncomputable def iterD : List (E → E) → (E → ℝ) → E → ℝ
  | [], H => H
  | Z :: Zs, H => fun x => fderiv ℝ (iterD Zs H) x (Z x)

@[simp] theorem iterD_nil (H : E → ℝ) : iterD [] H = H := rfl

theorem iterD_cons (Z : E → E) (Zs : List (E → E)) (H : E → ℝ) :
    iterD (Z :: Zs) H = fun x => fderiv ℝ (iterD Zs H) x (Z x) := rfl

theorem iterD_append (Zs Ws : List (E → E)) (H : E → ℝ) :
    iterD (Zs ++ Ws) H = iterD Zs (iterD Ws H) := by
  induction Zs with
  | nil => rfl
  | cons Z Zs ih => rw [List.cons_append, iterD_cons, iterD_cons, ih]

/-- `f` is smooth on a neighbourhood of `x₀`. -/
def SmoothNear (x₀ : E) (f : E → ℝ) : Prop := ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ f x

variable {x₀ : E}

theorem smoothNear_of_contDiff {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : SmoothNear x₀ f :=
  Eventually.of_forall fun _ => hf.contDiffAt

theorem SmoothNear.eventually_differentiableAt {f : E → ℝ} (hf : SmoothNear x₀ f) :
    ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
  hf.mono fun _ hx => hx.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)

theorem SmoothNear.fderiv_apply {f : E → ℝ} (hf : SmoothNear x₀ f) {Z : E → E}
    (hZ : ContDiff ℝ ∞ Z) : SmoothNear x₀ (fun x => fderiv ℝ f x (Z x)) :=
  hf.mono fun _ hx => (hx.fderiv_right (m := ∞) (by simp)).clm_apply hZ.contDiffAt

theorem SmoothNear.mul {f g : E → ℝ} (hf : SmoothNear x₀ f) (hg : SmoothNear x₀ g) :
    SmoothNear x₀ (fun x => f x * g x) :=
  (hf.and hg).mono fun _ hx => hx.1.mul hx.2

theorem SmoothNear.add {f g : E → ℝ} (hf : SmoothNear x₀ f) (hg : SmoothNear x₀ g) :
    SmoothNear x₀ (f + g) :=
  (hf.and hg).mono fun _ hx => hx.1.add hx.2

theorem SmoothNear.congr {f g : E → ℝ} (hf : SmoothNear x₀ f) (hfg : g =ᶠ[𝓝 x₀] f) :
    SmoothNear x₀ g := by
  have h := hfg.eventually_nhds
  filter_upwards [h, hf.eventually_nhds] with x hx hx'
  exact hx'.self_of_nhds.congr_of_eventuallyEq hx

theorem SmoothNear.iterD {H : E → ℝ} (hH : SmoothNear x₀ H) {Zs : List (E → E)}
    (hZs : ∀ Z ∈ Zs, ContDiff ℝ ∞ Z) : SmoothNear x₀ (iterD Zs H) := by
  induction Zs with
  | nil => exact hH
  | cons Z Zs ih =>
    rw [iterD_cons]
    exact (ih fun W hW => hZs W (List.mem_cons_of_mem _ hW)).fderiv_apply
      (hZs Z List.mem_cons_self)

theorem iterD_congr {H₁ H₂ : E → ℝ} (h : H₁ =ᶠ[𝓝 x₀] H₂) (Zs : List (E → E)) :
    iterD Zs H₁ =ᶠ[𝓝 x₀] iterD Zs H₂ := by
  induction Zs with
  | nil => exact h
  | cons Z Zs ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with x hx
    simp only [iterD_cons, hx]

/-- Linearity of `iterD`, near `x₀`. -/
theorem iterD_add {H₁ H₂ : E → ℝ} (h₁ : SmoothNear x₀ H₁) (h₂ : SmoothNear x₀ H₂)
    {Zs : List (E → E)} (hZs : ∀ Z ∈ Zs, ContDiff ℝ ∞ Z) :
    iterD Zs (H₁ + H₂) =ᶠ[𝓝 x₀] iterD Zs H₁ + iterD Zs H₂ := by
  induction Zs with
  | nil => exact EventuallyEq.rfl
  | cons Z Zs ih =>
    have hZs' : ∀ W ∈ Zs, ContDiff ℝ ∞ W := fun W hW => hZs W (List.mem_cons_of_mem _ hW)
    have ih' := (ih hZs').eventually_nhds
    filter_upwards [ih', (h₁.iterD hZs').eventually_differentiableAt,
      (h₂.iterD hZs').eventually_differentiableAt] with x hx hd₁ hd₂
    simp only [iterD_cons, Pi.add_apply]
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hx, fderiv_add hd₁ hd₂]
    rfl

theorem iterD_const_mul (c : ℝ) (H : E → ℝ) (Zs : List (E → E)) :
    iterD Zs (fun x => c * H x) = fun x => c * iterD Zs H x := by
  induction Zs with
  | nil => rfl
  | cons Z Zs ih =>
    rw [iterD_cons, iterD_cons, ih]
    funext x
    have : (fun x => c * iterD Zs H x) = c • iterD Zs H := rfl
    rw [this]
    by_cases hc : c = 0
    · subst hc; simp
    · have := invertibleOfNonzero hc
      rw [fderiv_const_smul_of_invertible]
      rfl

/-! ### Flat functions -/

/-- `H` is flat at `x₀` along the fields of `𝓑`: `Z_1 ⋯ Z_k H (x₀) = 0` for all `Z_i ∈ 𝓑`. -/
def IsFlat (𝓑 : (E → E) → Prop) (x₀ : E) (H : E → ℝ) : Prop :=
  ∀ Zs : List (E → E), (∀ Z ∈ Zs, 𝓑 Z) → iterD Zs H x₀ = 0

variable {𝓑 : (E → E) → Prop}

theorem IsFlat.congr {H₁ H₂ : E → ℝ} (h : IsFlat 𝓑 x₀ H₁) (h12 : H₂ =ᶠ[𝓝 x₀] H₁) :
    IsFlat 𝓑 x₀ H₂ := fun Zs hZs => by
  rw [(iterD_congr h12 Zs).self_of_nhds]
  exact h Zs hZs

theorem IsFlat.eq_zero {H : E → ℝ} (h : IsFlat 𝓑 x₀ H) : H x₀ = 0 := h [] (by simp)

theorem IsFlat.deriv_apply {H : E → ℝ} (h : IsFlat 𝓑 x₀ H) {Z : E → E} (hZ : 𝓑 Z) :
    IsFlat 𝓑 x₀ (fun x => fderiv ℝ H x (Z x)) := fun Zs hZs => by
  have e : (fun x => fderiv ℝ H x (Z x)) = iterD [Z] H := rfl
  rw [e, ← iterD_append]
  exact h _ fun W hW => by
    rcases List.mem_append.mp hW with hW | hW
    · exact hZs W hW
    · rw [List.mem_singleton.mp hW]; exact hZ

theorem IsFlat.add {H₁ H₂ : E → ℝ} (h₁ : IsFlat 𝓑 x₀ H₁) (h₂ : IsFlat 𝓑 x₀ H₂)
    (s₁ : SmoothNear x₀ H₁) (s₂ : SmoothNear x₀ H₂) (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z) :
    IsFlat 𝓑 x₀ (H₁ + H₂) := fun Zs hZs => by
  rw [(iterD_add s₁ s₂ fun Z hZ => h𝓑 Z (hZs Z hZ)).self_of_nhds, Pi.add_apply, h₁ Zs hZs,
    h₂ Zs hZs, add_zero]

theorem isFlat_zero : IsFlat 𝓑 x₀ (fun _ => (0 : ℝ)) := fun Zs _ => by
  have := iterD_const_mul (0 : ℝ) (fun _ => (0 : ℝ)) Zs
  simp only [zero_mul] at this
  rw [this]

theorem IsFlat.sum {ι : Type*} (s : Finset ι) {H : ι → E → ℝ} (h : ∀ i ∈ s, IsFlat 𝓑 x₀ (H i))
    (hs : ∀ i ∈ s, SmoothNear x₀ (H i)) (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z) :
    IsFlat 𝓑 x₀ (fun x => ∑ i ∈ s, H i x) ∧ SmoothNear x₀ (fun x => ∑ i ∈ s, H i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isFlat_zero, smoothNear_of_contDiff contDiff_const⟩
  | insert i s hi ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    have e : (fun x => ∑ j ∈ insert i s, H j x) = H i + fun x => ∑ j ∈ s, H j x := by
      funext x; simp [Finset.sum_insert hi]
    rw [e]
    exact ⟨(h i (Finset.mem_insert_self _ _)).add ih1 (hs i (Finset.mem_insert_self _ _)) ih2 h𝓑,
      (hs i (Finset.mem_insert_self _ _)).add ih2⟩

/-- The functions `∑ a_k · iterD Ws_k H` with `a_k` smooth near `x₀`, up to equality near `x₀`. -/
inductive Gen (𝓑 : (E → E) → Prop) (x₀ : E) (H : E → ℝ) : (E → ℝ) → Prop
  | term (a : E → ℝ) (ha : SmoothNear x₀ a) (Ws : List (E → E)) (hWs : ∀ W ∈ Ws, 𝓑 W) :
      Gen 𝓑 x₀ H (fun x => a x * iterD Ws H x)
  | add {f g : E → ℝ} : Gen 𝓑 x₀ H f → Gen 𝓑 x₀ H g → Gen 𝓑 x₀ H (f + g)
  | congr {f g : E → ℝ} : Gen 𝓑 x₀ H f → g =ᶠ[𝓝 x₀] f → Gen 𝓑 x₀ H g

theorem Gen.smoothNear {H : E → ℝ} (hH : SmoothNear x₀ H) (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z)
    {f : E → ℝ} (hf : Gen 𝓑 x₀ H f) : SmoothNear x₀ f := by
  induction hf with
  | term a ha Ws hWs => exact ha.mul (hH.iterD fun W hW => h𝓑 W (hWs W hW))
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | congr _ hgf ih => exact ih.congr hgf

theorem Gen.eq_zero {H : E → ℝ} (hH : IsFlat 𝓑 x₀ H) {f : E → ℝ} (hf : Gen 𝓑 x₀ H f) :
    f x₀ = 0 := by
  induction hf with
  | term a ha Ws hWs => simp [hH Ws hWs]
  | add _ _ ih1 ih2 => simp [ih1, ih2]
  | congr _ hgf ih => rw [hgf.self_of_nhds, ih]

theorem Gen.deriv_apply {H : E → ℝ} (hH : SmoothNear x₀ H) (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z)
    {f : E → ℝ} (hf : Gen 𝓑 x₀ H f) {Z : E → E} (hZ : 𝓑 Z) :
    Gen 𝓑 x₀ H (fun x => fderiv ℝ f x (Z x)) := by
  induction hf with
  | term a ha Ws hWs =>
    have hWs' : ∀ W ∈ Z :: Ws, 𝓑 W := fun W hW => by
      rcases List.mem_cons.mp hW with rfl | hW
      · exact hZ
      · exact hWs W hW
    refine Gen.congr (Gen.add (Gen.term (fun x => fderiv ℝ a x (Z x))
      (ha.fderiv_apply (h𝓑 Z hZ)) Ws hWs) (Gen.term a ha (Z :: Ws) hWs')) ?_
    filter_upwards [ha.eventually_differentiableAt,
      (hH.iterD fun W hW => h𝓑 W (hWs W hW)).eventually_differentiableAt] with x hx hx'
    have e : (fun x => a x * iterD Ws H x) = a * iterD Ws H := rfl
    simp only [e, Pi.add_apply, iterD_cons]
    rw [fderiv_mul hx hx']
    simp
    ring
  | @add f g hf hg ih1 ih2 =>
    refine Gen.congr (Gen.add ih1 ih2) ?_
    filter_upwards [(hf.smoothNear hH h𝓑).eventually_differentiableAt,
      (hg.smoothNear hH h𝓑).eventually_differentiableAt] with x hx hx'
    simp only [Pi.add_apply]
    rw [fderiv_add hx hx']
    rfl
  | congr _ hgf ih =>
    refine Gen.congr ih ?_
    filter_upwards [hgf.fderiv (𝕜 := ℝ)] with x hx
    rw [hx]

/-- **Leibniz rule for flatness**: the product of a flat function with a function which is
smooth near `x₀` is flat. -/
theorem IsFlat.mul {H a : E → ℝ} (h : IsFlat 𝓑 x₀ H) (hH : SmoothNear x₀ H)
    (ha : SmoothNear x₀ a) (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z) :
    IsFlat 𝓑 x₀ (fun x => a x * H x) := by
  have key : ∀ Ws : List (E → E), (∀ W ∈ Ws, 𝓑 W) →
      Gen 𝓑 x₀ H (iterD Ws fun x => a x * H x) := by
    intro Ws hWs
    induction Ws with
    | nil => exact Gen.term a ha [] (by simp)
    | cons W Ws ih =>
      rw [iterD_cons]
      exact (ih fun V hV => hWs V (List.mem_cons_of_mem _ hV)).deriv_apply hH h𝓑
        (hWs W List.mem_cons_self)
  exact fun Ws hWs => (key Ws hWs).eq_zero h

/-- **Flatness along combinations of the fields**: if `H` is flat and smooth near `x₀`, and
near `x₀` the field `Y` is `∑ a_i Z_i` with `a_i` smooth near `x₀` and `Z_i ∈ 𝓑`, then
`Y H` is flat. -/
theorem IsFlat.fderiv_comb {ι : Type*} [Fintype ι] {H : E → ℝ} (h : IsFlat 𝓑 x₀ H)
    (hH : SmoothNear x₀ H) (h𝓑 : ∀ Z, 𝓑 Z → ContDiff ℝ ∞ Z) {a : ι → E → ℝ}
    (ha : ∀ i, SmoothNear x₀ (a i)) {Z : ι → E → E} (hZ : ∀ i, 𝓑 (Z i)) {Y : E → E}
    (hY : ∀ᶠ x in 𝓝 x₀, Y x = ∑ i, a i x • Z i x) :
    IsFlat 𝓑 x₀ (fun x => fderiv ℝ H x (Y x)) := by
  have hs := IsFlat.sum (𝓑 := 𝓑) (x₀ := x₀) Finset.univ
    (H := fun i x => a i x * fderiv ℝ H x (Z i x))
    (fun i _ => (h.deriv_apply (hZ i)).mul (hH.fderiv_apply (h𝓑 _ (hZ i))) (ha i) h𝓑)
    (fun i _ => (ha i).mul (hH.fderiv_apply (h𝓑 _ (hZ i)))) h𝓑
  refine hs.1.congr ?_
  filter_upwards [hY] with x hx
  rw [hx, map_sum]
  simp [map_smul, smul_eq_mul]

/-! ### Moving along a field with constant speed -/

section line

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The iterated partial derivatives `∂_v^n Φ` in the first variable. -/
noncomputable def partialIter (Φ : P × E → ℝ) (v : P) : ℕ → P × E → ℝ
  | 0 => Φ
  | n + 1 => fun q => fderiv ℝ (partialIter Φ v n) q (v, 0)

theorem contDiff_partialIter {Φ : P × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (v : P) (n : ℕ) :
    ContDiff ℝ ∞ (partialIter Φ v n) := by
  induction n with
  | zero => exact hΦ
  | succ n ih =>
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialIter_invariant {Φ : P × E → ℝ} (W : Submodule ℝ E)
    (hW : ∀ p θ, ∀ τ ∈ W, Φ (p, θ + τ) = Φ (p, θ)) (v : P) (n : ℕ) :
    ∀ p θ, ∀ τ ∈ W, partialIter Φ v n (p, θ + τ) = partialIter Φ v n (p, θ) := by
  induction n with
  | zero => exact hW
  | succ n ih =>
    intro p θ τ hτ
    have hfun : (fun q : P × E => partialIter Φ v n (q + (0, τ))) = partialIter Φ v n := by
      funext q
      obtain ⟨p', θ'⟩ := q
      simp only [Prod.mk_add_mk, add_zero]
      exact ih p' θ' τ hτ
    show fderiv ℝ (partialIter Φ v n) (p, θ + τ) (v, 0)
      = fderiv ℝ (partialIter Φ v n) (p, θ) (v, 0)
    have e : ((p, θ + τ) : P × E) = (p, θ) + (0, τ) := by simp
    rw [e, ← fderiv_comp_add_right, hfun]

/-- A differentiable function which does not change in the direction `w` has derivative `0` in
this direction. -/
theorem fderiv_eq_zero_of_invariant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {q w : F} (hf : DifferentiableAt ℝ f q) (hinv : ∀ s : ℝ, f (q + s • w) = f q) :
    fderiv ℝ f q w = 0 := by
  have h1 : HasDerivAt (fun s : ℝ => f (q + s • w)) (fderiv ℝ f q w) 0 := by
    have hl : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
      have := HasDerivAt.add (hasDerivAt_const (0 : ℝ) q)
        (HasDerivAt.smul_const (hasDerivAt_id' (x := (0 : ℝ))) w)
      convert this using 1
      simp
    have h0 : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    exact h0.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun s : ℝ => f (q + s • w)) 0 0 := by
    have : (fun s : ℝ => f (q + s • w)) = fun _ => f q := funext hinv
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

/-- **The chain rule along a field with constant speed.** -/
theorem fderiv_partialIter_comp {Φ : P × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (W : Submodule ℝ E)
    (hW : ∀ p θ, ∀ τ ∈ W, Φ (p, θ + τ) = Φ (p, θ)) {ψ : E → P} (hψ : ContDiff ℝ ∞ ψ) (v : P)
    (n : ℕ) {θ : E} {y : E} (hyW : y ∈ W) (hyv : fderiv ℝ ψ θ y = v) :
    fderiv ℝ (fun θ => partialIter Φ v n (ψ θ, θ)) θ y = partialIter Φ v (n + 1) (ψ θ, θ) := by
  have hd : DifferentiableAt ℝ (partialIter Φ v n) (ψ θ, θ) :=
    ((contDiff_partialIter hΦ v n).differentiable (by simp)) _
  have hψd : DifferentiableAt ℝ ψ θ := (hψ.differentiable (by simp)) θ
  have hchain : HasFDerivAt (fun θ => partialIter Φ v n (ψ θ, θ))
      ((fderiv ℝ (partialIter Φ v n) (ψ θ, θ)).comp
        ((fderiv ℝ ψ θ).prod (ContinuousLinearMap.id ℝ E))) θ :=
    HasFDerivAt.comp (g := partialIter Φ v n) (f := fun θ => (ψ θ, θ)) θ hd.hasFDerivAt
      (hψd.hasFDerivAt.prodMk (hasFDerivAt_id θ))
  rw [hchain.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, hyv]
  have hsplit : ((v, y) : P × E) = (v, 0) + (0, y) := by simp
  rw [hsplit, map_add]
  have hz : fderiv ℝ (partialIter Φ v n) (ψ θ, θ) (0, y) = 0 := by
    refine fderiv_eq_zero_of_invariant hd fun s => ?_
    have : ((ψ θ, θ) : P × E) + s • ((0 : P), y) = (ψ θ, θ + s • y) := by simp
    rw [this]
    exact partialIter_invariant W hW v n _ _ _ (W.smul_mem s hyW)
  rw [hz, add_zero]
  rfl

/-- The derivatives of `t ↦ Φ(c + t v, θ)` are the `∂_v^n Φ`. -/
theorem iteratedDeriv_line {Φ : P × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (v c : P) (θ : E) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Φ (c + t • v, θ)) = fun t => partialIter Φ v n (c + t • v, θ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : DifferentiableAt ℝ (partialIter Φ v n) (c + t • v, θ) :=
      ((contDiff_partialIter hΦ v n).differentiable (by simp)) _
    have hl : HasDerivAt (fun s : ℝ => ((c + s • v, θ) : P × E)) (v, 0) t := by
      have h1 : HasDerivAt (fun s : ℝ => c + s • v) v t := by
        have := HasDerivAt.add (hasDerivAt_const t c)
          (HasDerivAt.smul_const (hasDerivAt_id' (x := t)) v)
        convert this using 1
        simp
      exact h1.prodMk (hasDerivAt_const t θ)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hl).deriv

/-- A real-analytic function on `ℝ` all of whose derivatives vanish at `0` is zero. -/
theorem eq_zero_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (h : ∀ n, iteratedDeriv n f 0 = 0) (t : ℝ) : f t = 0 := by
  have hp := AnalyticAt.hasFPowerSeriesAt (hf 0 (mem_univ _))
  have hz : FormalMultilinearSeries.ofScalars ℝ
      (fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)) = 0 := by
    ext n
    simp [h n]
  rw [hz] at hp
  have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
    hp.eventually_eq_zero (mem_univ t)
  simpa using this

/-- **Flat functions of moving points.** Let `F(θ) = Φ(ψ(θ), θ)`, where `Φ` is smooth and does
not change in the directions of the subspace `W`, and let `F` be flat at `x₀` along `𝓑`. Let
`Y` be a field whose derivative preserves flatness of functions smooth near `x₀` (for example a
combination of fields of `𝓑` with coefficients smooth near `x₀`, `IsFlat.fderiv_comb`), which
takes values in `W` and moves `ψ` with the constant speed `v` near `x₀`. If `p ↦ Φ(p, x₀)` is
analytic, then `Φ(ψ(x₀) + t v, x₀) = 0` for all `t`. -/
theorem IsFlat.eq_zero_line {Φ : P × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (W : Submodule ℝ E)
    (hW : ∀ p θ, ∀ τ ∈ W, Φ (p, θ + τ) = Φ (p, θ)) {ψ : E → P} (hψ : ContDiff ℝ ∞ ψ)
    (hF : IsFlat 𝓑 x₀ (fun θ => Φ (ψ θ, θ))) (v : P) {Y : E → E}
    (hYflat : ∀ H, IsFlat 𝓑 x₀ H → SmoothNear x₀ H → IsFlat 𝓑 x₀ (fun x => fderiv ℝ H x (Y x)))
    (hYW : ∀ᶠ x in 𝓝 x₀, Y x ∈ W ∧ fderiv ℝ ψ x (Y x) = v)
    (hΦa : AnalyticOnNhd ℝ (fun p => Φ (p, x₀)) univ) (t : ℝ) :
    Φ (ψ x₀ + t • v, x₀) = 0 := by
  have hsm : ∀ n, SmoothNear x₀ (fun θ => partialIter Φ v n (ψ θ, θ)) := fun n =>
    smoothNear_of_contDiff ((contDiff_partialIter hΦ v n).comp (hψ.prodMk contDiff_id))
  have hflat : ∀ n, IsFlat 𝓑 x₀ (fun θ => partialIter Φ v n (ψ θ, θ)) := by
    intro n
    induction n with
    | zero => exact hF
    | succ n ih =>
      refine (hYflat _ ih (hsm n)).congr ?_
      filter_upwards [hYW] with x hx
      exact (fderiv_partialIter_comp hΦ W hW hψ v n hx.1 hx.2).symm
  have hline : AnalyticOnNhd ℝ (fun s : ℝ => Φ (ψ x₀ + s • v, x₀)) univ := fun s _ =>
    (hΦa _ (mem_univ _)).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  refine eq_zero_of_iteratedDeriv_eq_zero hline (fun n => ?_) t
  rw [iteratedDeriv_line hΦ v (ψ x₀) x₀ n]
  simpa using (hflat n).eq_zero

end line

end Flat

end ConservationLaws
