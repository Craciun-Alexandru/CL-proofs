/-
Lemma TS of the blueprint `polynomial`, parts (b)–(d): the two-scale lift.

Paper: `sections/appendix/c2-analytic.tex`, Section `an-fast`, equation (7) and the paragraph
"Freezing the slow parameters" ("smooth combinations give the desired sections").

Main result: `TwoScale.eventually_le_lieDim_zField`. For the fields
`Z^T_k(v, y) = (P_k(v, y), T Q_k(v, y))`, if the auxiliary (frozen) system at `y₀` has a fast
frame at `v₀`, its vertical space `E(v₀, y)` has constant dimension near `y₀`, and smooth fields
`T_j` on `Y` take values in `E(v₀, ·)` near `y₀`, then for all small `T ≠ 0`
`dim V + dim ev_{y₀} Lie{T_j} ≤ dim ev_{(v₀, y₀)} Lie{Z^T}`.

Proof (blueprint): fast-frame words `F_i`; with `Δ` the determinant of their fast parts and the
adjugate, the fields `Û = (0, Δ g_U - Σ (adj M f_U)_i g_{F_i})` are jointly smooth in `(T, p)`,
for `T ≠ 0` smooth combinations of words of `Z^T` (Cramer), and at `T = 0` vertical; the
vertical space at `y₀` is spanned by their values (`lieEval_le_of_frame` gives the smooth
coefficients of the `T_j`); lower semicontinuity in `T` (`eventually_lieDim_le`) concludes.
No inner product is used. The finite-dimensional helpers (`contDiff_det`, `contDiff_adjugate`,
`sum_adjugate_mulVec_smul`, `exists_dual_of_linearIndependent`) are general.
-/
import ConservationLaws.Poly.TwoScaleWords
import ConservationLaws.Lift
import ConservationLaws.FieldLemmas

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace TwoScale

open Set Module VectorField Filter
open scoped Topology ContDiff Matrix

/-! ### Helpers: smoothness of determinants and adjugates, Cramer, finite sums in `LocSpan` -/

section helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : Type*} [Fintype n]
  [DecidableEq n]

theorem contDiff_det {M : X → Matrix n n ℝ} (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) :
    ContDiff ℝ ∞ fun x => (M x).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h _ _)

theorem contDiff_adjugate {M : X → Matrix n n ℝ} (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j)
    (i j : n) : ContDiff ℝ ∞ fun x => (M x).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det fun k l => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact h _ _

theorem contDiff_mulVec {M : X → Matrix n n ℝ} {u : X → n → ℝ}
    (h : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) (hu : ∀ i, ContDiff ℝ ∞ fun x => u x i) (i : n) :
    ContDiff ℝ ∞ fun x => (M x *ᵥ u x) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ => (h i j).mul (hu j)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Cramer's rule, vector form.** If `M` is the matrix of the vectors `u j` in the basis `b`,
then `∑ i (adj M · b(x))_i u_i = det M • x`. -/
theorem sum_adjugate_mulVec_smul (b : Basis n ℝ V) (u : n → V) (x : V) :
    ∑ i, ((b.toMatrix u).adjugate *ᵥ ⇑(b.repr x)) i • u i = (b.toMatrix u).det • x := by
  rw [b.ext_elem_iff]
  intro k
  have h1 : b.repr (∑ i, ((b.toMatrix u).adjugate *ᵥ ⇑(b.repr x)) i • u i) k
      = (b.toMatrix u *ᵥ ((b.toMatrix u).adjugate *ᵥ ⇑(b.repr x))) k := by
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Basis.toMatrix_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul]
  rfl

end helpers

/-- A finite sum of smooth multiples of elements of `Lie{B}` is in `LocSpan B U`. -/
theorem locSpan_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J κ : Type*}
    [Nonempty J] {B : J → E → E} {U : Set E} (s : Finset κ) {ψ : κ → E → ℝ} {Z : κ → E → E}
    (hψ : ∀ k, ContDiffOn ℝ ∞ (ψ k) U) (hZ : ∀ k, LieSpan B (Z k)) {Y : E → E}
    (h : ∀ θ ∈ U, Y θ = ∑ k ∈ s, ψ k θ • Z k θ) : LocSpan B U Y := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    obtain ⟨j⟩ := ‹Nonempty J›
    refine .of (ψ := fun _ => 0) contDiffOn_const (LieSpan.gen j) fun θ hθ => ?_
    rw [h θ hθ]; simp
  | insert k s hk ih =>
    refine .add (.of (hψ k) (hZ k) fun θ _ => rfl) (ih (Y := fun θ => ∑ k ∈ s, ψ k θ • Z k θ)
      fun _ _ => rfl) fun θ hθ => ?_
    rw [h θ hθ, Finset.sum_insert hk]

/-- From a family in a finite-dimensional space, extract a linearly independent subfamily
indexed by `Fin` of the dimension of the span, with the same span. -/
theorem exists_fin_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} (u : ι → V) :
    ∃ F : Fin (finrank ℝ (Submodule.span ℝ (range u))) → ι, LinearIndependent ℝ (u ∘ F) ∧
      Submodule.span ℝ (range (u ∘ F)) = Submodule.span ℝ (range u) := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (range u)
  have : Fintype b := hbli.setFinite.fintype
  have hcard : Fintype.card b = finrank ℝ (Submodule.span ℝ (range u)) := by
    rw [← hbspan]
    have := finrank_span_eq_card hbli
    rw [Subtype.range_coe] at this
    exact this.symm
  let e : b ≃ Fin _ := Fintype.equivFinOfCardEq hcard
  choose F hF using fun k => hbsub (e.symm k).2
  have hcomp : u ∘ F = ((↑) : b → V) ∘ e.symm := funext fun k => hF k
  refine ⟨F, ?_, ?_⟩
  · rw [hcomp]; exact hbli.comp _ e.symm.injective
  · rw [hcomp, range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe, hbspan]

theorem contDiff_linearMap_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : Y →ₗ[ℝ] ℝ) {f : X → Y} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => L (f x) :=
  (LinearMap.toContinuousLinearMap L).contDiff.comp hf

section frame

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A linearly independent family has a dual family of linear forms. -/
theorem exists_dual_of_linearIndependent {r : ℕ} {u : Fin r → Y} (hli : LinearIndependent ℝ u) :
    ∃ μ : Y →ₗ[ℝ] (Fin r → ℝ), ∀ l, μ (u l) = Pi.single l 1 := by
  classical
  let f : Submodule.span ℝ (range u) →ₗ[ℝ] (Fin r → ℝ) := (Finsupp.lcoeFun).comp hli.repr
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨g, fun l => ?_⟩
  have := LinearMap.congr_fun hg ⟨u l, Submodule.subset_span ⟨l, rfl⟩⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
  rw [this]
  have e := hli.repr_eq_single l ⟨u l, Submodule.subset_span ⟨l, rfl⟩⟩ rfl
  simp only [f, LinearMap.coe_comp, Function.comp_apply, e, Finsupp.lcoeFun_apply,
    Finsupp.coe_single]

theorem map_sum_smul_eq_mulVec {r : ℕ} (μ : Y →ₗ[ℝ] (Fin r → ℝ)) (u : Fin r → Y)
    (c : Fin r → ℝ) : μ (∑ l, c l • u l) = (Matrix.of fun k l => μ (u l) k) *ᵥ c := by
  funext k
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Sections of a distribution of constant rank** (proof of Lemma TS (c)). Let `E y` be
subspaces of `Y` of constant dimension `r` near `y₀`, spanned near `y₀` by values of the smooth
fields `h_1, …, h_r` (linearly independent at `y₀`). Then smooth fields `T_j` with values in
`E` near `y₀` satisfy `ev_{y₀} Lie{T_j} ⊆ ev_{y₀} Lie{h_l}` (the zero field is added to the
generators to cover `r = 0`). -/
theorem lieEval_le_of_frame {r : ℕ} {h : Fin r → Y → Y} (hh : ∀ l, ContDiff ℝ ∞ (h l)) {J : Type*}
    {Tf : J → Y → Y} (hT : ∀ j, ContDiff ℝ ∞ (Tf j)) {E : Y → Submodule ℝ Y} {y₀ : Y}
    (hli : LinearIndependent ℝ fun l => h l y₀)
    (hE : ∀ᶠ y in 𝓝 y₀, finrank ℝ (E y) = r ∧ (∀ l, h l y ∈ E y) ∧ ∀ j, Tf j y ∈ E y) :
    lieEval Tf y₀ ≤ lieEval (fun o : Option (Fin r) => o.elim 0 h) y₀ := by
  classical
  obtain ⟨μ, hμ⟩ := exists_dual_of_linearIndependent hli
  set G : Y → Matrix (Fin r) (Fin r) ℝ := fun y => Matrix.of fun k l => μ (h l y) k with hG
  have hGs : ∀ k l, ContDiff ℝ ∞ fun y => G y k l := fun k l =>
    contDiff_linearMap_comp ((LinearMap.proj k).comp μ) (hh l)
  have hG0 : (G y₀).det ≠ 0 := by
    have : G y₀ = 1 := by
      ext k l
      simp only [hG, Matrix.of_apply, hμ, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]; exact one_ne_zero
  have hdet : ∀ᶠ y in 𝓝 y₀, (G y).det ≠ 0 :=
    (contDiff_det hGs).continuous.continuousAt.eventually_ne hG0
  obtain ⟨U, hUsub, hUo, hy₀⟩ := eventually_nhds_iff.mp (hE.and hdet)
  have hB : ∀ o : Option (Fin r), ContDiff ℝ ∞ (o.elim 0 h) := by
    rintro (_ | l)
    · exact contDiff_const
    · exact hh l
  refine TwoScale.lieEval_le_of_locSpan hB hUo (fun j => ?_) hy₀
  refine locSpan_sum (B := fun o : Option (Fin r) => o.elim 0 h) Finset.univ
    (ψ := fun l y => ((G y).det)⁻¹ * ((G y).adjugate *ᵥ μ (Tf j y)) l) (Z := h)
    (fun l => ?_) (fun l => LieSpan.gen (some l)) fun y hy => ?_
  · refine ((contDiff_det hGs).contDiffOn.inv fun y hy => (hUsub y hy).2).mul ?_
    exact (contDiff_mulVec (M := fun y => (G y).adjugate) (contDiff_adjugate hGs) (fun k => contDiff_linearMap_comp ((LinearMap.proj k).comp μ)
      (hT j)) l).contDiffOn
  obtain ⟨⟨hr, hhE, hTE⟩, hd⟩ := hUsub y hy
  have hmu : ∀ c : Fin r → ℝ, μ (∑ l, c l • h l y) = G y *ᵥ c := fun c =>
    map_sum_smul_eq_mulVec μ (fun l => h l y) c
  have hadj : ∀ c : Fin r → ℝ, (G y).adjugate *ᵥ (G y *ᵥ c) = (G y).det • c := fun c => by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hliy : LinearIndependent ℝ fun l => h l y := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have h1 := hadj c
    rw [← hmu c, hc, map_zero, Matrix.mulVec_zero] at h1
    intro l
    have := congr_fun h1 l
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hd
  have hspan : Submodule.span ℝ (range fun l => h l y) = E y := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨l, rfl⟩; exact hhE l
    · rw [finrank_span_eq_card hliy, Fintype.card_fin, hr]
  have hmem := hTE j
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hcoef : ∀ l, c l = ((G y).det)⁻¹ * ((G y).adjugate *ᵥ μ (Tf j y)) l := by
    intro l
    rw [← hc, hmu, hadj]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc Tf j y = ∑ l, c l • h l y := hc.symm
    _ = _ := Finset.sum_congr rfl fun l _ => by rw [hcoef l]

end frame

section main

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {I : Type*}
  {P : I → V × Y → V} {Q : I → V × Y → Y}

/-- The vertical space `E(v, y) = {η : (0, η) ∈ ev_{(v,0)} Lie{A^y}}` of the auxiliary system. -/
noncomputable def vertSp (P : I → V × Y → V) (Q : I → V × Y → Y) (v : V) (y : Y) : Submodule ℝ Y :=
  (lieEval (auxField P Q y) (v, 0)).comap (LinearMap.inr ℝ V Y)

theorem contDiff_auxField (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hQ : ∀ k, ContDiff ℝ ∞ (Q k)) (y : Y)
    (k : I) : ContDiff ℝ ∞ (auxField P Q y k) := by
  have hc : ContDiff ℝ ∞ fun q : V × Y => (q.1, y) := contDiff_fst.prodMk contDiff_const
  exact ((hP k).comp hc).prodMk ((hQ k).comp hc)

theorem contDiff_zField (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hQ : ∀ k, ContDiff ℝ ∞ (Q k)) (T : ℝ)
    (k : I) : ContDiff ℝ ∞ (zField P Q T k) :=
  (hP k).prodMk (contDiff_const.smul (hQ k))

/-- **Lemma TS (two-scale lift)** of the blueprint `polynomial`; paper: Section `an-fast`,
equation (7) and the paragraph "Freezing the slow parameters".
Let `Z^T_k(v, y) = (P_k(v, y), T Q_k(v, y))` and let `A^y` be the auxiliary system. Assume at
`(v₀, y₀)`: (1) the `V`-components of `ev_{(v₀,0)} Lie{A^{y₀}}` exhaust `V`; (2) the dimension
of the vertical space `E(v₀, y)` is constant near `y₀`; (3) the smooth fields `T_j` on `Y` take
values in `E(v₀, y)` near `y₀`. Then for all small `T ≠ 0`,
`dim V + dim ev_{y₀} Lie{T_j} ≤ dim ev_{(v₀,y₀)} Lie{Z^T}`. -/
theorem eventually_le_lieDim_zField [Nonempty I] (hP : ∀ k, ContDiff ℝ ∞ (P k))
    (hQ : ∀ k, ContDiff ℝ ∞ (Q k)) {v₀ : V} {y₀ : Y}
    (hfast : ∀ a : V, ∃ η : Y, (a, η) ∈ lieEval (auxField P Q y₀) (v₀, 0))
    (hdim : ∀ᶠ y in 𝓝 y₀, finrank ℝ (vertSp P Q v₀ y) = finrank ℝ (vertSp P Q v₀ y₀))
    {J : Type*} {Tf : J → Y → Y} (hT : ∀ j, ContDiff ℝ ∞ (Tf j))
    (hTE : ∀ᶠ y in 𝓝 y₀, ∀ j, Tf j y ∈ vertSp P Q v₀ y) :
    ∀ᶠ T in 𝓝 (0 : ℝ), T ≠ 0 →
      finrank ℝ V + lieDim Tf y₀ ≤ lieDim (zField P Q T) (v₀, y₀) := by
  classical
  -- (a) the words are split
  choose f g hf hg hW hA using fun w : {w : List I // w ≠ []} => isSplit_word hP hQ w.1 w.2
  have hW' : ∀ (w : {w : List I // w ≠ []}) T p,
      word (zField P Q T) w.1 p = (f w (T, p), T • g w (T, p)) := fun w T p => hW w T p
  have hA' : ∀ (w : {w : List I // w ≠ []}) y q,
      word (auxField P Q y) w.1 q = (f w (0, (q.1, y)), g w (0, (q.1, y))) := fun w y q => hA w y q
  clear hW hA
  set x₀ : ℝ × (V × Y) := (0, (v₀, y₀)) with hx₀
  have hauxs := contDiff_auxField hP hQ
  -- (b) a fast frame of words
  have hspanV : Submodule.span ℝ (range fun w => f w x₀) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨η, hη⟩ := hfast a
    rw [lieEval_eq_span_word (hauxs y₀)] at hη
    have := Submodule.mem_map_of_mem (f := LinearMap.fst ℝ V Y) hη
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw⟩, by rw [LinearMap.fst_apply, hA' ⟨w, hw⟩ y₀ (v₀, 0)]⟩
  set n := finrank ℝ V with hn
  obtain ⟨F, hFli, hFspan⟩ :
      ∃ F : Fin n → {w : List I // w ≠ []}, LinearIndependent ℝ (fun i => f (F i) x₀) ∧
        Submodule.span ℝ (range fun i => f (F i) x₀) = ⊤ := by
    obtain ⟨F, hFli, hFspan⟩ := exists_fin_linearIndependent fun w => f w x₀
    have e : finrank ℝ (Submodule.span ℝ (range fun w => f w x₀)) = n := by
      rw [hspanV, finrank_top]
    have hli := hFli.comp _ (Fin.cast_injective e.symm)
    exact ⟨F ∘ Fin.cast e.symm, hli, hli.span_eq_top_of_card_eq_finrank' (by simp [hn])⟩
  -- the fast-frame matrix, its determinant, Cramer coefficients, and the fields `Û`
  set bV := Module.finBasis ℝ V with hbV
  set M : ℝ × (V × Y) → Matrix (Fin n) (Fin n) ℝ := fun x => bV.toMatrix fun j => f (F j) x
    with hM
  have hMs : ∀ i j, ContDiff ℝ ∞ fun x => M x i j := fun i j => by
    simp only [hM, Basis.toMatrix_apply]
    exact contDiff_linearMap_comp (bV.coord i) (hf (F j))
  set Δ : ℝ × (V × Y) → ℝ := fun x => (M x).det with hΔ
  have hΔs : ContDiff ℝ ∞ Δ := contDiff_det hMs
  have hΔ0 : Δ x₀ ≠ 0 := by
    have := (Basis.is_basis_iff_det bV).mp ⟨hFli, hFspan⟩
    rw [Basis.det_apply] at this
    exact this.ne_zero
  set c : {w : List I // w ≠ []} → ℝ × (V × Y) → Fin n → ℝ :=
    fun w x => (M x).adjugate *ᵥ ⇑(bV.repr (f w x)) with hc
  have hcs : ∀ w i, ContDiff ℝ ∞ fun x => c w x i := fun w i =>
    contDiff_mulVec (M := fun x => (M x).adjugate) (contDiff_adjugate hMs)
      (fun k => contDiff_linearMap_comp (bV.coord k) (hf w)) i
  have hcram : ∀ w x, ∑ i, c w x i • f (F i) x = Δ x • f w x := fun w x =>
    sum_adjugate_mulVec_smul bV _ _
  set Uh : {w : List I // w ≠ []} → ℝ × (V × Y) → Y :=
    fun w x => Δ x • g w x - ∑ i, c w x i • g (F i) x with hUh
  have hUhs : ∀ w, ContDiff ℝ ∞ (Uh w) := fun w =>
    (hΔs.smul (hg w)).sub (ContDiff.sum fun i _ => (hcs w i).smul (hg (F i)))
  -- (c) the values of `Û` at `T = 0` are vertical, and span the vertical space at `y₀`
  have hc1 : ∀ w y, Uh w (0, (v₀, y)) ∈ vertSp P Q v₀ y := by
    intro w y
    have key : ((0 : V), Uh w (0, (v₀, y))) = Δ (0, (v₀, y)) • word (auxField P Q y) w.1 (v₀, 0)
        - ∑ i, c w (0, (v₀, y)) i • word (auxField P Q y) (F i).1 (v₀, 0) := by
      simp only [hA']
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_sum]
        rw [hcram, sub_self]
      · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_sum, hUh]
    show LinearMap.inr ℝ V Y _ ∈ lieEval _ _
    rw [LinearMap.inr_apply, key]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ ((lieSpan_word _ w.2).mem_lieEval _))
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ ((lieSpan_word _ (F i).2).mem_lieEval _))
  have hc2 : Submodule.span ℝ (range fun w => Uh w x₀) = vertSp P Q v₀ y₀ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨w, rfl⟩; exact hc1 w y₀
    · intro η hη
      let Φ : V × Y →ₗ[ℝ] Y := Δ x₀ • LinearMap.snd ℝ V Y - ∑ i, (((LinearMap.proj i).comp
        ((M x₀).adjugate.mulVecLin.comp (bV.equivFun.toLinearMap.comp
          (LinearMap.fst ℝ V Y)))).smulRight (g (F i) x₀))
      have hΦ : ∀ a b, Φ (a, b)
          = Δ x₀ • b - ∑ i, ((M x₀).adjugate *ᵥ ⇑(bV.repr a)) i • g (F i) x₀ := by
        intro a b; simp [Φ]
      have hmem : ((0 : V), η) ∈ lieEval (auxField P Q y₀) (v₀, 0) := hη
      rw [lieEval_eq_span_word (hauxs y₀)] at hmem
      have h2 := Submodule.mem_map_of_mem (f := Φ) hmem
      rw [Submodule.map_span] at h2
      have h3 : Φ (0, η) = Δ x₀ • η := by rw [hΦ]; simp
      rw [h3] at h2
      have h4 : Submodule.span ℝ (Φ '' {v | ∃ w : List I, w ≠ [] ∧
            word (auxField P Q y₀) w (v₀, 0) = v})
          ≤ Submodule.span ℝ (range fun w => Uh w x₀) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        refine ⟨⟨w, hw⟩, ?_⟩
        rw [hA' ⟨w, hw⟩ y₀ (v₀, 0), hΦ]
      have := Submodule.smul_mem _ (Δ x₀)⁻¹ (h4 h2)
      rwa [smul_smul, inv_mul_cancel₀ hΔ0, one_smul] at this
  -- words `U_l` whose `Û` form a basis of the vertical space at `y₀`
  obtain ⟨r, Ul, hUli, hr'⟩ : ∃ (r : ℕ) (Ul : Fin r → {w : List I // w ≠ []}),
      LinearIndependent ℝ (fun l => Uh (Ul l) x₀) ∧ finrank ℝ (vertSp P Q v₀ y₀) = r := by
    obtain ⟨Ul, hUli, -⟩ := exists_fin_linearIndependent fun w => Uh w x₀
    exact ⟨_, Ul, hUli, by rw [hc2]⟩
  set h : Fin r → Y → Y := fun l y => Uh (Ul l) (0, (v₀, y)) with hh
  have hι : ContDiff ℝ ∞ fun y : Y => ((0 : ℝ), (v₀, y)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hhs : ∀ l, ContDiff ℝ ∞ (h l) := fun l => (hUhs (Ul l)).comp hι
  have hYle : lieEval Tf y₀ ≤ lieEval (fun o : Option (Fin r) => o.elim 0 h) y₀ := by
    refine lieEval_le_of_frame hhs hT (E := vertSp P Q v₀) hUli ?_
    filter_upwards [hdim, hTE] with y hy1 hy2
    exact ⟨hy1.trans hr', fun l => hc1 _ y, hy2⟩
  -- (d) the family `F_i^T, Û_l^T`, jointly smooth in `(T, p)`
  let uh : Option (Fin r) → ℝ × (V × Y) → Y := fun o x => o.elim 0 fun l => Uh (Ul l) x
  have huhs : ∀ o, ContDiff ℝ ∞ (uh o) := by
    rintro (_ | l)
    · exact contDiff_const
    · exact hUhs (Ul l)
  let Wf : ℝ → Fin n ⊕ Option (Fin r) → V × Y → V × Y := fun T k =>
    Sum.elim (fun i => word (zField P Q T) (F i).1) (fun o p => ((0 : V), uh o (T, p))) k
  have hWs : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (V × Y) => Wf q.1 k q.2 := by
    rintro (i | o)
    · have e : (fun q : ℝ × (V × Y) => Wf q.1 (Sum.inl i) q.2)
          = fun q => (f (F i) q, q.1 • g (F i) q) := by
        funext q; exact hW' (F i) q.1 q.2
      rw [e]; exact (hf _).prodMk (contDiff_fst.smul (hg _))
    · exact contDiff_const.prodMk (huhs o)
  have hlsc := eventually_lieDim_le (W := Wf) hWs 0 (v₀, y₀)
  -- for `T ≠ 0` the family is in the `LocSpan` of the words of `Z^T` (Cramer)
  have hzs := contDiff_zField hP hQ
  have hle : ∀ T : ℝ, T ≠ 0 → lieEval (Wf T) (v₀, y₀) ≤ lieEval (zField P Q T) (v₀, y₀) := by
    intro T hT0
    have e1 : ∀ (a : ℝ) (v : Y), (T⁻¹ * a) • (T • v) = a • v := by
      intro a v; rw [smul_smul]; congr 1; field_simp
    have hcT : ContDiff ℝ ∞ fun p : V × Y => (T, p) := contDiff_const.prodMk contDiff_id
    refine lieEval_le_of_locSpan (hzs T) isOpen_univ (fun k => ?_) (mem_univ _)
    rcases k with i | (_ | l)
    · exact .of (ψ := fun _ => 1) contDiffOn_const (lieSpan_word _ (F i).2)
        fun p _ => (one_smul _ _).symm
    · exact locSpan_sum (∅ : Finset Unit) (ψ := fun _ _ => 0)
        (Z := fun _ => zField P Q T (Classical.arbitrary I)) (fun _ => contDiffOn_const)
        (fun _ => LieSpan.gen _) fun p _ => by simp [Wf, uh]
    · refine locSpan_sum (Finset.univ : Finset (Option (Fin n)))
        (ψ := fun o p => o.elim (T⁻¹ * Δ (T, p)) fun i => -(T⁻¹ * c (Ul l) (T, p) i))
        (Z := fun o => o.elim (word (zField P Q T) (Ul l).1) fun i => word (zField P Q T) (F i).1)
        (fun o => ?_) (fun o => ?_) fun p _ => ?_
      · rcases o with _ | i
        · exact (contDiff_const.mul (hΔs.comp hcT)).contDiffOn
        · exact ((contDiff_const.mul ((hcs _ i).comp hcT)).neg).contDiffOn
      · rcases o with _ | i
        · exact lieSpan_word _ (Ul l).2
        · exact lieSpan_word _ (F i).2
      · rw [Fintype.sum_option]
        simp only [Option.elim, hW', Wf, Sum.elim_inr, uh]
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
          simp only [neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum, hcram]
          rw [add_neg_cancel]
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
          simp only [neg_smul, e1]
          rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  -- at `T = 0` the family has the expected rank
  have hbig : n + lieDim Tf y₀ ≤ lieDim (Wf 0) (v₀, y₀) := by
    have hrel := map_lieEval_of_related (ContinuousLinearMap.inr ℝ V Y) ((v₀, 0) : V × Y)
      (B := fun o : Option (Fin r) => o.elim 0 h) (B' := fun o => Wf 0 (Sum.inr o))
      (by rintro (_ | l); exacts [contDiff_const, hhs l])
      (fun o => contDiff_param hWs 0 (Sum.inr o))
      (by rintro (_ | l) y <;> simp [Wf, uh, h]) y₀
    have hpt : (ContinuousLinearMap.inr ℝ V Y) y₀ + ((v₀, 0) : V × Y) = (v₀, y₀) := by simp
    rw [hpt] at hrel
    have hvert : ∀ s ∈ lieEval Tf y₀, ((0 : V), s) ∈ lieEval (Wf 0) (v₀, y₀) := by
      intro s hs
      have : (ContinuousLinearMap.inr ℝ V Y) s ∈ (lieEval (fun o : Option (Fin r) => o.elim 0 h)
          y₀).map (ContinuousLinearMap.inr ℝ V Y : Y →ₗ[ℝ] V × Y) :=
        Submodule.mem_map_of_mem (hYle hs)
      rw [hrel] at this
      exact lieEval_comp_le (Wf 0) Sum.inr _ this
    have hhor : ∀ a : V, (a, (0 : Y)) ∈ lieEval (Wf 0) (v₀, y₀) := by
      intro a
      have ha : a ∈ Submodule.span ℝ (range fun i => f (F i) x₀) := by rw [hFspan]; trivial
      have := Submodule.mem_map_of_mem (f := LinearMap.inl ℝ V Y) ha
      rw [Submodule.map_span] at this
      refine Submodule.span_le.mpr ?_ this
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have hv : Wf 0 (Sum.inl i) (v₀, y₀) = (f (F i) x₀, 0) := by simp [Wf, hW', x₀]
      rw [LinearMap.inl_apply, ← hv]
      exact (LieSpan.gen _).mem_lieEval _
    let φ : V × lieEval Tf y₀ →ₗ[ℝ] V × Y :=
      LinearMap.prodMap LinearMap.id (lieEval Tf y₀).subtype
    have hφ : Function.Injective φ := by
      rintro ⟨a, s⟩ ⟨a', s'⟩ hφ
      simp only [φ, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, Submodule.coe_subtype,
        Prod.mk.injEq] at hφ
      rw [hφ.1, Subtype.ext hφ.2]
    have hrange : LinearMap.range φ ≤ lieEval (Wf 0) (v₀, y₀) := by
      rintro _ ⟨⟨a, s⟩, rfl⟩
      have : φ (a, s) = (a, 0) + (0, (s : Y)) := by simp [φ]
      rw [this]
      exact Submodule.add_mem _ (hhor a) (hvert s s.2)
    have := Submodule.finrank_mono hrange
    rwa [LinearMap.finrank_range_of_inj hφ, Module.finrank_prod] at this
  filter_upwards [hlsc] with T hTl hT0
  calc n + lieDim Tf y₀ ≤ lieDim (Wf 0) (v₀, y₀) := hbig
    _ ≤ lieDim (Wf T) (v₀, y₀) := hTl
    _ ≤ lieDim (zField P Q T) (v₀, y₀) := Submodule.finrank_mono (hle T hT0)

end main

end TwoScale

end ConservationLaws
