/-
The dichotomy at a layer of width one, and the induction step.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Theorem
`app-thm:analytic` for polynomials without biases, paragraph "Splitting at a layer of width one".

Let `σ = s` have degree `r ≥ 2` and a nonzero coefficient below `r`. Let the network
`(1, d_1, …, d_{h-1}, 1)` without biases have a layer `q` of width one, `1 ≤ q ≤ h - 2`, and write
`θ = (ϑ, s)` with the head `ϑ = (W_1, …, W_q)` and the tail `s = (W_{q+1}, …, W_h)`.

* `layered.GradZero e σ`: every `C¹` law on an open set of the network `e` has zero gradient.
* `Graph.restr_gradient_eq_zero_of_slice`: if `restr ∇H` is orthogonal to the fields of an
  embedded sub-network without laws, then `restr ∇H = 0` (slices through each parameter).
* `layered.split_alternative`: at a generic parameter, either `⟨π, ∇_ϑ z_ϑ⟩ = 0` and
  `⟨ν, ∇_s F⟩ = 0`, or `σ` is the shifted power `a (X - z₀)^r + c` with `z₀ = -σ_{r-1}/(r σ_r)`
  and the two equations `pt-ab` hold with `β ≠ 0`.
* `layered.gradZero_split`: **the induction step**. If the head and the tail have no laws with
  nonzero gradient, and the case `z₀ ≠ 0`, `q ≥ 2` is excluded (`ShiftedSplitExcluded`), then
  the network has none. The set where `⟨π, ∇_ϑ z_ϑ(x)⟩ ≠ 0` for some `x` is open, because `∇H` is
  continuous; on it `(α, β) ≠ 0` at the generic parameters, which is excluded. Hence
  `⟨π, ∇_ϑ z_ϑ⟩ = 0` everywhere, then `⟨ν, ∇_s F⟩ = 0` at the generic parameters and by continuity
  everywhere, and the slices give `π = 0` and `ν = 0`.
-/
import ConservationLaws.Poly.SplitShift
import ConservationLaws.FrobeniusHyp

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set Metric
open _root_.Polynomial
open scoped Classical RealInnerProductSpace Gradient

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-- **A law restricted to slices.** Let `G'` be embedded into `G` without biases, and let every
`C¹` law of `G'` on an open set have zero gradient. If the restriction of `∇H` is orthogonal to
the fields of `G'` at the restricted parameter, on an open set `U`, then it vanishes on `U`. -/
theorem restr_gradient_eq_zero_of_slice {σ : ℝ → ℝ} {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (hnb' : ∀ v, ¬ G'.biased v)
    {U : Set G.Param} (hU : IsOpen U) {H : G.Param → ℝ} (hH : ContDiffOn ℝ 1 H U)
    (hlaw : ∀ θ ∈ U, ∀ x' o', ⟪restr (G' := G') ι (∇ H θ),
      (G'.family σ ∅).field (restr (G' := G') ι θ) x' o'⟫ = 0)
    (hG' : ∀ U' : Set G'.Param, IsOpen U' → ∀ H' : G'.Param → ℝ, ContDiffOn ℝ 1 H' U' →
      (∀ w ∈ U', ∀ x' o', ⟪∇ H' w, (G'.family σ ∅).field w x' o'⟫ = 0) → ∀ w ∈ U', ∇ H' w = 0)
    {θ₀ : G.Param} (hθ₀ : θ₀ ∈ U) : restr (G' := G') ι (∇ H θ₀) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  set E := slice G G' ι θ₀ with hE
  set w₀ := restr (G' := G') ι θ₀ with hw₀
  have hmaps : MapsTo E (ball w₀ ε) U := fun w hw => hball (by
    rw [mem_ball, hE, dist_slice hι hadj hnb']; exact hw)
  have hdiff : ∀ w ∈ ball w₀ ε, DifferentiableAt ℝ H (E w) := fun w hw =>
    (hH.differentiableOn one_ne_zero (E w) (hmaps hw)).differentiableAt (hU.mem_nhds (hmaps hw))
  have hcomp : ContDiffOn ℝ 1 (fun w => H (E w)) (ball w₀ ε) :=
    hH.comp (contDiff_slice θ₀).contDiffOn hmaps
  have horth' : ∀ w ∈ ball w₀ ε, ∀ x' o',
      ⟪∇ (fun w => H (E w)) w, (G'.family σ ∅).field w x' o'⟫ = 0 := by
    intro w hw x' o'
    rw [(hasGradientAt_comp_slice hι hadj (hdiff w hw)).gradient]
    have := hlaw (E w) (hmaps hw) x' o'
    rwa [hE, restr_slice hι hadj hnb'] at this
  have h0 := hG' _ isOpen_ball _ hcomp horth' w₀ (mem_ball_self hε)
  have hg := (hasGradientAt_comp_slice hι hadj (hdiff w₀ (mem_ball_self hε))).gradient
  have hE0 : slice G G' ι θ₀ w₀ = θ₀ := by
    simp only [slice, hw₀, restrL_apply, sub_self, map_zero, add_zero]
  rw [hE0] at hg
  rw [← hg]
  exact h0

end Graph

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- Every `C¹` law on an open set of parameters of the network `e` without biases has zero
gradient. -/
def GradZero {k : ℕ} (e : Fin (k + 1) → ℕ) (σ : ℝ → ℝ) : Prop :=
  ∀ U : Set (layered e False).Param, IsOpen U → ∀ H : (layered e False).Param → ℝ,
    ContDiffOn ℝ 1 H U →
    (∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered e False).family σ ∅).field θ x o⟫ = 0) →
    ∀ θ ∈ U, ∇ H θ = 0

/-- With `d_0 = 1` every input is a constant input. -/
theorem exists_eq_inp (hpos : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (x : (layered d False).Input → ℝ) :
    ∃ c : ℝ, x = inp c := by
  refine ⟨x ⟨⟨0, ⟨0, hpos 0⟩⟩, (isInput_iff hpos _).2 rfl⟩, ?_⟩
  funext ⟨v, hv⟩
  have hv0 := (isInput_iff hpos v).1 hv
  have hve : v = ⟨0, ⟨0, hpos 0⟩⟩ :=
    eq_of_width_one (by simpa using hv0) (by rw [show v.1 = 0 from Fin.ext hv0]; exact hd0)
  subst hve
  rfl

/-- The shift `z₀ = -σ_{r-1} / (r σ_r)` of a polynomial `σ` of degree `r`. -/
noncomputable def shiftOf (s : ℝ[X]) : ℝ :=
  -s.coeff (s.natDegree - 1) / (s.natDegree * s.leadingCoeff)

section split

variable {q m : ℕ} (hqm : q + m = h) (hq1 : 1 ≤ q) (hm1 : 1 ≤ m)
  (hpos : ∀ ℓ, 0 < d ℓ) (hdq : d ⟨q, by omega⟩ = 1) (hlast : d (Fin.last h) = 1)

include hq1 hdq hlast in
/-- **The dichotomy at a generic parameter** (paragraph "Splitting at a layer of width one"):
if `⟨w, ∇_θ f_θ(x)⟩ = 0` for all `x`, then either `⟨w|head, ∇_ϑ z_ϑ⟩ = 0` and
`⟨w|tail, ∇_s F⟩ = 0`, or `σ = a (X - z₀)^r + c` with `z₀ = shiftOf σ`, `c = σ(z₀)`, and
`⟨w|head, ∇_ϑ z_ϑ⟩ = β (z_ϑ - z₀)`, `⟨w|tail, ∇_s F⟩ = -r β (ξ - c) F'` with `β ≠ 0`. -/
theorem split_alternative {s : ℝ[X]} (hr : 2 ≤ s.natDegree) {θ : (layered d False).Param}
    (hθ : SplitGen hqm hm1 hpos s θ) (w : (layered d False).Param)
    (ho : (layered d False).IsOutput (embTail d q m hqm (tailOut hqm hpos)))
    (hlaw : ∀ x : ℝ, ⟪w, ((layered d False).family (fun z => s.eval z) ∅).field θ (inp x)
      ⟨_, ho⟩⟫ = 0) :
    ((splitPolys hqm hm1 hpos s θ w).P = 0 ∧ (splitPolys hqm hm1 hpos s θ w).Q = 0) ∨
      ∃ β : ℝ, β ≠ 0 ∧
        s = C s.leadingCoeff * (X - C (shiftOf s)) ^ s.natDegree + C (s.eval (shiftOf s)) ∧
        (splitPolys hqm hm1 hpos s θ w).P
          = C β * ((splitPolys hqm hm1 hpos s θ w).Z - C (shiftOf s)) ∧
        (splitPolys hqm hm1 hpos s θ w).Q
          = -(C ((s.natDegree : ℝ) * β) * (X - C (s.eval (shiftOf s)))
            * (splitPolys hqm hm1 hpos s θ w).B) := by
  obtain ⟨hZ, hPZ, hB⟩ := splitGen_props hqm hq1 hm1 hpos hdq hlast (by omega) hθ w
  have hpoly := split_poly_eq hqm hq1 hm1 hpos hdq θ s w ho hlaw
  obtain ⟨α, β, hP, γ, γ', hγ, hQ⟩ := Polynomial.exists_affine_of_split hr hZ hPZ hB hpoly
  by_cases h0 : α = 0 ∧ β = 0
  · left
    obtain ⟨rfl, rfl⟩ := h0
    exact Polynomial.eq_zero_of_split_of_zero (by omega) hP hγ hQ
  · right
    have hαβ : α ≠ 0 ∨ β ≠ 0 := by tauto
    obtain ⟨hβ, hshape, hPab, hQab⟩ := Polynomial.eq_shift_of_split hr hαβ hP hγ hQ
    have hz : -α / β = shiftOf s := shift_eq hr hshape
    rw [hz] at hshape hPab hQab
    exact ⟨β, hβ, hshape, hPab, hQab⟩

end split

/-- **The induction step at a layer of width one** (paragraph "Splitting at a layer of width
one"). Let `σ = s` have degree `r ≥ 2` and a nonzero coefficient `σ_p`, `p < r`. Let the network
`(1, d_1, …, d_{h-1}, 1)` have the layer `q` of width one, `1 ≤ q`, `q + 2 ≤ h`, with
`d_1, …, d_{q-1} ≥ 2`. If the head `(1, d_1, …, d_q)` and the tail `(d_q, …, d_h)` have no `C¹`
laws with nonzero gradient, and the case `z₀ ≠ 0`, `q ≥ 2` is excluded, then neither has the
network. -/
theorem gradZero_split {s : ℝ[X]} (hr : 2 ≤ s.natDegree) {p : ℕ} (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) {q m : ℕ} (hqm : q + m = h) (hq1 : 1 ≤ q) (hm2 : 2 ≤ m)
    (hpos : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hdq : d ⟨q, by omega⟩ = 1)
    (hlast : d (Fin.last h) = 1) (hmin : ∀ ℓ : Fin (h + 1), 1 ≤ ℓ.val → ℓ.val < q → 2 ≤ d ℓ)
    (hhead : GradZero (headArch d q (by omega)) fun z => s.eval z)
    (htail : GradZero (tailArch d q m hqm) fun z => s.eval z)
    (hshift : ShiftedSplitExcluded s) :
    GradZero d fun z => s.eval z := by
  intro U hU H hH horth θ₀ hθ₀
  have hq : q < h := by omega
  have hm1 : 1 ≤ m := by omega
  have hσ : AnalyticOnNhd ℝ (fun z => s.eval z) univ := AnalyticStatement.IsPoly.analyticOnNhd ⟨s, rfl⟩
  have hposH := headArch_pos hpos q hq
  have hposT := tailArch_pos hqm hpos
  have hlastT : tailArch d q m hqm (Fin.last m) = 1 := by rw [tailArch_last hqm hm1]; exact hlast
  have ho : (layered d False).IsOutput (embTail d q m hqm (tailOut hqm hpos)) := by
    rw [embTail_tailOut]; exact isOutput_outV hpos (by omega)
  have hoH : (layered (headArch d q hq) False).IsOutput (headOut d hpos q hq) :=
    isOutput_headOut hpos hq1 hq
  have hoT : (layered (tailArch d q m hqm) False).IsOutput (tailOut hqm hpos) :=
    (isOutput_iff hposT (by omega) _).2 rfl
  have hlaw : ∀ θ ∈ U, ∀ x : ℝ, ⟪∇ H θ, ((layered d False).family (fun z => s.eval z) ∅).field
      θ (inp x) ⟨_, ho⟩⟫ = 0 := fun θ hθ x => horth θ hθ _ _
  obtain ⟨hGd, hGo⟩ := dense_isOpen_splitGen hqm hq1 hm1 hpos hlast (s := s) (by omega)
  set Gen := {θ | SplitGen hqm hm1 hpos s θ} with hGen
  -- the two inner products, as functions of `θ`
  set Pf : (layered d False).Param → ℝ → ℝ := fun θ x =>
    ⟪headPar hq (∇ H θ), ((layered (headArch d q hq) False).family (fun z => s.eval z) ∅).field
      (headPar hq θ) (inp x) ⟨_, hoH⟩⟫ with hPf
  set Qf : (layered d False).Param → ℝ → ℝ := fun θ ξ =>
    ⟪tailPar hqm (∇ H θ), ((layered (tailArch d q m hqm) False).family (fun z => s.eval z) ∅).field
      (tailPar hqm θ) (inp ξ) ⟨_, hoT⟩⟫ with hQf
  have hPeval : ∀ θ x, (splitPolys hqm hm1 hpos s θ (∇ H θ)).P.eval x = Pf θ x :=
    fun θ x => eval_fieldPoly _ _ _ hoH _
  have hQeval : ∀ θ ξ, (splitPolys hqm hm1 hpos s θ (∇ H θ)).Q.eval ξ = Qf θ ξ :=
    fun θ ξ => eval_fieldPoly _ _ _ hoT _
  have hgrad := Family.continuousOn_gradient hU hH
  have hPcont : ∀ x, ContinuousOn (fun θ => Pf θ x) U := fun x =>
    ((Graph.restrL (G := layered d False) (G' := layered (headArch d q hq) False)
      (embHead d q hq)).continuous.comp_continuousOn hgrad).inner
      (((layered (headArch d q hq) False).contDiff_field hσ (inp x) ⟨_, hoH⟩ (n := 0)).continuous.comp
        (Graph.restrL (embHead d q hq)).continuous).continuousOn
  have hQcont : ∀ ξ, ContinuousOn (fun θ => Qf θ ξ) U := fun ξ =>
    ((Graph.restrL (G := layered d False) (G' := layered (tailArch d q m hqm) False)
      (embTail d q m hqm)).continuous.comp_continuousOn hgrad).inner
      (((layered (tailArch d q m hqm) False).contDiff_field hσ (inp ξ) ⟨_, hoT⟩
        (n := 0)).continuous.comp (Graph.restrL (embTail d q m hqm)).continuous).continuousOn
  -- Step 1: `⟨π, ∇_ϑ z_ϑ(x)⟩ = 0` on `U`
  have hP0 : ∀ θ ∈ U, ∀ x, Pf θ x = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨θ₁, hθ₁, x₁, hx₁⟩ := hne
    have hU₁o : IsOpen (U ∩ (fun θ => Pf θ x₁) ⁻¹' {y | y ≠ 0}) :=
      (hPcont x₁).isOpen_inter_preimage hU isOpen_ne
    set U₂ := (U ∩ (fun θ => Pf θ x₁) ⁻¹' {y | y ≠ 0}) ∩ Gen with hU₂
    have hU₂o : IsOpen U₂ := hU₁o.inter hGo
    obtain ⟨θ₂, hθ₂⟩ : U₂.Nonempty := hGd.inter_open_nonempty _ hU₁o ⟨θ₁, hθ₁, hx₁⟩
    have halt : ∀ θ ∈ U₂, ∃ β : ℝ, β ≠ 0 ∧
        s = C s.leadingCoeff * (X - C (shiftOf s)) ^ s.natDegree + C (s.eval (shiftOf s)) ∧
        (splitPolys hqm hm1 hpos s θ (∇ H θ)).P
          = C β * ((splitPolys hqm hm1 hpos s θ (∇ H θ)).Z - C (shiftOf s)) ∧
        (splitPolys hqm hm1 hpos s θ (∇ H θ)).Q
          = -(C ((s.natDegree : ℝ) * β) * (X - C (s.eval (shiftOf s)))
            * (splitPolys hqm hm1 hpos s θ (∇ H θ)).B) := fun θ hθ =>
      (split_alternative hqm hq1 hm1 hpos hdq hlast hr hθ.2 (∇ H θ) ho
        (hlaw θ hθ.1.1)).resolve_left fun h0 => hθ.1.2 (by
          show Pf θ x₁ = 0
          rw [← hPeval, h0.1, eval_zero])
    obtain ⟨β₂, hβ₂, hshape, hPab₂, hQab₂⟩ := halt θ₂ hθ₂
    by_cases hz : shiftOf s = 0
    · -- the case `z₀ = 0`
      rw [hz] at hshape hQab₂
      exact hβ₂ (eq_zero_of_shift_zero hposT hlastT hm2 hr hp hsp hshape (tailPar hqm θ₂)
        (tailPar hqm (∇ H θ₂)) (tailOut hqm hpos) (tailIn hqm hpos) rfl rfl
        (splitGen_props hqm hq1 hm1 hpos hdq hlast (by omega) hθ₂.2 (∇ H θ₂)).2.2 hQab₂)
    by_cases hq2 : 2 ≤ q
    · -- the case `z₀ ≠ 0`, `q ≥ 2`
      exact hshift h q m d hqm hq2 hm2 hpos hd0 hdq hlast hmin (shiftOf s) (s.eval (shiftOf s))
        hz hshape U₂ hU₂o ⟨θ₂, hθ₂⟩ H (hH.mono fun θ hθ => hθ.1.1)
        (fun θ hθ => horth θ hθ.1.1) fun θ hθ => ⟨hθ.2, by
          obtain ⟨β, hβ, -, hP, hQ⟩ := halt θ hθ
          exact ⟨β, hβ, hP, hQ⟩⟩
    · -- the case `q = 1`
      exact mul_ne_zero hβ₂ hz (mul_eq_zero_of_depth_one (k := q) (by omega) hposH s
        (headPar hq θ₂) (headPar hq (∇ H θ₂)) (headOut d hpos q hq) hPab₂)
  -- Step 2: `⟨ν, ∇_s F(ξ; s)⟩ = 0` on `U`
  have hQ0 : ∀ θ ∈ U, ∀ ξ, Qf θ ξ = 0 := by
    have hgen : ∀ θ ∈ U, θ ∈ Gen → ∀ ξ, Qf θ ξ = 0 := by
      intro θ hθ hg ξ
      rcases split_alternative hqm hq1 hm1 hpos hdq hlast hr hg (∇ H θ) ho (hlaw θ hθ) with
        h0 | ⟨β, hβ, -, hPab, -⟩
      · rw [← hQeval, h0.2, eval_zero]
      · exfalso
        have hP : (splitPolys hqm hm1 hpos s θ (∇ H θ)).P = 0 :=
          Polynomial.funext fun x => by rw [hPeval, hP0 θ hθ x, eval_zero]
        rw [hP] at hPab
        have hZ := (splitGen_props hqm hq1 hm1 hpos hdq hlast (by omega) hg (∇ H θ)).1
        have h1 := (mul_eq_zero.mp hPab.symm).resolve_left (C_ne_zero.mpr hβ)
        rw [sub_eq_zero] at h1
        rw [h1, natDegree_C] at hZ
        exact lt_irrefl 0 hZ
    intro θ hθ ξ
    by_contra hne
    have hopen := (hQcont ξ).isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℝ)))
    obtain ⟨θ', ⟨hθ'U, hθ'ne⟩, hθ'G⟩ := hGd.inter_open_nonempty _ hopen ⟨θ, hθ, hne⟩
    exact hθ'ne (hgen θ' hθ'U hθ'G ξ)
  -- Step 3: the slices give `π = 0` and `ν = 0`
  have hH0 : headPar hq (∇ H θ₀) = 0 :=
    Graph.restr_gradient_eq_zero_of_slice (embHead_injective d q hq) (embHead_adj d q hq)
      (fun v h => h.1) hU hH (fun θ hθ x' o' => by
        obtain ⟨c, rfl⟩ := exists_eq_inp hposH hd0 x'
        obtain ⟨o', ho'⟩ := o'
        obtain rfl := eq_headOut_of_isOutput hpos hq1 hq hdq o' ho'
        exact hP0 θ hθ c) hhead hθ₀
  have hT0 : tailPar hqm (∇ H θ₀) = 0 :=
    Graph.restr_gradient_eq_zero_of_slice (embTail_injective hqm) (embTail_adj hqm)
      (fun v h => h.1) hU hH (fun θ hθ x' o' => by
        obtain ⟨c, rfl⟩ := exists_eq_inp hposT hdq x'
        obtain ⟨o', ho'⟩ := o'
        obtain rfl : o' = tailOut hqm hpos :=
          eq_of_last hposT hlastT (o := tailOut hqm hpos) rfl o'
            ((isOutput_iff hposT (by omega) o').1 ho')
        exact hQ0 θ hθ c) htail hθ₀
  rw [eq_ext_headPar_add_ext_tailPar hqm hm1 (∇ H θ₀), hH0, hT0, ← Graph.extL_apply,
    ← Graph.extL_apply, map_zero, map_zero, add_zero]

end layered

end ConservationLaws
