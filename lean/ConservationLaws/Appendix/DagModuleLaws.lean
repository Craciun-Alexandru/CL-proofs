/-
The `|E(B)| - 1` independent laws of a private module: Proposition `dag-prop:module` (a), second
sentence (sections/appendix/h-dag.tex).

Let `σ(z) = z^r` and let `(B, u, t)` be a private module whose neurons carry no bias, with the
polynomial `T` of Lemma `dag-lem:T` (`Graph.moduleT`). The laws of the first sentence of (a) are
the `C¹` functions `η` of `s = (w_e)_{e ∈ E(B)}` with `⟨∇η, ∇T⟩ = 0`
(`Graph.IsPrivateModule.isLaw`).

The existence of `|E(B)| - 1` such functions with independent gradients near a parameter `θ₀`
with `T(θ₀) ≠ 0` is the straightening of the nowhere vanishing field `∇T` on `ℝ^{E(B)}`. We obtain
it from the counting theorem `app-thm:MGP` (`Family.mgp_count`) applied to the auxiliary family
whose fields are `∇T` and the constant coordinate fields `e_i` of the coordinates `i` outside of
`E(B)` (the weights of the other edges and the biases). Its laws are the functions annihilated
by `∇T` which do not depend on the coordinates outside of `E(B)`. Where `∇T ≠ 0` its Lie rank is
`D - |E(B)| + 1`: the fields `∇T`, `e_i` are independent, and the vectors of `ℝ^{E(B)}` orthogonal
to `∇T` are orthogonal to the whole Lie algebra (`Family.LieGen.inner_eq_zero_of_involutive`).

* `DagModule.exists_module_laws`: **Proposition `dag-prop:module` (a), second sentence**. `T` is
  real-analytic and not identically zero; near every `θ₀` with `T(θ₀) ≠ 0` there are
  `|E(B)| - 1` smooth functions of `s` annihilated by `∇T`, which are conservation laws of the
  network and have independent gradients on a neighbourhood of `θ₀`; and there are no more
  than `|E(B)| - 1` such functions with independent gradients at `θ₀`.
* `DagModule.balance_of_kind`: the balances of the neurons of `B` are laws of this kind.
-/
import ConservationLaws.DagRank
import ConservationLaws.LawCount

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace DagModule

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

variable (G) in
/-- The coordinates of the parameter space which are not weights of edges of `E(B)`: the
weights of the other edges, and all biases. -/
def Outer (B : Finset V) (i : G.Index) : Prop :=
  Sum.elim (fun e : G.Edge => e.1 ∉ G.moduleEdges B) (fun _ => True) i

/-- A parameter supported on `E(B)` vanishes at the coordinates outside of `E(B)`. -/
theorem coord_eq_zero_of_mem_moduleSupp {B : Finset V} {g : G.Param} (hg : g ∈ G.moduleSupp B)
    {i : G.Index} (hi : Outer G B i) : g i = 0 := by
  rcases i with e | v
  · have hne : ¬ (e.1.1 ∈ B ∨ e.1.2 ∈ B) := fun h => hi (mem_moduleEdges.mpr ⟨e.2, h⟩)
    push Not at hne
    have := hg.1 e.1.1 e.1.2 hne.1 hne.2
    simpa [weight, e.2] using this
  · have := hg.2 v.1
    simpa [bias, v.2] using this

/-- The number of coordinates outside of `E(B)` is at least `D - |E(B)|`. -/
theorem card_index_le (B : Finset V) :
    Fintype.card G.Index ≤ Fintype.card {i // Outer G B i} + (G.moduleEdges B).card := by
  have h1 : (univ.filter fun i : G.Index => ¬ Outer G B i).card ≤ (G.moduleEdges B).card := by
    refine Finset.card_le_card_of_injOn
      (fun i : G.Index => Sum.elim (fun e : G.Edge => e.1) (fun v : G.Bias => (v.1, v.1)) i)
      ?_ ?_
    · intro i hi
      have hi' : ¬ Outer G B i := (Finset.mem_filter.mp hi).2
      rcases i with e | v
      · simpa [Outer] using hi'
      · exact absurd trivial hi'
    · intro i hi j hj hij
      have hi' : ¬ Outer G B i := (Finset.mem_filter.mp hi).2
      have hj' : ¬ Outer G B j := (Finset.mem_filter.mp hj).2
      rcases i with e | v
      · rcases j with e' | v'
        · simp only [Sum.elim_inl] at hij
          exact congrArg Sum.inl (Subtype.ext hij)
        · exact absurd trivial hj'
      · exact absurd trivial hi'
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset G.Index))
    (fun i => Outer G B i)
  rw [Fintype.card_subtype, ← Finset.card_univ]
  omega

/-! ### The auxiliary family -/

variable (G) in
/-- The family whose fields are `∇T` and the coordinate fields `e_i`, `i` outside of `E(B)`. -/
noncomputable def auxFamily (B : Finset V) (t : V) (r : ℕ) :
    Family G.Param (Option G.Index) Unit where
  f := fun θ x _ => Option.elim x (G.moduleT B t r θ) fun i => if Outer G B i then θ i else 0
  dom := fun _ => Set.univ

theorem field_none (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) :
    (auxFamily G B t r).field θ none () = ∇ (G.moduleT B t r) θ := rfl

theorem field_some (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) (i : G.Index) :
    (auxFamily G B t r).field θ (some i) ()
      = if Outer G B i then EuclideanSpace.single i (1 : ℝ) else 0 := by
  show ∇ (fun θ' : G.Param => if Outer G B i then θ' i else 0) θ = _
  by_cases h : Outer G B i
  · simp only [h, ↓reduceIte]
    refine ext_inner_right ℝ fun ξ => ?_
    rw [inner_gradient_left, (hasFDerivAt_coord i θ).fderiv, EuclideanSpace.inner_single_left]
    simp
  · simp only [h, ↓reduceIte]
    exact gradient_const θ (0 : ℝ)

theorem contDiff_field (B : Finset V) (t : V) (r : ℕ) (x : Option G.Index) (u : Unit) :
    ContDiff ℝ ∞ fun θ => (auxFamily G B t r).field θ x u := by
  rcases x with _ | i
  · exact (analyticOnNhd_gradient (analyticOnNhd_moduleT (G := G) B t r)).contDiff
  · cases u
    simp only [field_some]
    exact contDiff_const

/-- `∇T` does not change in the directions orthogonal to the parameters supported on `E(B)`. -/
theorem fderiv_gradient_moduleT_orth (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) {w : G.Param}
    (hw : w ∈ (G.moduleSupp B)ᗮ) : fderiv ℝ (∇ (G.moduleT B t r)) θ w = 0 := by
  have han := analyticOnNhd_gradient (analyticOnNhd_moduleT (G := G) B t r)
  have hconst : ∀ s : ℝ, ∇ (G.moduleT B t r) (θ + s • w) = ∇ (G.moduleT B t r) θ := fun s =>
    gradient_moduleT_add t r (Submodule.smul_mem _ s hw) θ
  have hd : HasFDerivAt (∇ (G.moduleT B t r)) (fderiv ℝ (∇ (G.moduleT B t r)) θ)
      (θ + (0 : ℝ) • w) := by
    simpa using (han θ (Set.mem_univ θ)).differentiableAt.hasFDerivAt
  have h2 := hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line θ w 0)
  have h3 : HasDerivAt (∇ (G.moduleT B t r) ∘ fun τ : ℝ => θ + τ • w) 0 0 := by
    have e : (∇ (G.moduleT B t r) ∘ fun τ : ℝ => θ + τ • w)
        = fun _ => ∇ (G.moduleT B t r) θ := funext hconst
    rw [e]
    exact hasDerivAt_const _ _
  exact h2.unique h3

/-- The upper bound for the rank of the auxiliary family: `K(θ) + dim A(θ) ≤ D` where
`∇T(θ) ≠ 0`. -/
theorem lieRank_add_finrank_le (B : Finset V) (t : V) (r : ℕ) {θ : G.Param}
    (hθ : ∇ (G.moduleT B t r) θ ≠ 0) :
    (auxFamily G B t r).lieRank θ + finrank ℝ (G.moduleSpace B t r θ)
      ≤ finrank ℝ G.Param := by
  have han := analyticOnNhd_gradient (analyticOnNhd_moduleT (G := G) B t r)
  have hcont : Continuous (∇ (G.moduleT B t r)) :=
    continuous_iff_continuousAt.mpr fun θ' => (han θ' (Set.mem_univ θ')).continuousAt
  refine Family.lieRank_add_finrank_le fun w hw Y hY => ?_
  obtain ⟨hsupp, hperp⟩ := mem_moduleSpace.mp hw
  refine Family.LieGen.inner_eq_zero_of_involutive (contDiff_field B t r) (G.moduleSupp B)
    (n := ∇ (G.moduleT B t r)) (U := {θ' | ∇ (G.moduleT B t r) θ' ≠ 0})
    (isOpen_ne_fun hcont continuous_const)
    (fun θ' _ => (han θ' (Set.mem_univ θ')).differentiableAt)
    (fun θ' _ => gradient_moduleT_mem_moduleSupp B t r θ') (fun θ' h => h)
    (fun θ' _ w hw => fderiv_gradient_moduleT_orth B t r θ' hw)
    (fun x u θ' _ g hg hgn => ?_) hY θ hθ w hsupp hperp
  rcases x with _ | i
  · exact hgn
  · rw [field_some]
    split_ifs with h
    · rw [EuclideanSpace.inner_single_right, coord_eq_zero_of_mem_moduleSupp hg h]
      simp
    · simp

/-- The lower bound for the rank of the auxiliary family: `K(θ) ≥ #(coordinates outside of
`E(B)`) + 1` where `∇T(θ) ≠ 0`. -/
theorem card_outer_add_one_le_lieRank (B : Finset V) (t : V) (r : ℕ) {θ : G.Param}
    (hθ : ∇ (G.moduleT B t r) θ ≠ 0) :
    Fintype.card {i // Outer G B i} + 1 ≤ (auxFamily G B t r).lieRank θ := by
  set v : Option {i // Outer G B i} → G.Param := fun o =>
    Option.casesOn' o (∇ (G.moduleT B t r) θ) fun i => EuclideanSpace.single i.1 (1 : ℝ)
    with hv
  have hli : LinearIndependent ℝ v := by
    refine LinearIndependent.option ?_ ?_
    · have h := (EuclideanSpace.basisFun G.Index ℝ).orthonormal.linearIndependent.comp
        (fun i : {i // Outer G B i} => i.1) Subtype.val_injective
      convert h using 1
      funext i
      simp
    · intro hmem
      have hle : Submodule.span ℝ (Set.range fun i : {i // Outer G B i} =>
          EuclideanSpace.single i.1 (1 : ℝ)) ≤ (G.moduleSupp B)ᗮ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_orthogonal _ _).mpr fun g hg => ?_
        rw [EuclideanSpace.inner_single_right, coord_eq_zero_of_mem_moduleSupp hg i.2]
        simp
      have h1 := (Submodule.mem_orthogonal _ _).mp (hle hmem) _
        (gradient_moduleT_mem_moduleSupp B t r θ)
      exact hθ (inner_self_eq_zero.mp h1)
  have hspan : Submodule.span ℝ (Set.range v) ≤ (auxFamily G B t r).lieEval θ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    rcases o with _ | i
    · exact (Family.LieGen.field (F := auxFamily G B t r) none ()).mem_lieEval θ
    · have := (Family.LieGen.field (F := auxFamily G B t r) (some i.1) ()).mem_lieEval θ
      show EuclideanSpace.single i.1 (1 : ℝ) ∈ ((auxFamily G B t r).lieEval θ : Set G.Param)
      simp only [field_some, i.2, ↓reduceIte] at this
      exact this
  have := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli, Fintype.card_option] at this
  exact this

variable {B : Finset V} {u t : V}

/-- Where `∇T(θ) ≠ 0`: the rank of the auxiliary family is `D + 1 - |E(B)|`, and the space
`A(θ)` of the vectors supported on `E(B)` and orthogonal to `∇T(θ)` has dimension `|E(B)| - 1`. -/
theorem rank_facts (M : G.IsPrivateModule B u t) (r : ℕ) {θ : G.Param}
    (hθ : ∇ (G.moduleT B t r) θ ≠ 0) :
    (auxFamily G B t r).lieRank θ + (G.moduleEdges B).card = finrank ℝ G.Param + 1 ∧
      finrank ℝ (G.moduleSpace B t r θ) + 1 = (G.moduleEdges B).card := by
  have h1 := lieRank_add_finrank_le B t r hθ
  have h2 := card_moduleEdges_le_finrank_moduleSpace_add_one B t r θ
  have h3 := card_outer_add_one_le_lieRank B t r hθ
  have h4 := card_index_le (G := G) B
  have h5 := M.card_add_one_le
  have h6 : finrank ℝ G.Param = Fintype.card G.Index := finrank_euclideanSpace
  omega

/-- A differentiable function on an open convex set whose gradient vanishes at the coordinates
outside of `E(B)` is a function of `s = (w_e)_{e ∈ E(B)}` there. -/
theorem eq_of_outer_gradient_eq_zero {U : Set G.Param} (hU : IsOpen U) (hc : Convex ℝ U)
    {η : G.Param → ℝ} (hη : DifferentiableOn ℝ η U)
    (h0 : ∀ θ ∈ U, ∀ i, Outer G B i → (∇ η θ) i = 0) {θ θ' : G.Param} (hθ : θ ∈ U)
    (hθ' : θ' ∈ U) (hw : ∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) :
    η θ = η θ' := by
  set ξ : G.Param := θ' - θ with hξdef
  have hξ : ∀ i, ¬ Outer G B i → ξ i = 0 := by
    rintro (e | v) hi
    · have hm : e.1 ∈ G.moduleEdges B := by simpa [Outer] using hi
      have := hw e.1.1 e.1.2 (mem_moduleEdges.mp hm).2
      simp only [weight, e.2, ↓reduceDIte] at this
      simp [ξ, this]
    · exact absurd trivial hi
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, θ + τ • ξ ∈ U := fun τ hτ =>
    hc.add_smul_sub_mem hθ hθ' hτ
  have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ => η (θ + τ • ξ)) 0 τ := by
    intro τ hτ
    have hd : DifferentiableAt ℝ η (θ + τ • ξ) :=
      hη.differentiableAt (hU.mem_nhds (hseg τ hτ))
    have h := hd.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_line θ ξ τ)
    have hz : fderiv ℝ η (θ + τ • ξ) ξ = 0 := by
      rw [← inner_gradient_eq_fderiv, PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : Outer G B i
      · rw [h0 _ (hseg τ hτ) i hi]; simp
      · rw [hξ i hi]; simp
    rw [hz] at h
    exact h
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := 1)
    (f := fun τ : ℝ => η (θ + τ • ξ))
    (fun τ hτ => (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (hderiv τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt) 1
    (Set.right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, zero_smul, add_zero, hξdef, add_sub_cancel] at hconst
  exact hconst.symm

/-- **Proposition `dag-prop:module` (a), second sentence.** Let `σ(z) = z^r`, and let `(B, u, t)`
be a private module whose neurons carry no bias, with the polynomial `T` of Lemma `dag-lem:T`.
Then `T` is real-analytic and not identically zero, and at every `θ₀` with `T(θ₀) ≠ 0`:

* in every neighbourhood of `θ₀` there is an open neighbourhood `U` of `θ₀` carrying
  `|E(B)| - 1` smooth functions `η_j` of `s = (w_e)_{e ∈ E(B)}` with `⟨∇η_j, ∇T⟩ = 0` on `U`;
  they are conservation laws of the network on `U`, with linearly independent gradients at
  every point of `U`;
* functions of `s` near `θ₀` with `⟨∇η, ∇T⟩ = 0` at `θ₀` and independent gradients at `θ₀`
  number at most `|E(B)| - 1`. -/
theorem exists_module_laws (M : G.IsPrivateModule B u t) (r : ℕ)
    (hunb : ∀ b ∈ B, ¬ G.biased b) :
    AnalyticOnNhd ℝ (G.moduleT B t r) Set.univ ∧ (∃ θ, G.moduleT B t r θ ≠ 0) ∧
    ∀ θ₀ : G.Param, G.moduleT B t r θ₀ ≠ 0 →
      (∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ η : Fin ((G.moduleEdges B).card - 1) → G.Param → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (η j) U) ∧
          (∀ j, ∀ θ ∈ U, ∀ θ' ∈ U,
            (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) → η j θ = η j θ') ∧
          (∀ j, ∀ θ ∈ U, ⟪∇ (η j) θ, ∇ (G.moduleT B t r) θ⟫ = 0) ∧
          (∀ j, (G.family (fun z => z ^ r) ∅).IsLaw U (η j)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (η j) θ) ∧
      ∀ (W : Set G.Param), IsOpen W → θ₀ ∈ W → ∀ (κ : Type*) [Fintype κ]
        (η : κ → G.Param → ℝ), (∀ j, DifferentiableAt ℝ (η j) θ₀) →
        (∀ j, ∀ θ ∈ W, ∀ θ' ∈ W,
          (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) → η j θ = η j θ') →
        (∀ j, ⟪∇ (η j) θ₀, ∇ (G.moduleT B t r) θ₀⟫ = 0) →
        LinearIndependent ℝ (fun j => ∇ (η j) θ₀) →
        Fintype.card κ ≤ (G.moduleEdges B).card - 1 := by
  refine ⟨analyticOnNhd_moduleT B t r, ⟨_, (M.moduleT_ref_pos r 0).ne'⟩, fun θ₀ hT₀ => ?_⟩
  have hn0 : ∇ (G.moduleT B t r) θ₀ ≠ 0 := gradient_moduleT_ne_zero M.exit_notMem r hT₀
  have han := analyticOnNhd_gradient (analyticOnNhd_moduleT (G := G) B t r)
  have hcont : Continuous (∇ (G.moduleT B t r)) :=
    continuous_iff_continuousAt.mpr fun θ' => (han θ' (Set.mem_univ θ')).continuousAt
  have hopen : IsOpen {θ : G.Param | ∇ (G.moduleT B t r) θ ≠ 0} :=
    isOpen_ne_fun hcont continuous_const
  have hR₀ := rank_facts M r hn0
  have hK : ∀ᶠ θ in 𝓝 θ₀, (auxFamily G B t r).lieRank θ = (auxFamily G B t r).lieRank θ₀ := by
    filter_upwards [hopen.mem_nhds hn0] with θ hθ
    have := rank_facts M r hθ
    omega
  have hex := (Family.mgp_count.{_, _, _, 0} (contDiff_field B t r) hK).1
  have hcount : finrank ℝ G.Param - (auxFamily G B t r).lieRank θ₀
      = (G.moduleEdges B).card - 1 := by omega
  refine ⟨fun s hs => ?_, fun W hW hθW κ _ η hd hs hperp hli => ?_⟩
  · obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨U, hUs, hUo, hθU, H, hH, horth, hli⟩ := hex _ (Metric.ball_mem_nhds θ₀ hε)
    obtain ⟨ε', hε', hε'U⟩ := Metric.isOpen_iff.mp hUo θ₀ hθU
    set η : Fin ((G.moduleEdges B).card - 1) → G.Param → ℝ := fun j => H (Fin.cast hcount.symm j)
      with hη
    have hsm : ∀ j, ContDiffOn ℝ ∞ (η j) (Metric.ball θ₀ ε') := fun j => (hH _).mono hε'U
    have hsdep : ∀ j, ∀ θ ∈ Metric.ball θ₀ ε', ∀ θ' ∈ Metric.ball θ₀ ε',
        (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) → η j θ = η j θ' := by
      intro j θ hθ θ' hθ' hw
      refine eq_of_outer_gradient_eq_zero Metric.isOpen_ball (convex_ball θ₀ ε')
        ((hsm j).differentiableOn (by simp)) (fun θ'' hθ'' i hi => ?_) hθ hθ' hw
      have := horth (Fin.cast hcount.symm j) θ'' (hε'U hθ'') (some i) ()
      simp only [field_some, hi, ↓reduceIte, EuclideanSpace.inner_single_right] at this
      simpa using this
    have hperp : ∀ j, ∀ θ ∈ Metric.ball θ₀ ε', ⟪∇ (η j) θ, ∇ (G.moduleT B t r) θ⟫ = 0 :=
      fun j θ hθ => horth (Fin.cast hcount.symm j) θ (hε'U hθ) none ()
    refine ⟨Metric.ball θ₀ ε', fun θ hθ => hεs (hUs (hε'U hθ)), Metric.isOpen_ball,
      Metric.mem_ball_self hε', η, hsm, hsdep, hperp, fun j => ?_, fun θ hθ => ?_⟩
    · exact M.isLaw r hunb Metric.isOpen_ball ((hsm j).of_le (by simp)) (hsdep j) (hperp j)
    · exact (hli θ (hε'U hθ)).comp _ (Fin.cast_injective _)
  · have hmem : ∀ j, ∇ (η j) θ₀ ∈ G.moduleSpace B t r θ₀ := fun j =>
      mem_moduleSpace.mpr ⟨IsPrivateModule.gradient_mem_moduleSupp hW (hs j) hθW (hd j),
        hperp j⟩
    have hspan : Submodule.span ℝ (Set.range fun j => ∇ (η j) θ₀) ≤ G.moduleSpace B t r θ₀ :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at this
    omega

/-- **The balances of the neurons of a module are laws of the kind of Proposition
`dag-prop:module` (a)**: for `b ∈ B` the function `Λ_b` (with `(p, q, r) = (1, 0, r)`, so that
`-2Λ_b` is the balance `δ_b`) is a function of `s = (w_e)_{e ∈ E(B)}`, and
`⟨∇Λ_b, ∇T⟩ = 0` everywhere. -/
theorem balance_of_kind (M : G.IsPrivateModule B u t) (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b)
    {b : V} (hb : b ∈ B) :
    (∀ θ θ' : G.Param, (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) →
      Lambda 1 0 (r : ℝ) b θ = Lambda 1 0 (r : ℝ) b θ') ∧
    ∀ θ : G.Param, ⟪∇ (Lambda 1 0 (r : ℝ) b) θ, ∇ (G.moduleT B t r) θ⟫ = 0 := by
  refine ⟨fun θ θ' hw => ?_, fun θ => ?_⟩
  · unfold Lambda
    rw [bias_of_not_biased θ (hunb b hb), bias_of_not_biased θ' (hunb b hb)]
    have h1 : ∀ a, weight θ a b = weight θ' a b := fun a => hw a b (Or.inr hb)
    have h2 : ∀ c, weight θ b c = weight θ' b c := fun c => hw b c (Or.inl hb)
    simp only [h1, h2]
  · rw [gradient_Lambda]
    exact (mem_moduleSpace.mp (M.zeta_mem_moduleSpace r hunb θ hb)).2

end DagModule

end Appendix

end ConservationLaws
