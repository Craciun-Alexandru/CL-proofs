/-
The conservation laws of private modules.
Paper: Proposition `dag-prop:module` (sections/appendix/h-dag.tex), Section `dag-sec:modules`,
`K ≤ D - S - m(G)`
(sections/results.tex), in the form which needs no Lie algebra.

Here `σ(z) = z^r`, and the neurons of the modules carry no bias.

(a) Let `(B, u, t)` be a private module with the polynomial `T` of `ModuleT.lean`. The vectors
`g` which are supported on the edges of `E(B)` and orthogonal to `∇T(θ)` form the subspace
`G.moduleSpace B t r θ`. It lies in the kernel `N(θ)` (`mem_kernel_of_mem_moduleSpace`), so
every `C¹` function of the weights in `E(B)` whose gradient is orthogonal to `∇T` is a
conservation law (`IsPrivateModule.isLaw`). The space has dimension at least `|E(B)| - 1`
(`le_finrank_moduleSpace`), and it contains the gradients of the balances of the neurons of
`B` (`zeta_mem_moduleSpace`).

(b) For modules `B_1, …, B_n` with pairwise disjoint sets `E(B_i)`, the spaces of (a) and the
gradients of the balances of the hidden neurons outside of the modules are independent at
every `θ` of an explicit set (`injective_lawMap`), and they span a subspace of `N(θ)` of
dimension at least `S + ∑ val(B_i)` (`card_hidden_add_sum_val_le_finrank_lawSpace`).
-/
import ConservationLaws.ModuleT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Module

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A subspace loses at most one dimension when it is intersected with the kernel of a linear
functional. -/
theorem finrank_le_finrank_inf_ker_add_one {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (C : Submodule ℝ W) (φ : W →ₗ[ℝ] ℝ) :
    finrank ℝ C ≤ finrank ℝ (C ⊓ LinearMap.ker φ : Submodule ℝ W) + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ.comp C.subtype)
  have h2 : finrank ℝ (LinearMap.range (φ.comp C.subtype)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (φ.comp C.subtype))
    rwa [finrank_self] at this
  have h3 : finrank ℝ (LinearMap.ker (φ.comp C.subtype))
      = finrank ℝ (C ⊓ LinearMap.ker φ : Submodule ℝ W) := by
    rw [LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

end general

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The derivative of `T` in a direction -/

/-- If the direction `ξ` vanishes on the edges into `B` and is `c` times `θ` on the edges from
`B` to `t`, then `⟨ξ, ∇T(θ)⟩ = c T(θ)`. For `c = 1` this is **Euler's identity for the weights
into `t`** (proof of Proposition `dag-prop:module` (a)); for `c = 0` it says that `∇T(θ)` has no
component outside of `E(B)`. -/
theorem inner_gradient_moduleT {B : Finset V} {t : V} (r : ℕ) {θ ξ : G.Param} {c : ℝ}
    (h : ∀ a b, b ∈ B → weight ξ a b = 0) (ht : ∀ b ∈ B, weight ξ b t = c * weight θ b t) :
    ⟪ξ, ∇ (G.moduleT B t r) θ⟫ = c * G.moduleT B t r θ := by
  have hT : ∀ τ : ℝ, G.moduleT B t r (θ + τ • ξ) = (1 + τ * c) * G.moduleT B t r θ := by
    intro τ
    refine moduleT_smul_congr r (fun a b hb => ?_) (fun b hb => ?_)
    · rw [weight_add, weight_smul, h a b hb]; ring
    · rw [weight_add, weight_smul, ht b hb]; ring
  have h1 : HasDerivAt (fun τ : ℝ => G.moduleT B t r (θ + τ • ξ))
      (c * G.moduleT B t r θ) 0 := by
    have h2 : HasDerivAt (fun τ : ℝ => (1 + τ * c) * G.moduleT B t r θ)
        (c * G.moduleT B t r θ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1).mul_const
        (G.moduleT B t r θ)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hT)
  exact inner_gradient_eq_of_hasDerivAt_line (differentiableAt_moduleT B t r θ) h1

/-! ### The space of the infinitesimal laws of a module -/

variable (G) in
/-- The parameters which are supported on `E(B)`: all weights of edges with no end in `B`
vanish, and all biases vanish. -/
def moduleSupp (B : Finset V) : Submodule ℝ G.Param where
  carrier := {g | (∀ a v, a ∉ B → v ∉ B → weight g a v = 0) ∧ ∀ v, bias g v = 0}
  add_mem' := by
    rintro g g' ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun a v ha hv => by rw [weight_add, h1 a v ha hv, h1' a v ha hv, add_zero],
      fun v => by rw [bias_add, h2, h2', add_zero]⟩
  zero_mem' := ⟨fun _ _ _ _ => weight_zero _ _, fun _ => bias_zero _⟩
  smul_mem' := by
    rintro c g ⟨h1, h2⟩
    exact ⟨fun a v ha hv => by rw [weight_smul, h1 a v ha hv, mul_zero],
      fun v => by rw [bias_smul, h2, mul_zero]⟩

theorem mem_moduleSupp {B : Finset V} {g : G.Param} :
    g ∈ G.moduleSupp B ↔ (∀ a v, a ∉ B → v ∉ B → weight g a v = 0) ∧ ∀ v, bias g v = 0 :=
  Iff.rfl

variable (G) in
/-- **The space `A(θ)` of Proposition `dag-prop:module`**: the vectors `g` supported on `E(B)`
with `⟨g, ∇T(θ)⟩ = 0`. These are the possible gradients at `θ` of the functions `η` of
`s = (w_e)_{e ∈ E(B)}` with `⟨∇η, ∇T⟩ = 0`. -/
noncomputable def moduleSpace (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) :
    Submodule ℝ G.Param :=
  G.moduleSupp B ⊓ LinearMap.ker (innerSL ℝ (∇ (G.moduleT B t r) θ) : G.Param →ₗ[ℝ] ℝ)

theorem mem_moduleSpace {B : Finset V} {t : V} {r : ℕ} {θ g : G.Param} :
    g ∈ G.moduleSpace B t r θ ↔ g ∈ G.moduleSupp B ∧ ⟪g, ∇ (G.moduleT B t r) θ⟫ = 0 := by
  unfold moduleSpace
  rw [Submodule.mem_inf, LinearMap.mem_ker, real_inner_comm]
  rfl

/-- The coordinate vector of an edge of `E(B)` is supported on `E(B)`. -/
theorem single_mem_moduleSupp {B : Finset V} (e : G.Edge) (he : e.1 ∈ G.moduleEdges B) :
    (EuclideanSpace.single (Sum.inl e : G.Index) (1 : ℝ)) ∈ G.moduleSupp B := by
  refine ⟨fun a v ha hv => ?_, fun v => ?_⟩
  · unfold weight
    split_ifs with h
    · have hne : (⟨(a, v), h⟩ : G.Edge) ≠ e := by
        rintro rfl
        rcases (mem_moduleEdges.mp he).2 with h' | h'
        · exact ha h'
        · exact hv h'
      simp [hne]
    · rfl
  · unfold bias
    split_ifs <;> simp

/-- `dim {g supported on E(B)} ≥ |E(B)|`. -/
theorem card_moduleEdges_le_finrank_moduleSupp (B : Finset V) :
    (G.moduleEdges B).card ≤ finrank ℝ (G.moduleSupp B) := by
  let f : G.moduleEdges B → G.Param := fun e =>
    EuclideanSpace.single (Sum.inl ⟨e.1, (mem_moduleEdges.mp e.2).1⟩ : G.Index) (1 : ℝ)
  have hinj : Function.Injective
      fun e : G.moduleEdges B => (Sum.inl ⟨e.1, (mem_moduleEdges.mp e.2).1⟩ : G.Index) := by
    intro e e' h
    simp only [Sum.inl.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext h
  have hli : LinearIndependent ℝ f := by
    have h := (EuclideanSpace.basisFun G.Index ℝ).orthonormal.linearIndependent.comp _ hinj
    have e : f = (⇑(EuclideanSpace.basisFun G.Index ℝ)) ∘
        fun e : G.moduleEdges B => (Sum.inl ⟨e.1, (mem_moduleEdges.mp e.2).1⟩ : G.Index) := by
      funext e; simp [f]
    rw [e]; exact h
  have hspan : Submodule.span ℝ (Set.range f) ≤ G.moduleSupp B :=
    Submodule.span_le.mpr (by rintro _ ⟨e, rfl⟩; exact single_mem_moduleSupp _ e.2)
  have := Submodule.finrank_mono hspan
  rwa [finrank_span_eq_card hli, Fintype.card_coe] at this

/-- **`dim A(θ) ≥ |E(B)| - 1`** (Proposition `dag-prop:module` (a)). -/
theorem card_moduleEdges_le_finrank_moduleSpace_add_one (B : Finset V) (t : V) (r : ℕ)
    (θ : G.Param) : (G.moduleEdges B).card ≤ finrank ℝ (G.moduleSpace B t r θ) + 1 :=
  (card_moduleEdges_le_finrank_moduleSupp B).trans
    (finrank_le_finrank_inf_ker_add_one (G.moduleSupp B) _)

/-- `dim A(θ) ≥ |B| + val(B)`: the laws of a module are the `|B|` balances and `val(B)` more. -/
theorem IsPrivateModule.card_add_val_le_finrank_moduleSpace {B : Finset V} {u t : V}
    (M : G.IsPrivateModule B u t) (r : ℕ) (θ : G.Param) :
    B.card + G.val B ≤ finrank ℝ (G.moduleSpace B t r θ) := by
  have h1 := card_moduleEdges_le_finrank_moduleSpace_add_one B t r θ
  have h2 := M.card_add_one_add_val
  omega

/-! ### A reference parameter with a prescribed value of `T` -/

variable (G) in
/-- The parameter with the weights `1` on the edges into `B`, `0` on the edges out of `B`, and
the weights and biases of `θ` elsewhere. -/
noncomputable def refBase (B : Finset V) (θ : G.Param) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => if e.1.2 ∈ B then 1 else if e.1.1 ∈ B then 0 else θ (Sum.inl e)
    | Sum.inr v => θ (Sum.inr v)

variable (G) in
/-- The parameter with the weights `1` on the edges from `B` to the outside, and `0`
elsewhere. -/
noncomputable def refDir (B : Finset V) : G.Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl e => if e.1.2 ∈ B then 0 else if e.1.1 ∈ B then 1 else 0
    | Sum.inr _ => 0

theorem weight_refBase (B : Finset V) (θ : G.Param) (a v : V) :
    weight (G.refBase B θ) a v
      = if G.adj a v then (if v ∈ B then 1 else if a ∈ B then 0 else weight θ a v) else 0 := by
  unfold weight
  split_ifs <;> simp_all [refBase]

theorem bias_refBase (B : Finset V) (θ : G.Param) (v : V) :
    bias (G.refBase B θ) v = bias θ v := by
  unfold bias
  split_ifs <;> simp_all [refBase]

theorem weight_refDir (B : Finset V) (a v : V) :
    weight (G.refDir B) a v = if G.adj a v ∧ v ∉ B ∧ a ∈ B then 1 else 0 := by
  unfold weight
  split_ifs <;> simp_all [refDir]

theorem bias_refDir (B : Finset V) (v : V) : bias (G.refDir B) v = 0 := by
  unfold bias
  split_ifs <;> simp_all [refDir]

namespace IsPrivateModule

variable {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t)
include M

/-- `T(base + s dir) = s T(base + dir)`. -/
theorem moduleT_ref (r : ℕ) (θ : G.Param) (s : ℝ) :
    G.moduleT B t r (G.refBase B θ + s • G.refDir B)
      = s * G.moduleT B t r (G.refBase B θ + G.refDir B) := by
  refine moduleT_smul_congr r (fun a b hb => ?_) (fun b hb => ?_)
  · simp [weight_refDir, hb]
  · by_cases h : G.adj b t <;>
      simp [weight_refBase, weight_refDir, hb, M.exit_notMem, h]

/-- With the weights `1` on all edges of `E(B)`, every `τ_b` is at least `1`. -/
theorem one_le_tau_ref (r : ℕ) (θ : G.Param) {b : V} (hb : b ∈ B) :
    1 ≤ G.tau B r (G.refBase B θ + G.refDir B) b := by
  induction b using G.acyclic.induction with
  | _ b ih =>
    rw [tau_of_mem r _ hb]
    refine one_le_pow₀ ?_
    have hw : ∀ a, weight (G.refBase B θ + G.refDir B) a b = if G.adj a b then 1 else 0 := by
      intro a
      by_cases h : G.adj a b <;> simp [weight_refBase, weight_refDir, hb, h]
    have hτ : ∀ a, G.adj a b → 1 ≤ G.tau B r (G.refBase B θ + G.refDir B) a := by
      intro a ha
      rcases M.ant b hb a ha with haB | rfl
      · exact ih a ha haB
      · rw [tau_of_notMem r _ M.entry_notMem]
    obtain ⟨a₀, ha₀⟩ := (M.hidden b hb).1
    have hnn : ∀ a ∈ (univ : Finset V),
        0 ≤ weight (G.refBase B θ + G.refDir B) a b * G.tau B r (G.refBase B θ + G.refDir B) a := by
      intro a _
      rw [hw]
      split_ifs with ha
      · have := hτ a ha; linarith
      · simp
    refine le_trans ?_ (Finset.single_le_sum hnn (mem_univ a₀))
    rw [hw]
    simp only [ha₀, ↓reduceIte, one_mul]
    exact hτ a₀ ha₀

/-- With the weights `1` on all edges of `E(B)`, `T` is positive. In particular `T` is not the
zero polynomial. -/
theorem moduleT_ref_pos (r : ℕ) (θ : G.Param) :
    0 < G.moduleT B t r (G.refBase B θ + G.refDir B) := by
  obtain ⟨b₀, hb₀, hb₀t⟩ := M.exists_adj_exit
  have hw : ∀ b ∈ B, weight (G.refBase B θ + G.refDir B) b t = if G.adj b t then 1 else 0 := by
    intro b hb
    by_cases h : G.adj b t <;> simp [weight_refBase, weight_refDir, hb, M.exit_notMem, h]
  have hnn : ∀ b ∈ B,
      0 ≤ weight (G.refBase B θ + G.refDir B) b t * G.tau B r (G.refBase B θ + G.refDir B) b := by
    intro b hb
    rw [hw b hb]
    split_ifs
    · have := M.one_le_tau_ref r θ hb; linarith
    · simp
  have h1 := Finset.single_le_sum hnn hb₀
  rw [hw b₀ hb₀] at h1
  simp only [hb₀t, ↓reduceIte, one_mul] at h1
  have h2 := M.one_le_tau_ref r θ hb₀
  unfold moduleT
  linarith

/-! ### Proposition `dag-prop:module` (a) -/

/-- **Proposition `dag-prop:module` (a), infinitesimal form.** Let `σ(z) = z^r`, and let the
neurons of the module carry no bias. Every vector `g` which is supported on the edges of `E(B)`
and orthogonal to `∇T(θ)` lies in the kernel `N(θ)`. -/
theorem mem_kernel_of_mem_moduleSpace (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) {θ g : G.Param}
    (hg : g ∈ G.moduleSpace B t r θ) : g ∈ (G.family (fun z => z ^ r) ∅).kernel θ := by
  obtain ⟨hsupp, hperp⟩ := mem_moduleSpace.mp hg
  intro x _ o
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => differentiableAt_pow r
  have hadm : ∀ θ' : G.Param, x ∈ G.admissible (fun z => z ^ r) ∅ θ' :=
    fun θ' v _ => Set.notMem_empty _
  have hoB : (o : V) ∉ B := fun h => (M.hidden _ h).2.elim fun c hc => o.2.2 c hc
  set T₁ := G.moduleT B t r (G.refBase B θ + G.refDir B) with hT₁
  have hT₁pos : 0 < T₁ := M.moduleT_ref_pos r θ
  set p : ℝ → G.Param := fun τ =>
    G.refBase B θ + (G.moduleT B t r (θ + τ • g) / T₁) • G.refDir B with hp
  have hcongr : ∀ τ : ℝ, G.pre (fun z => z ^ r) (θ + τ • g) x o
      = G.pre (fun z => z ^ r) (p τ) x o := by
    intro τ
    refine M.pre_congr r hunb ?_ ?_ ?_ x hoB
    · intro a v ha hv
      rw [weight_add, weight_smul, hsupp.1 a v ha hv, weight_add, weight_smul, weight_refBase,
        weight_refDir]
      by_cases h : G.adj a v <;> simp [h, ha, hv, weight_of_not_adj]
    · intro v
      rw [bias_add, bias_smul, hsupp.2 v, bias_add, bias_smul, bias_refBase, bias_refDir]
      ring
    · rw [M.moduleT_ref r θ]
      show _ = _ / T₁ * T₁
      field_simp
  have h1 : HasDerivAt (fun τ : ℝ => G.moduleT B t r (θ + τ • g)) 0 0 := by
    have := hasDerivAt_line_of_differentiableAt (ζ := g) (differentiableAt_moduleT B t r θ)
    rwa [hperp] at this
  have h2 : HasDerivAt p 0 0 := by
    have := ((h1.div_const T₁).smul_const (G.refDir B)).const_add (G.refBase B θ)
    exact this.congr_deriv (by simp)
  have h3 := (differentiableAt_pre hK (hadm (p 0)) (o : V)).hasFDerivAt.comp_hasDerivAt 0 h2
  have h4 : HasDerivAt (fun τ : ℝ => G.pre (fun z => z ^ r) (θ + τ • g) x o) 0 0 := by
    have e : (fun τ : ℝ => G.pre (fun z => z ^ r) (θ + τ • g) x o)
        = (fun θ' => G.pre (fun z => z ^ r) θ' x o) ∘ p := funext hcongr
    rw [e]
    simpa using h3
  exact inner_gradient_eq_of_hasDerivAt_line (differentiableAt_pre hK (hadm θ) (o : V)) h4

omit M in
/-- A function on an open set which depends only on the weights of the edges of `E(B)` has a
gradient supported on `E(B)`. -/
theorem gradient_mem_moduleSupp {U : Set G.Param} (hU : IsOpen U) {η : G.Param → ℝ}
    (hs : ∀ θ ∈ U, ∀ θ' ∈ U, (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) →
      η θ = η θ') {θ : G.Param} (hθ : θ ∈ U) (hd : DifferentiableAt ℝ η θ) :
    ∇ η θ ∈ G.moduleSupp B := by
  -- the gradient is orthogonal to every direction which vanishes on `E(B)`
  have key : ∀ ξ : G.Param, (∀ a v, a ∈ B ∨ v ∈ B → weight ξ a v = 0) → ⟪ξ, ∇ η θ⟫ = 0 := by
    intro ξ hξ
    have hev : ∀ᶠ τ : ℝ in 𝓝 0, θ + τ • ξ ∈ U := by
      have hc : ContinuousAt (fun τ : ℝ => θ + τ • ξ) 0 := (hasDerivAt_line θ ξ 0).continuousAt
      exact hc.eventually (hU.mem_nhds (by simpa using hθ))
    have hconst : (fun τ : ℝ => η (θ + τ • ξ)) =ᶠ[𝓝 0] fun _ => η θ := by
      filter_upwards [hev] with τ hτ
      refine hs _ hτ _ hθ fun a v hav => ?_
      rw [weight_add, weight_smul, hξ a v hav]; ring
    exact inner_gradient_eq_of_hasDerivAt_line hd
      ((hasDerivAt_const (0 : ℝ) (η θ)).congr_of_eventuallyEq hconst)
  have hcoord : ∀ i : G.Index, ⟪EuclideanSpace.single i (1 : ℝ), ∇ η θ⟫ = (∇ η θ) i := by
    intro i
    rw [EuclideanSpace.inner_single_left]
    simp
  refine ⟨fun a v ha hv => ?_, fun v => ?_⟩
  · unfold weight
    split_ifs with h
    · rw [← hcoord]
      refine key _ fun a' v' hav' => ?_
      unfold weight
      split_ifs with h'
      · have hne : (⟨(a', v'), h'⟩ : G.Edge) ≠ ⟨(a, v), h⟩ := by
          intro e
          have e' := congrArg Subtype.val e
          simp only [Prod.mk.injEq] at e'
          rcases hav' with h'' | h''
          · exact ha (e'.1 ▸ h'')
          · exact hv (e'.2 ▸ h'')
        simp [hne]
      · rfl
    · rfl
  · unfold bias
    split_ifs with h
    · rw [← hcoord]
      refine key _ fun a' v' _ => ?_
      unfold weight
      split_ifs <;> simp
    · rfl

/-- **Proposition `dag-prop:module` (a), first statement.** Let `σ(z) = z^r`, and let the
neurons of the private module `(B, u, t)` carry no bias. Every `C¹` function `η` of
`s = (w_e)_{e ∈ E(B)}` with `⟨∇η, ∇T⟩ = 0` is a conservation law. -/
theorem isLaw (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) {U : Set G.Param} (hU : IsOpen U)
    {η : G.Param → ℝ} (hη : ContDiffOn ℝ 1 η U)
    (hs : ∀ θ ∈ U, ∀ θ' ∈ U, (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) →
      η θ = η θ')
    (hperp : ∀ θ ∈ U, ⟪∇ η θ, ∇ (G.moduleT B t r) θ⟫ = 0) :
    (G.family (fun z => z ^ r) ∅).IsLaw U η where
  isOpen := hU
  contDiffOn := hη
  orth := fun θ hθ => by
    have hd : DifferentiableAt ℝ η θ :=
      (hη.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hθ)
    exact M.mem_kernel_of_mem_moduleSpace r hunb
      (mem_moduleSpace.mpr ⟨gradient_mem_moduleSupp hU hs hθ hd, hperp θ hθ⟩)

/-- **The balances of the neurons of a module are among its laws** (Proposition
`dag-prop:module` (a), last statement): for `b ∈ B` the gradient `ζ_b(θ)` of `Λ_b` (with
`(p, q, r) = (1, 0, r)`, so that `-2Λ_b` is the balance `δ_b`) is supported on `E(B)`, and
`⟨ζ_b(θ), ∇T(θ)⟩ = 0`, because `T` is invariant under the rescaling of `b`. -/
theorem zeta_mem_moduleSpace (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) (θ : G.Param) {b : V}
    (hb : b ∈ B) : zeta 1 0 (r : ℝ) b θ ∈ G.moduleSpace B t r θ := by
  have hbt : t ≠ b := fun h => M.exit_notMem (h ▸ hb)
  refine mem_moduleSpace.mpr ⟨⟨fun a v ha hv => ?_, fun v => ?_⟩, ?_⟩
  · have h1 : v ≠ b := fun h => hv (h ▸ hb)
    have h2 : a ≠ b := fun h => ha (h ▸ hb)
    simp [weight_zeta, h1, h2]
  · rw [bias_zeta]
    by_cases h : v = b
    · subst h; simp [hunb v hb]
    · simp [h]
  · -- the curve of the rescalings of `b`
    set zin : G.Param := zeta 1 0 0 b θ with hzin
    set zout : G.Param := zeta 0 0 (-1) b θ with hzout
    set γ : ℝ → G.Param := fun lam => θ + (lam - 1) • zin + (lam⁻¹ ^ r - 1) • zout with hγ
    have hwγ : ∀ (lam : ℝ) (a v : V), weight (γ lam) a v
        = (if v = b then lam else 1) * (if a = b then lam⁻¹ ^ r else 1) * weight θ a v := by
      intro lam a v
      simp only [hγ, hzin, hzout, weight_add, weight_smul, weight_zeta]
      by_cases hv : v = b <;> by_cases ha : a = b
      · rw [hv, ha]
        simp [weight_of_not_adj θ (G.irrefl b)]
      · simp [hv, ha]; ring
      · simp [hv, ha]; ring
      · simp [hv, ha]
    have hconst : ∀ lam : ℝ, lam ≠ 0 → G.moduleT B t r (γ lam) = G.moduleT B t r θ := by
      intro lam hlam
      refine moduleT_rescale r hb (lam := lam) (mu := lam⁻¹ ^ r) ?_ (fun a v _ => hwγ lam a v)
        (fun b' _ => ?_)
      · rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
      · rw [hwγ lam b' t]; simp [hbt]
    have hγ1 : γ 1 = θ := by simp [hγ]
    have hdγ : HasDerivAt γ (zeta 1 0 (r : ℝ) b θ) 1 := by
      have h1 : HasDerivAt (fun lam : ℝ => (lam - 1) • zin) ((1 : ℝ) • zin) 1 :=
        ((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const zin
      have h2 : HasDerivAt (fun lam : ℝ => (lam⁻¹ ^ r - 1) • zout)
          ((r * (1 : ℝ)⁻¹ ^ (r - 1) * -((1 : ℝ) ^ 2)⁻¹) • zout) 1 :=
        (((hasDerivAt_inv (one_ne_zero (α := ℝ))).pow r).sub_const 1).smul_const zout
      have h3 := (h1.add h2).const_add θ
      have e : (1 : ℝ) • zin + (r * (1 : ℝ)⁻¹ ^ (r - 1) * -((1 : ℝ) ^ 2)⁻¹) • zout
          = zeta 1 0 (r : ℝ) b θ := by
        refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
        · simp only [hzin, hzout, weight_add, weight_smul, weight_zeta]
          split_ifs <;> simp
        · simp only [hzin, hzout, bias_add, bias_smul, bias_zeta]
          split_ifs <;> simp
      rw [← e]
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam => ?_)
      show θ + (lam - 1) • zin + (lam⁻¹ ^ r - 1) • zout
        = θ + ((lam - 1) • zin + (lam⁻¹ ^ r - 1) • zout)
      rw [add_assoc]
    have hT := (differentiableAt_moduleT B t r (γ 1)).hasFDerivAt.comp_hasDerivAt 1 hdγ
    rw [hγ1] at hT
    have hev : (G.moduleT B t r ∘ γ) =ᶠ[𝓝 1] fun _ => G.moduleT B t r θ := by
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℝ))] with lam hlam
      exact hconst lam hlam
    have h0 := (hasDerivAt_const (1 : ℝ) (G.moduleT B t r θ)).congr_of_eventuallyEq hev
    rw [inner_gradient_eq_fderiv]
    exact hT.unique h0

end IsPrivateModule

/-! ### Proposition `dag-prop:module` (b): several modules -/

section family

variable {ι : Type*} [Fintype ι] {B : ι → Finset V} {u t : ι → V}

variable (G B) in
/-- The hidden neurons outside of all modules. -/
abbrev Outside : Type _ := {v : V // G.IsHidden v ∧ ∀ i, v ∉ B i}

variable (G B t) in
/-- The map `((g_i)_i, (c_v)_v) ↦ ∑_i g_i + ∑_v c_v ζ_v(θ)`, where `g_i ∈ A_i(θ)` and `v` runs
through the hidden neurons outside of the modules. Its range is the space spanned by the
gradients of all laws of Proposition `dag-prop:module` (b). -/
noncomputable def lawMap (r : ℕ) (θ : G.Param) :
    (((i : ι) → G.moduleSpace (B i) (t i) r θ) × (G.Outside B → ℝ)) →ₗ[ℝ] G.Param where
  toFun p := ∑ i, (p.1 i : G.Param) + ∑ v, p.2 v • zeta 1 0 (r : ℝ) v.1 θ
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul,
      RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul]

variable (G B t) in
/-- **The space spanned by the gradients of the laws of Proposition `dag-prop:module` (b)** at
`θ`: the spaces `A_i(θ)` of the modules and the gradients of the balances of the hidden neurons
outside of the modules. -/
noncomputable def lawSpace (r : ℕ) (θ : G.Param) : Submodule ℝ G.Param :=
  LinearMap.range (G.lawMap B t r θ)

theorem moduleSpace_le_lawSpace (r : ℕ) (θ : G.Param) (i : ι) :
    G.moduleSpace (B i) (t i) r θ ≤ G.lawSpace B t r θ := by
  intro g hg
  refine ⟨(Pi.single i ⟨g, hg⟩, 0), ?_⟩
  show ∑ j, ((Pi.single i (⟨g, hg⟩ : G.moduleSpace (B i) (t i) r θ) :
      (j : ι) → G.moduleSpace (B j) (t j) r θ) j : G.Param)
      + ∑ v : G.Outside B, (0 : G.Outside B → ℝ) v • zeta 1 0 (r : ℝ) v.1 θ = g
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (mem_univ i) h

theorem zeta_mem_lawSpace (r : ℕ) (θ : G.Param) (v : G.Outside B) :
    zeta 1 0 (r : ℝ) v.1 θ ∈ G.lawSpace B t r θ := by
  refine ⟨(0, Pi.single v 1), ?_⟩
  show ∑ j, (((0 : (j : ι) → G.moduleSpace (B j) (t j) r θ) j : G.moduleSpace (B j) (t j) r θ)
      : G.Param) + ∑ w : G.Outside B, (Pi.single v (1 : ℝ) : G.Outside B → ℝ) w
        • zeta 1 0 (r : ℝ) w.1 θ = zeta 1 0 (r : ℝ) v.1 θ
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [Pi.single_eq_of_ne hw]
  · intro h; exact absurd (mem_univ v) h

variable (M : ∀ i, G.IsPrivateModule (B i) (u i) (t i))
include M

/-- **The gradients of the laws of the modules and of the balances lie in the kernel**:
`lawSpace ≤ N(θ)`, for `σ(z) = z^r`, `r ≥ 1`, if the neurons of the modules carry no bias. -/
theorem lawSpace_le_kernel {r : ℕ} (hr : r ≠ 0) (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (θ : G.Param) : G.lawSpace B t r θ ≤ (G.family (fun z => z ^ r) ∅).kernel θ := by
  rintro _ ⟨p, rfl⟩
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => differentiableAt_pow r
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    (Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_)
  · exact (M i).mem_kernel_of_mem_moduleSpace r (hunb i) (p.1 i).2
  · exact zeta_mem_kernel (propertyH₀_monomial hr) hK v.2.1 (Or.inr rfl) θ

/-- A vector of `A_j(θ)` is orthogonal to `∇T_i(θ)` for `i ≠ j`, if `E(B_i)` and `E(B_j)` are
disjoint. -/
theorem inner_gradient_moduleT_of_mem_moduleSupp_of_disjoint (r : ℕ) {i j : ι}
    (hd : Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) {θ g : G.Param}
    (hg : g ∈ G.moduleSupp (B j)) : ⟪g, ∇ (G.moduleT (B i) (t i) r) θ⟫ = 0 := by
  have hzero : ∀ a v, (a ∈ B i ∨ v ∈ B i) → weight g a v = 0 := by
    intro a v hav
    by_cases h : G.adj a v
    · have h1 : (a, v) ∈ G.moduleEdges (B i) := mem_moduleEdges.mpr ⟨h, hav⟩
      have h2 : (a, v) ∉ G.moduleEdges (B j) := Finset.disjoint_left.mp hd h1
      rw [mem_moduleEdges] at h2
      exact hg.1 a v (fun h' => h2 ⟨h, Or.inl h'⟩) (fun h' => h2 ⟨h, Or.inr h'⟩)
    · exact weight_of_not_adj g h
  have := inner_gradient_moduleT (t := t i) (θ := θ) (c := 0) r
    (fun a b hb => hzero a b (Or.inr hb))
    (fun b hb => by rw [hzero b (t i) (Or.inl hb), zero_mul])
  rwa [zero_mul] at this

/-- The pairing of the gradient of the balance of a neuron `v` outside of the module `B_i`
with `∇T_i`: it vanishes unless `v` is the entry or the exit, and for the exit it is `T_i` (by
Euler's identity). -/
theorem inner_zeta_gradient_moduleT (r : ℕ) (θ : G.Param) (i : ι) {v : V} (hv : v ∉ B i)
    (hvu : v ≠ u i) :
    ⟪zeta 1 0 (r : ℝ) v θ, ∇ (G.moduleT (B i) (t i) r) θ⟫
      = (if v = t i then 1 else 0) * G.moduleT (B i) (t i) r θ := by
  refine inner_gradient_moduleT r (fun a b hb => ?_) (fun b hb => ?_)
  · have hbv : b ≠ v := fun h => hv (h ▸ hb)
    rw [weight_zeta]
    by_cases hav : a = v
    · subst hav
      have : ¬ G.adj a b := fun h => by
        rcases (M i).ant b hb a h with h' | h'
        · exact hv h'
        · exact hvu h'
      simp [hbv, weight_of_not_adj θ this]
    · simp [hbv, hav]
  · have hbv : b ≠ v := fun h => hv (h ▸ hb)
    rw [weight_zeta]
    by_cases htv : t i = v
    · simp [htv, hbv]
    · have htv' : v ≠ t i := fun h => htv h.symm
      simp [htv, htv', hbv]

/-- **Independence** (Proposition `dag-prop:module` (b)). Let the sets `E(B_i)` be pairwise
disjoint. At every `θ` such that `T_i(θ) ≠ 0` for all `i`, and such that every hidden neuron
outside of the modules either is the exit of a module, or has an incoming edge with nonzero
weight from a vertex outside of the modules, the spaces `A_i(θ)` and the gradients of the
balances of the hidden neurons outside of the modules are independent. -/
theorem injective_lawMap (r : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j)))
    {θ : G.Param} (hT : ∀ i, G.moduleT (B i) (t i) r θ ≠ 0)
    (hnd : ∀ v : G.Outside B,
      (∃ a, G.adj a v.1 ∧ (∀ i, a ∉ B i) ∧ weight θ a v.1 ≠ 0) ∨ ∃ i, t i = v.1) :
    Function.Injective (G.lawMap B t r θ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨g, c⟩ h0
  have h0' : ∑ i, (g i : G.Param) + ∑ v : G.Outside B, c v • zeta 1 0 (r : ℝ) v.1 θ = 0 := h0
  have hsingle : ∀ (v : V) (hv : G.IsHidden v ∧ ∀ i, v ∉ B i) (f : V → ℝ),
      ∑ w : G.Outside B, c w * (if v = w.1 then f w.1 else 0) = c ⟨v, hv⟩ * f v := by
    intro v hv f
    rw [Finset.sum_eq_single (⟨v, hv⟩ : G.Outside B)]
    · simp
    · intro w _ hw
      have : v ≠ w.1 := fun h => hw (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  -- step 1: the coefficients of the balances vanish
  have hc : ∀ (v : V) (hv : G.IsHidden v ∧ ∀ i, v ∉ B i), c ⟨v, hv⟩ = 0 := by
    intro v
    induction v using G.acyclic.transGen.induction with
    | _ v ih =>
      intro hv
      rcases hnd ⟨v, hv⟩ with ⟨a, hav, haB, hne⟩ | ⟨i, hi⟩
      · -- the coordinate of the edge `a → v`
        have h1 := congrArg (fun ξ : G.Param => weight ξ a v) h0'
        simp only [weight_add, weight_sum, weight_smul, weight_zero] at h1
        have hg0 : ∀ i, weight (g i : G.Param) a v = 0 :=
          fun i => (mem_moduleSpace.mp (g i).2).1.1 a v (haB i) (hv.2 i)
        simp only [hg0, Finset.sum_const_zero, zero_add, weight_zeta, mul_add,
          Finset.sum_add_distrib] at h1
        rw [hsingle v hv (fun _ => 1 * weight θ a v)] at h1
        have h2 : ∑ w : G.Outside B, c w * (if a = w.1 then -(r * weight θ a v) else 0) = 0 := by
          by_cases ha : G.IsHidden a
          · have := hsingle a ⟨ha, haB⟩ (fun _ => -(r * weight θ a v))
            rw [this, ih a (.single hav) ⟨ha, haB⟩, zero_mul]
          · refine Finset.sum_eq_zero fun w _ => ?_
            have : a ≠ w.1 := fun h => ha (h ▸ w.2.1)
            simp [this]
        rw [h2, add_zero, one_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_right hne
      · -- `v` is the exit of the module `B_i`: pair with `∇T_i`
        subst hi
        have h1 := congrArg (fun ξ : G.Param => ⟪ξ, ∇ (G.moduleT (B i) (t i) r) θ⟫) h0'
        simp only [inner_add_left, sum_inner, inner_smul_left, inner_zero_left,
          RCLike.conj_to_real] at h1
        have hg0 : ∀ j, ⟪(g j : G.Param), ∇ (G.moduleT (B i) (t i) r) θ⟫ = 0 := by
          intro j
          by_cases hij : j = i
          · subst hij; exact (mem_moduleSpace.mp (g j).2).2
          · exact inner_gradient_moduleT_of_mem_moduleSupp_of_disjoint M r
              (hdisj i j (fun h => hij h.symm)) (mem_moduleSpace.mp (g j).2).1
        simp only [hg0, Finset.sum_const_zero, zero_add] at h1
        rw [Finset.sum_eq_single (⟨t i, hv⟩ : G.Outside B)] at h1
        · rw [inner_zeta_gradient_moduleT M r θ i (M i).exit_notMem
            (fun h => (M i).entry_ne_exit h.symm)] at h1
          simp only [↓reduceIte, one_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_right (hT i)
        · intro w _ hw
          by_cases hwu : w.1 = u i
          · obtain ⟨n, -, hn⟩ := (M i).exists_path
            have : c w = 0 := by
              have := ih w.1 (hwu ▸ hn.transGen) w.2
              simpa using this
            rw [this, zero_mul]
          · rw [inner_zeta_gradient_moduleT M r θ i (w.2.2 i) hwu]
            have : w.1 ≠ t i := fun h => hw (Subtype.ext h)
            simp [this]
        · intro h; exact absurd (mem_univ _) h
  -- step 2: the components in the modules vanish
  have hc' : c = 0 := funext fun w => hc w.1 w.2
  subst hc'
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h0'
  have hg : ∀ i, (g i : G.Param) = 0 := by
    intro i
    obtain ⟨hsupp, -⟩ := mem_moduleSpace.mp (g i).2
    refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · rw [weight_zero]
      by_cases hav : G.adj a v ∧ (a ∈ B i ∨ v ∈ B i)
      · have h1 := congrArg (fun ξ : G.Param => weight ξ a v) h0'
        simp only [weight_sum, weight_zero] at h1
        rw [Finset.sum_eq_single i] at h1
        · exact h1
        · intro j _ hji
          have h2 : (a, v) ∉ G.moduleEdges (B j) :=
            Finset.disjoint_left.mp (hdisj i j (fun h => hji h.symm))
              (mem_moduleEdges.mpr hav)
          rw [mem_moduleEdges] at h2
          exact (mem_moduleSpace.mp (g j).2).1.1 a v (fun h' => h2 ⟨hav.1, Or.inl h'⟩)
            (fun h' => h2 ⟨hav.1, Or.inr h'⟩)
        · intro h; exact absurd (mem_univ _) h
      · by_cases h : G.adj a v
        · have h2 : a ∉ B i ∧ v ∉ B i := by
            constructor
            · exact fun h' => hav ⟨h, Or.inl h'⟩
            · exact fun h' => hav ⟨h, Or.inr h'⟩
          exact hsupp.1 a v h2.1 h2.2
        · exact weight_of_not_adj _ h
    · rw [bias_zero]; exact hsupp.2 v
  refine Prod.ext (funext fun i => Subtype.ext (hg i)) rfl

/-- The modules of a family with pairwise disjoint sets `E(B_i)` and the hidden neurons outside
of the modules together are the hidden neurons: `|outside| + ∑_i |B_i| = S`. -/
theorem card_outside_add_sum_card
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j))) :
    Fintype.card (G.Outside B) + ∑ i, (B i).card = Fintype.card G.Hidden := by
  have hBd : ((univ : Finset ι) : Set ι).PairwiseDisjoint B := fun i _ j _ hij =>
    disjoint_of_disjoint_moduleEdges (M i).hidden (hdisj i j hij)
  rw [← Finset.card_biUnion hBd, Fintype.card_subtype, Fintype.card_subtype,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact h.1
      · exact (M i).hidden v hi
    · intro hv
      by_cases h : ∃ i, v ∈ B i
      · exact Or.inr h
      · exact Or.inl ⟨hv, fun i hi => h ⟨i, hi⟩⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hv hv'
    obtain ⟨i, hi⟩ := hv'
    exact hv.2 i hi

/-- **Proposition `dag-prop:module` (b), count.** At the parameters of `injective_lawMap`, the
gradients of the laws of the modules and of the balances span a space of dimension at least
`S + ∑_i val(B_i)`. -/
theorem card_hidden_add_sum_val_le_finrank_lawSpace (r : ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j)))
    {θ : G.Param} (hT : ∀ i, G.moduleT (B i) (t i) r θ ≠ 0)
    (hnd : ∀ v : G.Outside B,
      (∃ a, G.adj a v.1 ∧ (∀ i, a ∉ B i) ∧ weight θ a v.1 ≠ 0) ∨ ∃ i, t i = v.1) :
    Fintype.card G.Hidden + ∑ i, G.val (B i) ≤ finrank ℝ (G.lawSpace B t r θ) := by
  have h1 : finrank ℝ (G.lawSpace B t r θ)
      = ∑ i, finrank ℝ (G.moduleSpace (B i) (t i) r θ) + Fintype.card (G.Outside B) := by
    unfold lawSpace
    rw [LinearMap.finrank_range_of_inj (injective_lawMap M r hdisj hT hnd), finrank_prod,
      finrank_pi_fintype, finrank_fintype_fun_eq_card]
  have h2 : ∑ i, ((B i).card + G.val (B i))
      ≤ ∑ i, finrank ℝ (G.moduleSpace (B i) (t i) r θ) :=
    Finset.sum_le_sum fun i _ => (M i).card_add_val_le_finrank_moduleSpace r θ
  have h3 := card_outside_add_sum_card M hdisj
  rw [Finset.sum_add_distrib] at h2
  omega

/-- **Proposition `dag-prop:module` (b) / Section `dag-sec:modules`, `K ≤ D - S - m(G)`, at the
level of the kernel:**
`dim N(θ) ≥ S + ∑_i val(B_i)` at the parameters of `injective_lawMap`, for `σ(z) = z^r`,
`r ≥ 1`, if the neurons of the modules carry no bias. -/
theorem card_hidden_add_sum_val_le_finrank_kernel {r : ℕ} (hr : r ≠ 0)
    (hunb : ∀ i, ∀ b ∈ B i, ¬ G.biased b)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G.moduleEdges (B i)) (G.moduleEdges (B j)))
    {θ : G.Param} (hT : ∀ i, G.moduleT (B i) (t i) r θ ≠ 0)
    (hnd : ∀ v : G.Outside B,
      (∃ a, G.adj a v.1 ∧ (∀ i, a ∉ B i) ∧ weight θ a v.1 ≠ 0) ∨ ∃ i, t i = v.1) :
    Fintype.card G.Hidden + ∑ i, G.val (B i)
      ≤ finrank ℝ ((G.family (fun z => z ^ r) ∅).kernel θ) :=
  (card_hidden_add_sum_val_le_finrank_lawSpace M r hdisj hT hnd).trans
    (Submodule.finrank_mono (lawSpace_le_kernel M hr hunb θ))

end family

end Graph

end ConservationLaws
