/-
The laws of a private module, including the balances: Proposition `dag-prop:module` (a), second
sentence, in full (sections/appendix/h-dag.tex).

Let `σ(z) = z^r` and let `(B, u, t)` be a private module whose neurons carry no bias, with the
polynomial `T` of Lemma `dag-lem:T`. Near every `θ₀` with `T(θ₀) ≠ 0` there are `|E(B)| - 1`
functions `η_j` of `s = (w_e)_{e ∈ E(B)}` with `⟨∇η_j, ∇T⟩ = 0` and independent gradients
(`DagModule.exists_module_laws`); the balances `Λ_b`, `b ∈ B`, are functions of this kind
(`DagModule.balance_of_kind`). All these gradients lie at `θ₀` in the space `A(θ₀)` of the vectors
supported on `E(B)` and orthogonal to `∇T(θ₀)`, of dimension `|E(B)| - 1`. Where every `b ∈ B`
has a nonzero incoming weight, the gradients `ζ_b` of the balances are independent, and the
exchange lemma replaces `|B|` of the `η_j` by the balances. Independence persists near `θ₀`.

* `ModBalances.linearIndependent_zeta_of_subset`: the vectors `ζ_v`, `v ∈ P`, are independent
  where every `v ∈ P` has an incoming edge with `p w_{av} ≠ 0`.
* `ModBalances.module_laws_with_balances`: **Proposition `dag-prop:module` (a), second
  sentence.** With `g = T · ∏_{b ∈ B} ∑_a w_{ab}²`, real-analytic and not identically zero: near
  every `θ₀` with `g(θ₀) ≠ 0` there are `|E(B)| - 1` laws of the kind of the first sentence with
  independent gradients, among them the balances of the neurons of `B`.
-/
import ConservationLaws.Appendix.DagModuleLaws
import ConservationLaws.ForMathlib.LinearIndependentExchange

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace ModBalances

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The vectors `ζ_v(θ)`, `v ∈ P`, are linearly independent at every `θ` at which every `v ∈ P`
has an incoming edge `a → v` with `p w_{av} ≠ 0`. -/
theorem linearIndependent_zeta_of_subset (p q r : ℝ) (P : Finset V) (θ : G.Param)
    (hnd : ∀ v ∈ P, ∃ a, G.adj a v ∧ p * weight θ a v ≠ 0) :
    LinearIndependent ℝ fun v : P => zeta p q r v.1 θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hw : ∀ a t : V, ∑ u : P, g u * weight (zeta p q r u.1 θ) a t = 0 := by
    intro a t
    have := congrArg (fun ξ : G.Param => weight ξ a t) hg
    simpa [weight_sum] using this
  have hsingle : ∀ (v : V) (hv : v ∈ P) (c : ℝ),
      ∑ u : P, g u * (if v = u.1 then c else 0) = g ⟨v, hv⟩ * c := by
    intro v hv c
    rw [Finset.sum_eq_single (⟨v, hv⟩ : P)]
    · simp
    · intro u _ hu
      have : v ≠ u.1 := fun h => hu (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  rintro ⟨v, hv⟩
  induction v using G.acyclic.induction with
  | _ v ih =>
    obtain ⟨a, hav, hne⟩ := hnd v hv
    have h1 := hw a v
    simp only [weight_zeta, mul_add, sum_add_distrib] at h1
    rw [hsingle v hv] at h1
    have h2 : ∑ u : P, g u * (if a = u.1 then -(r * weight θ a v) else 0) = 0 := by
      by_cases ha : a ∈ P
      · rw [hsingle a ha, ih a hav ha, zero_mul]
      · refine Finset.sum_eq_zero fun u _ => ?_
        have : a ≠ u.1 := fun h => ha (h ▸ u.2)
        simp [this]
    rw [h2, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hne

variable {B : Finset V} {u t : V}

/-- The generic condition of `module_laws_with_balances`: `T(θ) ∏_{b ∈ B} ∑_a w_{ab}²`. -/
noncomputable def genericFactor (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) : ℝ :=
  G.moduleT B t r θ * ∏ b ∈ B, ∑ a, weight θ a b ^ 2

theorem genericFactor_ne_zero_iff (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) :
    genericFactor B t r θ ≠ 0 ↔
      G.moduleT B t r θ ≠ 0 ∧ ∀ b ∈ B, ∃ a, G.adj a b ∧ weight θ a b ≠ 0 := by
  unfold genericFactor
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine and_congr_right fun _ => forall₂_congr fun b _ => ?_
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine h (Finset.sum_eq_zero fun a _ => ?_)
    by_cases hab : G.adj a b
    · rw [hc a hab]; ring
    · simp [weight, hab]
  · rintro ⟨a, -, ha⟩
    refine (Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a, mem_univ a, ?_⟩).ne'
    positivity

theorem analyticOnNhd_genericFactor (B : Finset V) (t : V) (r : ℕ) :
    AnalyticOnNhd ℝ (genericFactor (G := G) B t r) Set.univ := by
  intro θ _
  refine AnalyticAt.fun_mul (analyticOnNhd_moduleT B t r θ (Set.mem_univ θ))
    (Finset.analyticAt_fun_prod _ fun b _ => Finset.analyticAt_fun_sum _ fun a _ => ?_)
  have : (fun θ : G.Param => weight θ a b ^ 2) = fun θ => (weightL a b θ) ^ 2 := by
    funext θ; rw [weightL_apply]
  rw [this]
  exact ((weightL a b).analyticAt θ).pow 2

/-- **Proposition `dag-prop:module` (a), second sentence.** Let `σ(z) = z^r`, and let `(B, u, t)`
be a private module whose neurons carry no bias, with the polynomial `T` of Lemma `dag-lem:T`.
Put `g(θ) = T(θ) ∏_{b ∈ B} ∑_a w_{ab}²`. Then `g` is real-analytic and not identically zero,
`g(θ) ≠ 0` exactly when `T(θ) ≠ 0` and every `b ∈ B` has a nonzero incoming weight, and at every
`θ₀` with `g(θ₀) ≠ 0`: in every neighbourhood of `θ₀` there is an open neighbourhood `U` of `θ₀`
carrying `|E(B)| - 1` smooth functions `η_j` of `s = (w_e)_{e ∈ E(B)}` with `⟨∇η_j, ∇T⟩ = 0` on
`U`, which are conservation laws of the network on `U` with linearly independent gradients at
every point of `U`, and among which are the balances `Λ_b` of all neurons `b ∈ B`
(`-2Λ_b = δ_b`). -/
theorem module_laws_with_balances (M : G.IsPrivateModule B u t) (r : ℕ)
    (hunb : ∀ b ∈ B, ¬ G.biased b) :
    AnalyticOnNhd ℝ (genericFactor (G := G) B t r) Set.univ ∧
    (∃ θ, genericFactor (G := G) B t r θ ≠ 0) ∧
    (∀ θ, genericFactor (G := G) B t r θ ≠ 0 ↔
      G.moduleT B t r θ ≠ 0 ∧ ∀ b ∈ B, ∃ a, G.adj a b ∧ weight θ a b ≠ 0) ∧
    ∀ θ₀ : G.Param, genericFactor (G := G) B t r θ₀ ≠ 0 →
      ∀ s ∈ 𝓝 θ₀, ∃ U ⊆ s, IsOpen U ∧ θ₀ ∈ U ∧
        ∃ η : Fin ((G.moduleEdges B).card - 1) → G.Param → ℝ,
          (∀ b ∈ B, ∃ j, η j = Lambda 1 0 (r : ℝ) b) ∧
          (∀ j, ContDiffOn ℝ ∞ (η j) U) ∧
          (∀ j, ∀ θ ∈ U, ∀ θ' ∈ U,
            (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) → η j θ = η j θ') ∧
          (∀ j, ∀ θ ∈ U, ⟪∇ (η j) θ, ∇ (G.moduleT B t r) θ⟫ = 0) ∧
          (∀ j, (G.family (fun z => z ^ r) ∅).IsLaw U (η j)) ∧
          ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (η j) θ := by
  refine ⟨analyticOnNhd_genericFactor B t r, ⟨G.refBase B 0 + G.refDir B, ?_⟩,
    genericFactor_ne_zero_iff B t r, fun θ₀ hg₀ s hs => ?_⟩
  · refine (genericFactor_ne_zero_iff B t r _).mpr ⟨(M.moduleT_ref_pos r 0).ne', fun b hb => ?_⟩
    obtain ⟨a, ha⟩ := (M.hidden b hb).1
    exact ⟨a, ha, by simp [weight_refBase, weight_refDir, hb, ha]⟩
  obtain ⟨hT₀, hnd⟩ := (genericFactor_ne_zero_iff B t r θ₀).mp hg₀
  set n := (G.moduleEdges B).card - 1 with hn
  obtain ⟨-, -, hmain⟩ := DagModule.exists_module_laws.{_, 0} M r hunb
  obtain ⟨U, hUs, hUo, hθU, η, hsm, hsdep, hperp, -, hli⟩ := (hmain θ₀ hT₀).1 s hs
  -- the space `A(θ₀)` has dimension `|E(B)| - 1`
  have hn0 : ∇ (G.moduleT B t r) θ₀ ≠ 0 := gradient_moduleT_ne_zero M.exit_notMem r hT₀
  have hA : finrank ℝ (G.moduleSpace B t r θ₀) = n := by
    have := (DagModule.rank_facts M r hn0).2
    omega
  have hηA : ∀ j, ∇ (η j) θ₀ ∈ G.moduleSpace B t r θ₀ := fun j =>
    mem_moduleSpace.mpr ⟨IsPrivateModule.gradient_mem_moduleSupp hUo (hsdep j) hθU
      (((hsm j).contDiffAt (hUo.mem_nhds hθU)).differentiableAt (by simp)), hperp j θ₀ hθU⟩
  have hζli : LinearIndependent ℝ fun b : B => ∇ (Lambda 1 0 (r : ℝ) b.1) θ₀ := by
    simp only [gradient_Lambda]
    exact linearIndependent_zeta_of_subset 1 0 r B θ₀ fun b hb => by simpa using hnd b hb
  have hζA : ∀ b : B, ∇ (Lambda 1 0 (r : ℝ) b.1) θ₀ ∈ G.moduleSpace B t r θ₀ := fun b => by
    rw [gradient_Lambda]
    exact M.zeta_mem_moduleSpace r hunb θ₀ b.2
  -- the exchange
  obtain ⟨c, -, hcB, hcli⟩ :=
    LinearIndependent.exists_injective_sumElim_comp hA (hli θ₀ hθU) hηA hζli hζA
  set H : Fin n → G.Param → ℝ :=
    fun j => Sum.elim (fun b : B => Lambda 1 0 (r : ℝ) b.1) η (c j) with hH
  have hgradH : ∀ θ j, ∇ (H j) θ
      = Sum.elim (fun b : B => ∇ (Lambda 1 0 (r : ℝ) b.1) θ) (fun j => ∇ (η j) θ) (c j) := by
    intro θ j
    simp only [hH]
    rcases c j with b | k <;> rfl
  have hli₀ : LinearIndependent ℝ fun j => ∇ (H j) θ₀ := by
    have e : (fun j => ∇ (H j) θ₀)
        = Sum.elim (fun b : B => ∇ (Lambda 1 0 (r : ℝ) b.1) θ₀) (fun j => ∇ (η j) θ₀) ∘ c := by
      funext j; exact hgradH θ₀ j
    rw [e]; exact hcli
  -- the properties of the members of the new family, on `U`
  have hHsm : ∀ j, ContDiffOn ℝ ∞ (H j) U := fun j => by
    simp only [hH]
    rcases c j with b | k
    · exact (contDiff_Lambda 1 0 _ _).contDiffOn
    · exact hsm k
  have hHsdep : ∀ j, ∀ θ ∈ U, ∀ θ' ∈ U,
      (∀ a v, a ∈ B ∨ v ∈ B → weight θ a v = weight θ' a v) → H j θ = H j θ' := by
    intro j θ hθ θ' hθ' hw
    simp only [hH]
    rcases c j with b | k
    · exact (DagModule.balance_of_kind M r hunb b.2).1 θ θ' hw
    · exact hsdep k θ hθ θ' hθ' hw
  have hHperp : ∀ j, ∀ θ ∈ U, ⟪∇ (H j) θ, ∇ (G.moduleT B t r) θ⟫ = 0 := by
    intro j θ hθ
    simp only [hH]
    rcases c j with b | k
    · exact (DagModule.balance_of_kind M r hunb b.2).2 θ
    · exact hperp k θ hθ
  -- independence persists near `θ₀`
  have hcont : ContinuousAt (fun θ j => ∇ (H j) θ) θ₀ :=
    continuousAt_pi.mpr fun j =>
      (Family.continuousOn_gradient hUo ((hHsm j).of_le (by simp))).continuousAt
        (hUo.mem_nhds hθU)
  obtain ⟨W, hWli, hWo, hθW⟩ := eventually_nhds_iff.mp (hcont.eventually hli₀.eventually)
  refine ⟨U ∩ W, fun θ hθ => hUs hθ.1, hUo.inter hWo, ⟨hθU, hθW⟩, H, fun b hb => ?_,
    fun j => (hHsm j).mono Set.inter_subset_left,
    fun j θ hθ θ' hθ' hw => hHsdep j θ hθ.1 θ' hθ'.1 hw,
    fun j θ hθ => hHperp j θ hθ.1, fun j => ?_, fun θ hθ => hWli θ hθ.2⟩
  · obtain ⟨j, hj⟩ := hcB ⟨b, hb⟩
    exact ⟨j, by simp only [hH, hj, Sum.elim_inl]⟩
  · exact M.isLaw r hunb (hUo.inter hWo)
      (((hHsm j).mono Set.inter_subset_left).of_le (by simp))
      (fun θ hθ θ' hθ' hw => hHsdep j θ hθ.1 θ' hθ'.1 hw) (fun θ hθ => hHperp j θ hθ.1)

end ModBalances

end Appendix

end ConservationLaws
