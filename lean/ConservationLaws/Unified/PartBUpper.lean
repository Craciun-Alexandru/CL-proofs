/-
The upper bound of Theorem `app-thm:monomial` (B), by the argument of the paper.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:bottleneck`, proof of Theorem
`app-thm:monomial` (B), "For the converse …".

Let `d_q = 1` with `1 ≤ q < h`, write `ϑ` for the weights `W_1, …, W_q` and `s` for
`W_{q+1}, …, W_h`, and let `f_θ(x) = T(s) g_ϑ(x)^μ`.

* Every element `Z` of the Lie algebra has the form `(A, φ ∇T)`: its component in `s` is a
  multiple of `∇T(s)`. This is the involutivity lemma `Family.LieGen.inner_eq_zero_of_involutive`
  (the terms with second derivatives of `T` cancel), applied through `Graph.inner_lawSpace_lieGen`.
* Euler's identity for `Λ_{q,1}`: `⟨∇Λ_{q,1}, ∇T⟩ = -r ⟨W_{q+1}, ∇_{W_{q+1}} T⟩ = -r^{h-q} T`
  (`Graph.IsPrivateModule.inner_zeta_entry_gradient_moduleT`), so a value `Z(θ)` with
  `T(s) ≠ 0` whose component in `ϑ` vanishes is zero.
* The laws `Λ_{ℓ,k}`, `ℓ < q`, are functions of `ϑ` with independent gradients. Counting gives
  `K(θ) ≤ D_head - S_head` (`layered.lieRank_add_card_hidden_head_le_of_form`).

For `q + 1 = h` the parameters `s` are the single weight `T = W_h`, every vector in `s` is a
multiple of `∇T`, and the argument reduces to the `S` balances.

* `layered.monomial_partB_paper`, `layered.monomial_count_paper`: Theorem `app-thm:monomial` (B)
  and the count `eq:excess`, with the lower bound by Lemma `app-m-lem:factor` and this upper
  bound. For `q = 0`, `layered.lieRank_le_one_of_input_one_of_form`: every field is a constant
  multiple of `∇T`, so the brackets vanish and `K ≤ 1`.
-/
import ConservationLaws.Unified.PartB
import ConservationLaws.DagRank

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Finset Module

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

namespace IsPrivateModule

variable {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t)
include M

/-- **`τ_b` is homogeneous of degree `r^{lev(b)}` in the weights of the edges out of the
entry**: if `θ'` has `c` times the weights of `θ` on the edges from `u` into `B`, and the same
weights on the other edges into `B`, then `τ_b(θ') = c^{r^{lev(b)}} τ_b(θ)`. -/
theorem tau_smul_entry (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (h : ∀ a b, b ∈ B → weight θ' a b = (if a = u then c else 1) * weight θ a b) {b : V}
    (hb : b ∈ B) : G.tau B r θ' b = c ^ r ^ M.lev b * G.tau B r θ b := by
  induction b using G.acyclic.induction with
  | _ b ih =>
    obtain ⟨k, hk⟩ : ∃ k, M.lev b = k + 1 := ⟨M.lev b - 1, by have := M.one_le_lev hb; omega⟩
    have hterm : ∀ a, weight θ' a b * G.tau B r θ' a
        = c ^ r ^ k * (weight θ a b * G.tau B r θ a) := by
      intro a
      by_cases ha : G.adj a b
      · have hlev : M.lev a = k := by have := M.lev_eq_of_adj hb ha; omega
        rcases M.ant b hb a ha with haB | rfl
        · have hau : a ≠ u := fun h => M.entry_notMem (h ▸ haB)
          rw [ih a ha haB, hlev, h a b hb]
          simp only [hau, ↓reduceIte]
          ring
        · have hk0 : k = 0 := by rw [← hlev, M.lev_entry]
          rw [tau_of_notMem r θ M.entry_notMem, tau_of_notMem r θ' M.entry_notMem, h _ b hb, hk0]
          simp
      · rw [weight_of_not_adj θ ha, weight_of_not_adj θ' ha]; ring
    rw [tau_of_mem r θ' hb, tau_of_mem r θ hb, hk]
    simp only [hterm, ← Finset.mul_sum, mul_pow]
    rw [← pow_mul, ← pow_succ]

/-- **`T` is homogeneous of degree `r^L` in the weights of the edges out of the entry.** -/
theorem moduleT_smul_entry (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (h : ∀ a b, b ∈ B → weight θ' a b = (if a = u then c else 1) * weight θ a b)
    (ht : ∀ b ∈ B, weight θ' b t = weight θ b t) :
    G.moduleT B t r θ' = c ^ r ^ M.depth * G.moduleT B t r θ := by
  unfold moduleT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hbt : G.adj b t
  · rw [ht b hb, M.tau_smul_entry r h hb, M.lev_eq_depth hb hbt]; ring
  · rw [weight_of_not_adj θ hbt, weight_of_not_adj θ' hbt]; ring

/-- **Euler's identity for the balance of the entry** (proof of Theorem `app-thm:monomial` (B)):
`⟨∇Λ_u(θ), ∇T(θ)⟩ = -r ⟨W_{u,·}, ∇T⟩ = -r^{L+1} T(θ)`. -/
theorem inner_zeta_entry_gradient_moduleT (r : ℕ) (htu : t ≠ u) (θ : G.Param) :
    ⟪zeta 1 0 (r : ℝ) u θ, ∇ (G.moduleT B t r) θ⟫
      = -((r : ℝ) ^ (M.depth + 1)) * G.moduleT B t r θ := by
  have hT : ∀ τ : ℝ, G.moduleT B t r (θ + τ • zeta 1 0 (r : ℝ) u θ)
      = (1 - r * τ) ^ r ^ M.depth * G.moduleT B t r θ := by
    intro τ
    refine M.moduleT_smul_entry r (fun a b hb => ?_) (fun b hb => ?_)
    · have hbu : b ≠ u := fun h => M.entry_notMem (h ▸ hb)
      rw [weight_add, weight_smul, weight_zeta]
      by_cases hau : a = u
      · simp only [hbu, hau, ↓reduceIte]; ring
      · simp only [hbu, hau, ↓reduceIte]; ring
    · have hbu : b ≠ u := fun h => M.entry_notMem (h ▸ hb)
      rw [weight_add, weight_smul, weight_zeta]
      simp only [hbu, htu, ↓reduceIte]; ring
  have h1 : HasDerivAt (fun τ : ℝ => G.moduleT B t r (θ + τ • zeta 1 0 (r : ℝ) u θ))
      (-((r : ℝ) ^ (M.depth + 1)) * G.moduleT B t r θ) 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_mul (r : ℝ)).const_sub 1).pow
      (r ^ M.depth)).mul_const (G.moduleT B t r θ)
    have h3 : HasDerivAt (fun τ : ℝ => (1 - r * τ) ^ r ^ M.depth * G.moduleT B t r θ)
        (-((r : ℝ) ^ (M.depth + 1)) * G.moduleT B t r θ) 0 := by
      convert h2 using 1
      · funext τ
        simp only [Pi.pow_apply, id]
      · simp only [id, mul_zero, sub_zero, one_pow, mul_one]
        push_cast
        ring
    replace h2 := h3
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hT)
  exact inner_gradient_eq_of_hasDerivAt_line (differentiableAt_moduleT B t r θ) h1

end IsPrivateModule

end Graph

namespace layered

variable {h : ℕ}

/-- The balance of a neuron of a layer `ℓ < q` has no component on the parameters `s` of the
layers after `q`: it is orthogonal to every vector supported on the edges of the tail. -/
theorem inner_zeta_eq_zero_of_mem_moduleSupp (r : ℕ) {d : Fin (h + 1) → ℕ} {q : ℕ}
    {v : LayeredVertex d} (hv : v.1.val < q) (θ : (layered d False).Param)
    {g : (layered d False).Param} (hg : g ∈ (layered d False).moduleSupp (tail d q)) :
    ⟪Graph.zeta 1 0 (r : ℝ) v θ, g⟫ = 0 := by
  rw [Graph.inner_eq]
  have hb : ∀ w, Graph.bias g w = 0 := hg.2
  simp only [hb, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : (layered d False).adj a b
  · have hab' : a.1.val + 1 = b.1.val := hab
    by_cases hrel : b = v ∨ a = v
    · have hb' : b.1.val ≤ q := by rcases hrel with rfl | rfl <;> omega
      rw [hg.1 a b (fun h => by have := (mem_tail.mp h).1; omega)
        (fun h => by have := (mem_tail.mp h).1; omega), mul_zero]
    · push Not at hrel
      rw [Graph.weight_zeta]
      simp [hrel.1, hrel.2]
  · rw [Graph.weight_of_not_adj g hab, mul_zero]

/-- **The upper bound of Theorem `app-thm:monomial` (B) at a generic parameter**, by the
argument of the paper, for `q + 1 < h`: at a parameter without zero coordinates with
`T(s) ≠ 0`, `K(θ) + S_head ≤ D_head`. The values of the Lie algebra are orthogonal to the
vectors `g` in `s` with `⟨g, ∇T⟩ = 0` (the component in `s` is a multiple of `∇T`) and to the
gradients of the balances of the neurons of the layers `1, …, q`; these spaces are independent
by Euler's identity for `Λ_{q,1}`. -/
theorem lieRank_add_card_hidden_head_le_of_good {r : ℕ} (hr : 1 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hmod : q + 1 < h) (hdq : d ⟨q, by omega⟩ = 1) {θ : (layered d False).Param}
    (hθ : ∀ i, θ i ≠ 0)
    (hT : (layered d False).moduleT (tail d q) (outV d hpos) r θ ≠ 0) :
    ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (layered (headArch d q hqh) False).Hidden
      ≤ finrank ℝ (layered (headArch d q hqh) False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  have hF := fun x o => (layered d False).contDiff_field hσ x o (n := ∞)
  have hK : ∀ z, z ∉ (∅ : Set ℝ) → DifferentiableAt ℝ (fun z : ℝ => z ^ r) z :=
    fun z _ => differentiableAt_pow r
  have M := isPrivateModule_tail d hpos hlast hmod hdq
  set u := bneck d hpos q hqh with hu
  set T := (layered d False).moduleT (tail d q) (outV d hpos) r with hTdef
  set Wsp := (layered d False).moduleSpace (tail d q) (outV d hpos) r θ with hWsp
  set HH : Finset (LayeredVertex d) := univ.filter fun v => 0 < v.1.val ∧ v.1.val ≤ q with hHH
  have hHHhid : ∀ v ∈ HH, (layered d False).IsHidden v := fun v hv =>
    (isHidden_iff hpos v).mpr ⟨(mem_filter.mp hv).2.1, by have := (mem_filter.mp hv).2.2; omega⟩
  set ζ : HH → (layered d False).Param := fun v => Graph.zeta 1 0 (r : ℝ) v.1 θ with hζ
  set L := Submodule.span ℝ (Set.range ζ) with hL
  -- the balances of the neurons of the layers `1, …, q` are independent
  have hli : LinearIndependent ℝ ζ := by
    have hall := linearIndependent_gradient_Lambda_withoutBiases 1 (r : ℝ) hpos θ
      (fun v h0 hh => ⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hpos _⟩⟩, by show v.1.val - 1 + 1 = v.1.val; omega,
        by
          rw [one_mul]
          exact Graph.weight_ne_zero_of_forall_ne_zero hθ
            (show v.1.val - 1 + 1 = v.1.val by omega)⟩)
    simp only [Graph.gradient_Lambda] at hall
    exact hall.comp (fun v : HH => (⟨v.1, hHHhid v.1 v.2⟩ : (layered d False).Hidden))
      (fun a b hab => by
        simp only [Subtype.mk.injEq] at hab
        exact Subtype.ext hab)
  have hLdim : finrank ℝ L = Fintype.card HH := finrank_span_eq_card hli
  have huq : u.1.val = q := rfl
  have huHH : u ∈ HH := mem_filter.mpr ⟨mem_univ _, by rw [huq]; omega, by rw [huq]⟩
  have htu : outV d hpos ≠ u := fun e => by
    have := congrArg (fun v : LayeredVertex d => v.1.val) e
    simp only [outV, Fin.val_last] at this
    omega
  -- Euler's identity for `Λ_{q,1}`
  have hEu : ⟪Graph.zeta 1 0 (r : ℝ) u θ, ∇ T θ⟫ ≠ 0 := by
    rw [M.inner_zeta_entry_gradient_moduleT r htu θ]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (by omega : r ≠ 0)))) hT
  -- the balances of the layers `< q` are functions of `ϑ`
  have hother : ∀ v ∈ HH, v ≠ u → ∀ g ∈ (layered d False).moduleSupp (tail d q),
      ⟪Graph.zeta 1 0 (r : ℝ) v θ, g⟫ = 0 := by
    intro v hv hvu g hg
    have hvq : v.1.val < q := by
      by_contra hc
      have he : v.1.val = q := by have := (mem_filter.mp hv).2.2; omega
      have he' : v.1 = ⟨q, by omega⟩ := Fin.ext he
      exact hvu (eq_of_width_one (w := u) he (by rw [he']; exact hdq))
    exact inner_zeta_eq_zero_of_mem_moduleSupp r hvq θ hg
  have hgradT : ∇ T θ ∈ (layered d False).moduleSupp (tail d q) :=
    Graph.gradient_moduleT_mem_moduleSupp _ _ _ θ
  -- the two spaces are independent
  have hinf : Wsp ⊓ L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨hzW, hzL⟩ := Submodule.mem_inf.mp hz
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzL
    obtain ⟨hzS, hzT⟩ := Graph.mem_moduleSpace.mp hzW
    have hsum : ⟪∑ v, c v • ζ v, ∇ T θ⟫
        = c ⟨u, huHH⟩ * ⟪Graph.zeta 1 0 (r : ℝ) u θ, ∇ T θ⟫ := by
      rw [sum_inner, Finset.sum_eq_single ⟨u, huHH⟩]
      · rw [real_inner_smul_left]
      · intro v _ hv
        rw [real_inner_smul_left, hother v.1 v.2 (fun e => hv (Subtype.ext e)) _ hgradT,
          mul_zero]
      · intro h; exact absurd (mem_univ _) h
    have hcu : c ⟨u, huHH⟩ = 0 := by
      rw [hzT] at hsum
      exact (mul_eq_zero.mp hsum.symm).resolve_right hEu
    have horth : ⟪∑ v, c v • ζ v, ∑ v, c v • ζ v⟫ = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [real_inner_smul_left]
      by_cases hv : v.1 = u
      · have : v = ⟨u, huHH⟩ := Subtype.ext hv
        rw [this, hcu, zero_mul]
      · rw [hother v.1 v.2 hv _ hzS, mul_zero]
    exact inner_self_eq_zero.mp horth
  -- all values of the Lie algebra are orthogonal to both spaces
  have horthY : ∀ w ∈ Wsp ⊔ L, ∀ Y, ((layered d False).family (fun z => z ^ r) ∅).LieGen Y →
      ⟪w, Y θ⟫ = 0 := by
    intro w hw Y hY
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    clear hw
    rw [inner_add_left]
    have h1 : ⟪a, Y θ⟫ = 0 :=
      Graph.inner_lawSpace_lieGen (ι := Unit) (B := fun _ => tail d q) (u := fun _ => u)
        (t := fun _ => outV d hpos) (fun _ => M) (by omega) (fun _ b _ => withoutBiases d b)
        (fun _ => hT)
        (Graph.moduleSpace_le_lawSpace (B := fun _ : Unit => tail d q)
          (t := fun _ => outV d hpos) r θ () ha) hY
    have h2 : ⟪b, Y θ⟫ = 0 := by
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨v, rfl⟩ := hx
        show ⟪Graph.zeta 1 0 (r : ℝ) v.1 θ, Y θ⟫ = 0
        rw [← Graph.gradient_Lambda]
        exact Family.LieGen.inner_gradient_eq_zero hF isOpen_univ
          (H := Graph.Lambda 1 0 (r : ℝ) v.1) (Graph.contDiff_Lambda 1 0 (r : ℝ) v.1).contDiffOn
          (fun θ' _ x o => by
            rw [Graph.gradient_Lambda]
            exact Graph.inner_zeta_field (propertyH₀_monomial (by omega)) hK (hHHhid v.1 v.2)
              (Or.inr rfl) (fun _ _ => Set.notMem_empty _) o) hY θ (Set.mem_univ θ)
      | zero => exact inner_zero_left _
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
    rw [h1, h2, add_zero]
  have hK1 := Family.lieRank_add_finrank_le (F := (layered d False).family (fun z => z ^ r) ∅)
    (θ := θ) (W := Wsp ⊔ L) horthY
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Wsp L
  rw [hinf, finrank_bot] at hdim
  have hmE := Graph.card_moduleEdges_le_finrank_moduleSpace_add_one (G := layered d False)
    (tail d q) (outV d hpos) r θ
  rw [← hWsp] at hmE
  -- `D ≤ D_head + |E(tail)|`
  rw [Graph.finrank_param_of_withoutBiases (withoutBiases d)] at hK1
  have hE := card_edges_le d q hqh
  have h1 : (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
      (layered d False).adj p.1 p.2 ∧ q < p.2.1.val).card
      ≤ ((layered d False).moduleEdges (tail d q)).card := by
    refine card_le_card fun p hp => ?_
    obtain ⟨hadj, hp2⟩ := (mem_filter.mp hp).2
    have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
    refine Graph.mem_moduleEdges.mpr ⟨hadj, ?_⟩
    by_cases hlt : p.2.1.val < h
    · exact Or.inr (mem_tail.mpr ⟨hp2, hlt⟩)
    · have := p.2.1.isLt
      exact Or.inl (mem_tail.mpr ⟨by omega, by omega⟩)
  -- `S_head + 1 ≤ |HH|`
  have hS : Fintype.card (layered (headArch d q hqh) False).Hidden + 1 ≤ Fintype.card HH := by
    rw [Graph.card_hidden_eq_filter, Fintype.card_coe,
      ← card_image_of_injective _ (embHead_injective d q hqh)]
    have hnot : u ∉ (univ.filter fun v : LayeredVertex (headArch d q hqh) =>
        (layered (headArch d q hqh) False).IsHidden v).image (embHead d q hqh) := by
      intro hu'
      obtain ⟨w, hw, hwu⟩ := mem_image.mp hu'
      have h1 := (isHidden_iff (headArch_pos hpos q hqh) w).mp (mem_filter.mp hw).2
      have h2 : (embHead d q hqh w).1.val = q := by rw [hwu]; exact huq
      rw [embHead_fst] at h2
      omega
    rw [← card_insert_of_notMem hnot]
    refine card_le_card fun v hv => ?_
    rcases mem_insert.mp hv with rfl | hv
    · exact huHH
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      have h1 := (isHidden_iff (headArch_pos hpos q hqh) w).mp (mem_filter.mp hw).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [embHead_fst]; exact h1.1,
        by rw [embHead_fst]; omega⟩
  rw [Graph.finrank_param_of_withoutBiases (withoutBiases _)]
  omega

/-- **The upper bound of Theorem `app-thm:monomial` (B)**, by the argument of the paper: the
statement of `lieRank_add_card_hidden_head_le`. For `σ(z) = z^r`, `r ≥ 1`, without biases,
`d_h = 1`, `d_q = 1` with `1 ≤ q < h`, `K(θ) + S_head ≤ D_head` at every parameter. For
`q + 1 < h` it holds at a generic parameter by `lieRank_add_card_hidden_head_le_of_good`, hence
everywhere since `K` is lower semicontinuous. For `q + 1 = h` the parameters after `q` are the
single weight `T = W_h`, every vector in this coordinate is a multiple of `∇T`, and the bound is
`K ≤ D - S`. -/
theorem lieRank_add_card_hidden_head_le_of_form {r : ℕ} (hr : 1 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (θ : (layered d False).Param) :
    ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (layered (headArch d q hqh) False).Hidden
      ≤ finrank ℝ (layered (headArch d q hqh) False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  have hF := fun x o => (layered d False).contDiff_field hσ x o (n := ∞)
  by_cases hmod : q + 1 < h
  · have M := isPrivateModule_tail d hpos hlast hmod hdq
    set T := (layered d False).moduleT (tail d q) (outV d hpos) r with hTdef
    have hone : T (WithLp.toLp 2 fun _ => 1) ≠ 0 := by
      have hw : ∀ a v, Graph.weight (WithLp.toLp 2 fun _ => 1 : (layered d False).Param) a v
          = if (layered d False).adj a v then 1 else 0 := by
        intro a v
        unfold Graph.weight
        split_ifs <;> simp
      have hpos' := M.moduleT_ref_pos r (WithLp.toLp 2 fun _ => 1 : (layered d False).Param)
      have heq : T (WithLp.toLp 2 fun _ => 1)
          = (layered d False).moduleT (tail d q) (outV d hpos) r
            ((layered d False).refBase (tail d q) (WithLp.toLp 2 fun _ => 1)
              + (layered d False).refDir (tail d q)) := by
        refine Graph.moduleT_congr r (fun a b hb => ?_) (fun b hb => ?_)
        · rw [hw]
          by_cases h : (layered d False).adj a b <;>
            simp [Graph.weight_refBase, Graph.weight_refDir, hb, h]
        · rw [hw]
          by_cases h : (layered d False).adj b (outV d hpos) <;>
            simp [Graph.weight_refBase, Graph.weight_refDir, hb, M.exit_notMem, h]
      rw [heq]
      exact hpos'.ne'
    have hdense := Graph.dense_setOf_ne_zero (G := layered d False) (κ := Unit) (fun _ => T)
      (fun _ => Graph.analyticOnNhd_moduleT _ _ _) (fun _ => hone)
    have hgood : ∀ θ' ∈ {θ : (layered d False).Param | (∀ i, θ i ≠ 0) ∧ ∀ _ : Unit, T θ ≠ 0},
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ'
          + Fintype.card (layered (headArch d q hqh) False).Hidden
          ≤ finrank ℝ (layered (headArch d q hqh) False).Param := fun θ' hθ' =>
      lieRank_add_card_hidden_head_le_of_good hr d hpos hlast hq1 hqh hmod hdq hθ'.1 (hθ'.2 ())
    have hS := hgood _ ⟨fun i => by simp, fun _ => hone⟩
    have := Family.lieRank_le_of_dense (F := (layered d False).family (fun z => z ^ r) ∅) hF
      hdense (n := finrank ℝ (layered (headArch d q hqh) False).Param
        - Fintype.card (layered (headArch d q hqh) False).Hidden)
      (fun θ' hθ' => by have := hgood θ' hθ'; omega) θ
    omega
  · rw [Graph.finrank_param_of_withoutBiases (withoutBiases _), Graph.card_hidden_eq_filter]
    have hE := card_edges_le d q hqh
    have hH := card_hidden_ge hpos q hq1 hqh
    have hK := Graph.lieRank_add_card_hidden_le (G := layered d False) hσ
      (propertyH₀_monomial (n := r) (by omega)) (Or.inr rfl) θ
    rw [Graph.finrank_param_of_withoutBiases (withoutBiases d),
      Graph.card_hidden_eq_filter] at hK
    have h1 : (univ.filter fun p : LayeredVertex d × LayeredVertex d =>
        (layered d False).adj p.1 p.2 ∧ q < p.2.1.val).card ≤ 1 := by
      refine (card_le_card (t := {((bneck d hpos q hqh, outV d hpos) :
        LayeredVertex d × LayeredVertex d)}) fun p hp => ?_).trans (card_singleton _).le
      obtain ⟨hadj, hp2⟩ := (mem_filter.mp hp).2
      have hadj' : p.1.1.val + 1 = p.2.1.val := hadj
      have hlt := p.2.1.isLt
      have e1 : p.1.1.val = q := by omega
      have e2 : p.2.1.val = h := by omega
      have e1' : p.1.1 = ⟨q, by omega⟩ := Fin.ext e1
      have e2' : p.2.1 = Fin.last h := Fin.ext e2
      rw [mem_singleton]
      exact Prod.ext (eq_of_width_one e1 (by rw [e1']; exact hdq))
        (eq_of_width_one e2 (by rw [e2']; exact hlast))
    have h2 : 1 ≤ (univ.filter fun v : LayeredVertex d => q ≤ v.1.val ∧ v.1.val < h).card :=
      card_pos.mpr ⟨bneck d hpos q hqh, mem_filter.mpr ⟨mem_univ _, le_refl q, hqh⟩⟩
    omega

/-- **Theorem `app-thm:monomial` (B), with the head**, entirely by the argument of the paper:
the lower bound is Lemma `app-m-lem:factor` (`exists_le_lieRank_head_factor`), the upper bound
is `lieRank_add_card_hidden_head_le_of_form`. -/
theorem monomial_partB_head_paper {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden
          = finrank ℝ (layered (headArch d q hqh) False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_head_factor hr d hpos hlast hq1 hqh hdq hmin
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := lieRank_add_card_hidden_head_le_of_form (r := r) (by omega) d hpos hlast hq1 hqh
    hdq θ
  have := hgK θ hθ
  omega

/-- **Theorem `app-thm:monomial` (B)**, entirely by the argument of the paper: for
`σ(z) = z^r`, `r ≥ 2`, without biases, `d_h = 1`, `d_q = 1` with `1 ≤ q < h` and
`d_0, …, d_{q-2} ≥ 2`, the rank at a generic parameter is `1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)`.
The lower bound is Lemma `app-m-lem:factor` with case (M) of Proposition `app-m-prop:main` for
the head; the upper bound is the form `(A, φ ∇T)` of the Lie algebra with Euler's identity for
`Λ_{q,1}`. -/
theorem monomial_partB_paper {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := by
  obtain ⟨g, hg, hg0, hgK⟩ := monomial_partB_head_paper hr d hpos hlast hq1 hqh hdq hmin
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  have h1 := hgK θ hθ
  rw [finrank_param, card_hidden (headArch_pos hpos q hqh),
    sum_mul_eq hq1 (headArch d q hqh) (headArch_pos hpos q hqh) hdq] at h1
  have h2 : (∑ ℓ : Fin q, headArch d q hqh ℓ.succ * (headArch d q hqh ℓ.castSucc - 1))
      = ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := rfl
  omega

/-! ### The case `q = 0` -/

/-- For `d_0 = 1` and `h ≥ 2`: `f_θ(x) = T(θ) x^{r^L}`, with `T` the polynomial of the hidden
layers. -/
theorem pre_outV_eq_moduleT_input (r : ℕ) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hh : 2 ≤ h)
    (M : (layered d False).IsPrivateModule (tail d 0) (bneck d hpos 0 (by omega)) (outV d hpos))
    (θ : (layered d False).Param) (x : (layered d False).Input → ℝ) :
    (layered d False).pre (fun z => z ^ r) θ x (outV d hpos)
      = (layered d False).moduleT (tail d 0) (outV d hpos) r θ
        * (layered d False).act (fun z => z ^ r) θ x (bneck d hpos 0 (by omega)) ^ r ^ M.depth := by
  have key : ∀ s A : ℝ, s = 0 → s + A = A := fun s A hs => by rw [hs, zero_add]
  rw [M.pre_exit r (fun b _ => withoutBiases d b) θ x,
    Graph.bias_of_not_biased θ (withoutBiases d _), add_zero]
  refine key _ _ (Finset.sum_eq_zero fun a _ => ?_)
  split_ifs with ha
  · rfl
  · rw [Graph.weight_of_not_adj θ, zero_mul]
    intro hadj
    have h3 : a.1.val + 1 = h := hadj
    exact ha (mem_tail.mpr ⟨by omega, by omega⟩)

/-- **Theorem `app-thm:monomial` (B), `q = 0`, upper bound**, by the argument of the paper: for
`d_0 = d_h = 1`, `f_θ(x) = T(θ) x^{r^{h-1}}`, so every field `X_x` is a constant multiple of
`∇T`, the brackets vanish and `K(θ) ≤ 1` at every `θ`. -/
theorem lieRank_le_one_of_input_one_of_form {r : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1)
    (θ : (layered d False).Param) :
    ((layered d False).family (fun z => z ^ r) ∅).lieRank θ ≤ 1 := by
  by_cases h2 : 2 ≤ h
  · have e : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext (by simp)
    have h0' : d ⟨0, by omega⟩ = 1 := by rw [e]; exact h0
    have M := isPrivateModule_tail d hpos hlast (q := 0) (by omega) h0'
    set T := (layered d False).moduleT (tail d 0) (outV d hpos) r with hTdef
    have hn : ∀ θ, DifferentiableAt ℝ (∇ T) θ := fun θ =>
      (analyticOnNhd_gradient (Graph.analyticOnNhd_moduleT (tail d 0) (outV d hpos) r) θ
        (Set.mem_univ θ)).differentiableAt
    have hin : (layered d False).IsInput (bneck d hpos 0 (by omega)) :=
      (isInput_iff hpos _).mpr rfl
    -- every element of the Lie algebra is a constant multiple of `∇T`
    have key : ∀ Y, ((layered d False).family (fun z => z ^ r) ∅).LieGen Y →
        ∃ a : ℝ, Y = a • ∇ T := by
      intro Y hY
      induction hY with
      | field x o =>
        refine ⟨x ⟨_, hin⟩ ^ r ^ M.depth, funext fun θ => ?_⟩
        have ho : (o : LayeredVertex d) = outV d hpos :=
          eq_outV_of_isOutput hpos (by omega) hlast o o.2
        have ef : (fun θ' => ((layered d False).family (fun z => z ^ r) ∅).f θ' x o)
            = fun θ' => T θ' * (fun _ => x ⟨_, hin⟩) θ' ^ r ^ M.depth := by
          funext θ'
          show (layered d False).pre (fun z => z ^ r) θ' x o = _
          rw [ho, pre_outV_eq_moduleT_input r d hpos h2 M θ' x, Graph.act_of_isInput _ θ' x hin]
        show ∇ (fun θ' => ((layered d False).family (fun z => z ^ r) ∅).f θ' x o) θ = _
        rw [ef, gradient_mul_pow _ (Graph.differentiableAt_moduleT _ _ _ θ)
          (differentiableAt_const _)]
        simp
        rfl
      | add _ _ ihY ihZ =>
        obtain ⟨a, rfl⟩ := ihY
        obtain ⟨b, rfl⟩ := ihZ
        exact ⟨a + b, by rw [add_smul]⟩
      | smul c _ ih =>
        obtain ⟨a, rfl⟩ := ih
        exact ⟨c * a, by rw [smul_smul]⟩
      | bracket _ _ ihY ihZ =>
        obtain ⟨a, rfl⟩ := ihY
        obtain ⟨b, rfl⟩ := ihZ
        refine ⟨0, funext fun θ => ?_⟩
        rw [VectorField.lieBracket_eq]
        show fderiv ℝ (b • ∇ T) θ (a • ∇ T θ) - fderiv ℝ (a • ∇ T) θ (b • ∇ T θ) = (0 : ℝ) • ∇ T θ
        rw [fderiv_const_smul (hn θ), fderiv_const_smul (hn θ)]
        simp [smul_smul, mul_comm]
    have hle : ((layered d False).family (fun z => z ^ r) ∅).lieEval θ
        ≤ Submodule.span ℝ {∇ T θ} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨Y, hY, rfl⟩
      obtain ⟨a, rfl⟩ := key Y hY
      exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
    unfold Family.lieRank
    refine (Submodule.finrank_mono hle).trans ?_
    simpa using finrank_span_le_card (R := ℝ) ({∇ T θ} : Set (layered d False).Param)
  · obtain rfl : h = 1 := by omega
    have h1 : ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
        ≤ finrank ℝ (layered d False).Param := Submodule.finrank_le _
    have hl : d 1 = 1 := hlast
    rw [finrank_param] at h1
    simpa [h0, hl] using h1

/-- **Theorem `app-thm:monomial` (B), `q = 0`**, by the argument of the paper: for
`d = (1, d_1, …, d_{h-1}, 1)`, `K(θ) = 1` outside the zero set of a real-analytic function which
is not identically zero. -/
theorem monomial_partB_zero_paper {r : ℕ} (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (h0 : d 0 = 1) (hlast : d (Fin.last h) = 1) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → ((layered d False).family (fun z => z ^ r) ∅).lieRank θ = 1 := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  have h1 := Graph.one_le_lieRank_ones (G := layered d False) (withoutBiases d) r
    ⟨outV d hpos, isOutput_outV hpos (by omega)⟩
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ
    (WithLp.toLp 2 fun _ => 1)
  refine ⟨g, hg, ⟨_, hg0⟩, fun θ hθ => ?_⟩
  have hle := lieRank_le_one_of_input_one_of_form (r := r) hh d hpos h0 hlast θ
  have := hgK θ hθ
  omega

/-- **Theorem `thm:monomial`, equation `eq:excess`**, in rank form, with Theorem
`app-thm:monomial` (B) entirely by the argument of the paper (`monomial_partB_paper`,
`monomial_partB_zero_paper`): for `σ(z) = z^r`, `r ≥ 2`, without biases, `d_h = 1`, `d_q = 1`
with `0 ≤ q ≤ h` and `d_0, …, d_{q-2} ≥ 2`, `K + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` at a
generic parameter. -/
theorem monomial_count_paper {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param := by
  have hD := finrank_param d
  have hS := card_hidden (withBias := False) hpos
  have hid := sum_mul_eq hh d hpos hlast
  have hsp := sum_split d hqh
  by_cases hq : q = h
  · -- part (A)
    subst hq
    have hz : ∑ ℓ : Fin q, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ _ => by
        have := ℓ.isLt
        split_ifs with hℓ
        · omega
        · rfl
    rw [hz]
    obtain ⟨g, hg, hg0, hgK⟩ := monomial_partA_unified hr hh d hpos hlast fun ℓ hℓ => hmin ℓ hℓ
    exact ⟨g, hg, hg0, fun θ hθ => by rw [add_zero]; exact hgK θ hθ⟩
  · have hK : ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
            = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := by
      by_cases hq0 : q = 0
      · subst hq0
        have e : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext (by simp)
        obtain ⟨g, hg, hg0, hgK⟩ := monomial_partB_zero_paper (r := r) hh d hpos
          (by rw [← e]; exact hdq) hlast
        exact ⟨g, hg, hg0, fun θ hθ => by rw [hgK θ hθ]; simp⟩
      · exact monomial_partB_paper hr d hpos hlast (by omega) (by omega) hdq hmin
    obtain ⟨g, hg, hg0, hgK⟩ := hK
    refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
    have h1 := hgK θ hθ
    rw [hD, hS, hid, h1]
    omega

end layered

end ConservationLaws
