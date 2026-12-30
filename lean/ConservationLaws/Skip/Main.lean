/-
Layered networks with arbitrary skip connections: Theorem `dag-thm:skip`
(sections/appendix/h-dag.tex).

Paper: "Let `r ≥ 2` and let `G` be obtained from the layered network `N = (d_0, …, d_{h-1}, 1)`
with `d_0, …, d_{h-2} ≥ 2` by adding an arbitrary set `E'` of skip connections, into hidden
neurons or into the output. Then `K(G) = D - S`: near a generic parameter every conservation law
is a function of the balances of `G`."

* `skipLayered.skip`: `K(θ) + S = D` at some (hence at a generic) parameter of
  `skipLayered d S hS`, for an arbitrary set `S` of skip connections. Compared with
  `skipLayered.cor_one` (Corollary `dag-cor:one`) the hypothesis `hone` (at most one skip
  connection between two layers) is dropped.
* `skipLayered.skip_balances`: the balances are complete (`Graph.BalanceComplete`).

Proof, following the paper. Let `ϑ_*` be a generic parameter of `N` (`exists_generic`) and
`θ_* = (ϑ_*, 0)`. The values of `𝔏(G)` at `θ_*` contain `ev_{ϑ_*} 𝔏(N) ⊕ 0`
(`map_subExt_lieEval_le`, Lemma `dag-lem:leading`); it suffices that they project onto
`ℝ^{E'}`. Otherwise a nonzero linear form `c` on `ℝ^{E'}` vanishes on the projection. Then
for every input `x` the function `F(ϑ, x) = ∑_{(u → t) ∈ E'} c_{ut} g_t(ϑ, x) a_u(ϑ, x)` is flat
at `ϑ_*` along `𝔏(N)` (`isFlat_conj`). The paper deduces `F = 0` on the level set of the
balances through `ϑ_*`, using the flows of the fields as analytic coordinates; here flatness
is used directly (`Flat.lean`, `Frame.lean`, `Line.lean`). The components of `F` of different
degrees in `x` are flat separately ("One pair of layers"; `pow_add_pow_inj`), and each is
treated by `class_eq_zero` and evaluated at unit vectors (`coeff_eq_zero`, "Separation of the
edges").
-/
import ConservationLaws.Skip.Generic
import ConservationLaws.Skip.Bracket

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Flat Polynomial

namespace Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

/-- Linearity of `iterD` at `x₀`, for finite combinations with constant coefficients. -/
theorem iterD_sum_const_mul {ι : Type*} (s : Finset ι) (k : ι → ℝ) {H : ι → E → ℝ}
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) {Zs : List (E → E)} (hZs : ∀ Z ∈ Zs, ContDiff ℝ ∞ Z) :
    iterD Zs (fun x => ∑ i ∈ s, k i * H i x) x₀ = ∑ i ∈ s, k i * iterD Zs (H i) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := iterD_const_mul 0 (fun _ : E => (0 : ℝ)) Zs
    simp only [zero_mul] at this
    rw [this]
  | insert i s hi ih =>
    have e : (fun x => ∑ j ∈ insert i s, k j * H j x)
        = (fun x => k i * H i x) + fun x => ∑ j ∈ s, k j * H j x := by
      funext x; simp [Finset.sum_insert hi]
    have hs1 : SmoothNear x₀ (fun x => k i * H i x) :=
      smoothNear_of_contDiff (contDiff_const.mul (hH i))
    have hs2 : SmoothNear x₀ (fun x => ∑ j ∈ s, k j * H j x) :=
      smoothNear_of_contDiff (ContDiff.sum fun j _ => contDiff_const.mul (hH j))
    rw [e, (iterD_add hs1 hs2 hZs).self_of_nhds, Pi.add_apply, iterD_const_mul, ih,
      Finset.sum_insert hi]

end Flat

namespace skipLayered

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {S : LayeredVertex d → LayeredVertex d → Prop}
  {hS : ∀ a v, S a v → a.1.val + 2 ≤ v.1.val} {r : ℕ}

/-- A sum over the skip connections as a double sum over pairs of vertices. -/
theorem sum_skip (g : LayeredVertex d → LayeredVertex d → ℝ)
    (hg : ∀ u t, ¬ ((skipLayered d S hS).adj u t ∧ ¬ (layered d False).adj u t) → g u t = 0) :
    ∑ e : {e : (skipLayered d S hS).Edge // ¬ (layered d False).adj e.1.1 e.1.2},
      g e.1.1.1 e.1.1.2 = ∑ u, ∑ t, g u t := by
  set Q : LayeredVertex d × LayeredVertex d → Prop := fun p =>
    (skipLayered d S hS).adj p.1 p.2 ∧ ¬ (layered d False).adj p.1 p.2
  let e1 : {e : (skipLayered d S hS).Edge // ¬ (layered d False).adj e.1.1 e.1.2}
      ≃ {p : LayeredVertex d × LayeredVertex d // Q p} :=
    { toFun := fun e => ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e1 (fun e => g e.1.1.1 e.1.1.2) (fun p => g p.1.1 p.1.2) (fun _ => rfl),
    ← Fintype.sum_prod_type' (f := g)]
  rw [← Finset.sum_subtype (Finset.univ.filter Q) (fun p => by simp) (fun p => g p.1 p.2)]
  refine Finset.sum_filter_of_ne fun p _ hp => ?_
  by_contra hq
  exact hp (hg p.1 p.2 hq)

theorem unitAt_self (t : LayeredVertex d) : unitAt t t = 1 := if_pos rfl

theorem unitAt_ne {t v : LayeredVertex d} (h : v ≠ t) : unitAt t v = 0 := if_neg h

/-- A nonzero Gram determinant forces a nonzero weight into the neuron. -/
theorem exists_weight_ne_zero_of_gram {x : (skipLayered d S hS).Input → ℝ}
    {ϑ : (layered d False).Param} {v : LayeredVertex d}
    (hg : gram (S := S) (hS := hS) (fun z => z ^ r) ϑ x v ≠ 0) :
    ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ Graph.weight ϑ a v ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hz : ∀ a, Graph.weight ϑ a v = 0 := fun a => by
    by_cases hav : (layered d False).adj a v
    · exact hall a hav
    · exact Graph.weight_of_not_adj ϑ hav
  apply hg
  simp [gram, hz]

theorem continuous_gram_input {ϑ : (layered d False).Param} (v : LayeredVertex d) :
    Continuous fun x : (skipLayered d S hS).Input → ℝ =>
      gram (S := S) (hS := hS) (fun z => z ^ r) ϑ x v := by
  have hrow : ∀ a, Continuous fun x : (skipLayered d S hS).Input → ℝ =>
      rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a := by
    intro a
    by_cases hav : (layered d False).adj a v
    · rw [show (fun x : (skipLayered d S hS).Input → ℝ =>
          rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a)
          = fun x => (skipLayered d S hS).act (fun z => z ^ r) (ext ϑ) x a from
        funext fun x => if_pos hav]
      exact Graph.continuous_act_input (continuous_id.pow r) _ a
    · rw [show (fun x : (skipLayered d S hS).Input → ℝ =>
          rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a) = fun _ => 0 from
        funext fun x => if_neg hav]
      exact continuous_const
  show Continuous fun x => (∑ a, Graph.weight ϑ a v ^ 2)
    * (∑ a, rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a ^ 2)
    - (∑ a, Graph.weight ϑ a v * rowA (S := S) (hS := hS) (fun z => z ^ r) ϑ x v a) ^ 2
  exact (continuous_const.mul (continuous_finsetSum _ fun a _ => (hrow a).pow 2)).sub
    ((continuous_finsetSum _ fun a _ => continuous_const.mul (hrow a)).pow 2)

/-- **Evaluation at unit vectors** (end of the step "Separation of the edges"). Let `c'` be
supported on the pairs `(u, t)` with `u` in layer `i` and `t` in layer `j ≥ i + 2`, and assume
the conclusion of `class_eq_zero` at all inputs `x` near `(1, …, 1)`. Then `c'_{u₀ t₀} = 0`. -/
theorem coeff_eq_zero (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {i j : ℕ} (hij : i + 2 ≤ j) (hjh : j ≤ h) (c : LayeredVertex d → LayeredVertex d → ℝ)
    (hc : ∀ u t, c u t ≠ 0 → u.1.val = i ∧ t.1.val = j) {ϑs : (layered d False).Param}
    {u₀ t₀ : LayeredVertex d} (hu₀ : u₀.1.val = i) (ht₀ : t₀.1.val = j)
    (hΓ : j < h → backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) ϑs) (unitAt t₀)
      (outV hlast) t₀ ≠ 0)
    (hgram : ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val < h →
      gram (S := S) (hS := hS) (fun z => z ^ r) ϑs oneIn v ≠ 0)
    (hzero : ∀ x : (skipLayered d S hS).Input → ℝ,
      (∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val < h →
        gram (S := S) (hS := hS) (fun z => z ^ r) ϑs x v ≠ 0) →
      ∀ p : LayeredVertex d → ℝ,
        (∀ v : LayeredVertex d, ¬ ((v.1.val = i ∧ 1 ≤ i) ∨ (v.1.val = j ∧ j < h)) → p v = 0) →
        ∑ u, ∑ t, c u t * (backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) ϑs) p
          (outV hlast) t * actP r x p u) = 0) :
    c u₀ t₀ = 0 := by
  have hut : u₀ ≠ t₀ := fun h' => by rw [h'] at hu₀; omega
  set p : LayeredVertex d → ℝ := (if 1 ≤ i then unitAt u₀ else 0)
    + (if j < h then unitAt t₀ else 0) with hpdef
  have hp_supp : ∀ v : LayeredVertex d,
      ¬ ((v.1.val = i ∧ 1 ≤ i) ∨ (v.1.val = j ∧ j < h)) → p v = 0 := by
    intro v hv
    simp only [hpdef, Pi.add_apply]
    have h1 : (if 1 ≤ i then unitAt u₀ else 0) v = 0 := by
      split_ifs with hi
      · exact unitAt_ne (by rintro rfl; exact hv (Or.inl ⟨hu₀, hi⟩))
      · rfl
    have h2 : (if j < h then unitAt t₀ else 0) v = 0 := by
      split_ifs with hj
      · exact unitAt_ne (by rintro rfl; exact hv (Or.inr ⟨ht₀, hj⟩))
      · rfl
    rw [h1, h2, add_zero]
  have hp_layer_j : ∀ v : LayeredVertex d, v.1.val = j → v ≠ t₀ → p v = 0 := by
    intro v hv hvt
    simp only [hpdef, Pi.add_apply]
    have h1 : (if 1 ≤ i then unitAt u₀ else 0) v = 0 := by
      split_ifs
      · exact unitAt_ne (by rintro rfl; omega)
      · rfl
    have h2 : (if j < h then unitAt t₀ else 0) v = 0 := by
      split_ifs
      · exact unitAt_ne hvt
      · rfl
    rw [h1, h2, add_zero]
  -- the factor `Γ' = backInj p t₀`
  set Γ' := backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) ϑs) p (outV hlast) t₀
  have hΓ' : Γ' ≠ 0 := by
    by_cases hj : j < h
    · have : Γ' = backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) ϑs) (unitAt t₀)
          (outV hlast) t₀ := by
        refine backInj_congr_point _ j _ (fun v hv => ?_) _ t₀
        by_cases hvt : v = t₀
        · subst hvt
          simp only [hpdef, Pi.add_apply, if_pos hj]
          have : (if 1 ≤ i then unitAt u₀ else 0) v = 0 := by
            split_ifs
            · exact unitAt_ne (Ne.symm hut)
            · rfl
          rw [this, zero_add]
        · rw [hp_layer_j v hv hvt, unitAt_ne hvt]
      rw [this]; exact hΓ hj
    · have : t₀ = outV hlast := eq_outV_of_layer hlast (by omega)
      simp only [Γ', this, backInj_self]; norm_num
  -- the sum reduces to `Γ' ∑_u c'_{u t₀} a_u`
  have hred : ∀ x : (skipLayered d S hS).Input → ℝ,
      ∑ u, ∑ t, c u t * (backInj (fun z => z ^ r) j (ext (S := S) (hS := hS) ϑs) p
        (outV hlast) t * actP r x p u) = Γ' * ∑ u, c u t₀ * actP r x p u := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single t₀]
    · ring
    · intro t _ htt
      by_cases hct : c u t = 0
      · rw [hct, zero_mul]
      · have ht := (hc u t hct).2
        by_cases hj : j < h
        · rw [backInj_eq_zero hr _ ht (fun h' => by
              rw [h', outV] at ht; simp only [Fin.val_last] at ht; omega)
            (hp_layer_j t ht htt), zero_mul, mul_zero]
        · exfalso
          exact htt ((eq_outV_of_layer hlast (by omega)).trans
            (eq_outV_of_layer hlast (by omega)).symm)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hsum : ∀ x : (skipLayered d S hS).Input → ℝ,
      (∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val < h →
        gram (S := S) (hS := hS) (fun z => z ^ r) ϑs x v ≠ 0) →
      ∑ u, c u t₀ * actP r x p u = 0 := by
    intro x hx
    have := hzero x hx p hp_supp
    rw [hred x] at this
    exact (mul_eq_zero.mp this).resolve_left hΓ'
  by_cases hi : 1 ≤ i
  · -- `u` in a hidden layer: evaluate at `y = e_{u₀}`
    have := hsum oneIn hgram
    rw [Finset.sum_eq_single u₀] at this
    · have hin : ¬ (skipLayered d S hS).IsInput u₀ := fun h' => by
        have := (isInput_iff hd u₀).mp h'; omega
      have hpu₀ : p u₀ = 1 := by
        rw [hpdef, Pi.add_apply, if_pos hi]
        have h2 : (if j < h then unitAt t₀ else 0) u₀ = 0 := by
          split_ifs
          · exact unitAt_ne hut
          · rfl
        rw [h2, unitAt_self, add_zero]
      rw [actP, dif_neg hin, hpu₀, one_pow, mul_one] at this
      exact this
    · intro u _ hu
      by_cases hct : c u t₀ = 0
      · rw [hct, zero_mul]
      · have hlu := (hc u t₀ hct).1
        have hin : ¬ (skipLayered d S hS).IsInput u := fun h' => by
          have := (isInput_iff hd u).mp h'; omega
        have hpu : p u = 0 := by
          rw [hpdef, Pi.add_apply]
          have h1 : (if 1 ≤ i then unitAt u₀ else 0) u = 0 := by
            rw [if_pos hi]; exact unitAt_ne hu
          have h2 : (if j < h then unitAt t₀ else 0) u = 0 := by
            split_ifs
            · exact unitAt_ne (by rintro rfl; omega)
            · rfl
          rw [h1, h2, add_zero]
        rw [actP, dif_neg hin, hpu, zero_pow (by omega), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · -- `u` an input: compare the inputs `(1, …, 1)` and `(1, …, 1) + ε e_{u₀}`
    have hi0 : i = 0 := by omega
    have hin₀ : (skipLayered d S hS).IsInput u₀ := (isInput_iff hd u₀).mpr (by omega)
    set xε : ℝ → (skipLayered d S hS).Input → ℝ := fun ε w => 1 + if w.1 = u₀ then ε else 0
      with hxε
    have hcont : Continuous xε := by
      refine continuous_pi fun w => ?_
      by_cases hw : w.1 = u₀
      · rw [show (fun ε => xε ε w) = fun ε => 1 + ε from funext fun ε => by simp [hxε, hw]]
        exact continuous_const.add continuous_id
      · rw [show (fun ε => xε ε w) = fun _ => (1 : ℝ) from funext fun ε => by simp [hxε, hw]]
        exact continuous_const
    have hx0 : xε 0 = oneIn := by
      funext w; simp [hxε, oneIn]
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v : LayeredVertex d, 1 ≤ v.1.val → v.1.val < h →
        gram (S := S) (hS := hS) (fun z => z ^ r) ϑs (xε ε) v ≠ 0 := by
      rw [eventually_all]
      intro v
      by_cases hv : 1 ≤ v.1.val ∧ v.1.val < h
      · have hc' : Continuous fun ε => gram (S := S) (hS := hS) (fun z => z ^ r) ϑs (xε ε) v :=
          (continuous_gram_input v).comp hcont
        have h0 : gram (S := S) (hS := hS) (fun z => z ^ r) ϑs (xε 0) v ≠ 0 := by
          rw [hx0]; exact hgram v hv.1 hv.2
        filter_upwards [hc'.continuousAt.eventually_ne h0] with ε hε
        exact fun _ _ => hε
      · exact Eventually.of_forall fun ε h1 h2 => absurd ⟨h1, h2⟩ hv
    obtain ⟨ε, hε, hε0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {ε : ℝ | ε ≠ 0} ∈ 𝓝[≠] (0 : ℝ))).exists
    have h1 := hsum (xε ε) hε
    have h0 := hsum (xε 0) (by rw [hx0]; exact hgram)
    have hdiff : ∑ u, c u t₀ * actP r (xε ε) p u - ∑ u, c u t₀ * actP r (xε 0) p u
        = c u₀ t₀ * ε := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u₀]
      · rw [actP, actP, dif_pos hin₀, dif_pos hin₀]
        first | (simp [hxε]; done) | (simp [hxε]; ring)
      · intro u _ hu
        by_cases hct : c u t₀ = 0
        · rw [hct]; ring
        · have hin : (skipLayered d S hS).IsInput u :=
            (isInput_iff hd u).mpr (by have := (hc u t₀ hct).1; omega)
          rw [actP, actP, dif_pos hin, dif_pos hin]
          simp [hxε, hu]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [h1, h0, sub_zero] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_right hε0

/-- **Theorem `dag-thm:skip`.** Let `r ≥ 2`, `d_0, …, d_{h-2} ≥ 2`, `d_h = 1`, and let `S` be an
arbitrary set of skip connections. Then `K(θ) + S = D` at some (hence, by
`Graph.exists_analytic_le_lieRank`, at a generic) parameter. -/
theorem skip (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h) (hlast : d (Fin.last h) = 1)
    (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    ∃ θ : (skipLayered d S hS).Param,
      ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (skipLayered d S hS).Hidden = finrank ℝ (skipLayered d S hS).Param := by
  have hh0 : 0 < h := by omega
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) univ := fun z _ => analyticAt_id.pow r
  have hσd : Differentiable ℝ (fun z : ℝ => z ^ r) := fun z => differentiableAt_id.pow r
  have hr0 : 0 < r := by omega
  have hinj : Function.Injective (fun n : ℕ => r ^ n) := Nat.pow_right_injective hr
  -- `N` is the leading part of `G` for the weights `r^ℓ` (Lemma `dag-lem:leading`)
  have hle : ∀ a v, (skipLayered d S hS).adj a v → r ^ a.1.val ≤ r ^ (v.1.val - 1) :=
    fun a v hav => Nat.pow_le_pow_right hr0 (by have := adj_lt hav; omega)
  have hmax : ∀ a v, (layered d False).adj a v ↔
      (skipLayered d S hS).adj a v ∧ r ^ a.1.val = r ^ (v.1.val - 1) := by
    intro a v
    constructor
    · intro hav
      have hav' : a.1.val + 1 = v.1.val := hav
      refine ⟨Or.inl hav', ?_⟩
      congr 1; omega
    · rintro ⟨hav, hm⟩
      have hm' : a.1.val = v.1.val - 1 := hinj hm
      have := adj_lt hav
      show a.1.val + 1 = v.1.val
      omega
  have hex : ∀ v, (∃ a, (skipLayered d S hS).adj a v) →
      ∃ a, (skipLayered d S hS).adj a v ∧ r ^ a.1.val = r ^ (v.1.val - 1) := by
    rintro v ⟨a, ha⟩
    have := adj_lt ha
    exact ⟨⟨⟨v.1.val - 1, by omega⟩, ⟨0, hd _⟩⟩,
      Or.inl (by show v.1.val - 1 + 1 = v.1.val; omega), rfl⟩
  have hm : ∀ v, ¬ (skipLayered d S hS).IsInput v → r ^ v.1.val = r * r ^ (v.1.val - 1) := by
    intro v hv
    have hv' : v.1.val ≠ 0 := fun h0 => hv ((isInput_iff hd v).mpr h0)
    rw [← pow_succ']
    congr 1; omega
  have hsub : ∀ a v, (layered d False).adj a v → (skipLayered d S hS).adj a v :=
    layered_le (S := S) (hS := hS)
  set o := out (S := S) (hS := hS) hd hh0 hlast with ho
  obtain ⟨ϑs, hfull, hgram, hΓ⟩ := exists_generic (S := S) (hS := hS) hr hd hh hlast hwide
  set E' := {e : (skipLayered d S hS).Edge // ¬ (layered d False).adj e.1.1 e.1.2}
  set P : (skipLayered d S hS).Param →ₗ[ℝ] (E' → ℝ) :=
    Graph.edgeProj (G := skipLayered d S hS) E' (fun e => e.1.1) with hP
  set B := ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieEval (ext ϑs) with hB
  -- the values of `𝔏(G)` at `θ_*` project onto `ℝ^{E'}`
  have hmap : B.map P = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hfB⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hne) inferInstance
    set c : E' → ℝ := fun e => f (fun j => if e = j then 1 else 0) with hcdef
    have hfx : ∀ y : E' → ℝ, f y = ∑ e, y e * c e := fun y => by
      rw [LinearMap.pi_apply_eq_sum_univ f y]
      simp [c, smul_eq_mul]
    obtain ⟨e₀, he₀⟩ : ∃ e₀, c e₀ ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      apply hf
      refine LinearMap.ext fun y => ?_
      rw [hfx]
      simp [hall]
    set ℓ : (skipLayered d S hS).Param →L[ℝ] ℝ :=
      ∑ e : E', c e • Graph.weightL (G := skipLayered d S hS) e.1.1.1 e.1.1.2 with hℓdef
    have hℓ : ∀ w, ℓ w = ∑ e : E', c e * Graph.weight w e.1.1.1 e.1.1.2 := fun w => by
      simp [hℓdef, Graph.weightL_apply]
    have hℓext : ∀ η, ℓ (extL η) = 0 := fun η => by
      rw [hℓ]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [extL_apply, weight_ext, Graph.weight_of_not_adj η e.2, mul_zero]
    have hℓ₀ : ∀ w ∈ lieEval ((skipLayered d S hS).family (fun z => z ^ r) ∅).gens
        (extL (S := S) (hS := hS) ϑs), ℓ w = 0 := by
      intro w hw
      rw [← Family.lieEval_eq] at hw
      have h1 : f (P w) ∈ (B.map P).map f :=
        Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hw)
      rw [hfB] at h1
      have h2 : f (P w) = 0 := (Submodule.mem_bot ℝ).mp h1
      rw [hℓ, ← h2, hfx]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [hP, Graph.edgeProj_apply, mul_comm]
    -- flatness of `F(·, x)` (Lemma `dag-lem:leading` and the brackets with `X_x`)
    have hinp : ∀ v : LayeredVertex d,
        (layered d False).IsInput v ↔ (skipLayered d S hS).IsInput v := fun v => by
      rw [layered.isInput_iff hd, isInput_iff hd]
    set B'' : ((skipLayered d S hS).Input → ℝ) × (skipLayered d S hS).Output →
        (layered d False).Param → (layered d False).Param :=
      fun k => genN r hd hh0 hlast (fun i => k.1 ⟨i.1, (hinp i.1).mp i.2⟩) with hB''
    have hext : ∀ k, LieSpan ((skipLayered d S hS).family (fun z => z ^ r) ∅).gens
        (fun θ => extL (S := S) (hS := hS) (B'' k
          (Graph.subRestrL (skipLayered d S hS) (layered d False) θ))) := fun k =>
      Graph.lieSpan_subExt_field (G := skipLayered d S hS) (G' := layered d False)
        (m := fun v => r ^ v.1.val) (M := fun v => r ^ (v.1.val - 1))
        nb nbN hle hmax hex hm o _
    have hmono : ∀ Z, LieSpan (genN r hd hh0 hlast) Z → LieSpan B'' Z := fun Z hZ =>
      LieSpan.mono (fun x' => by
        have : genN r hd hh0 hlast x' = B'' (fun i => x' ⟨i.1, (hinp i.1).mpr i.2⟩, o) := rfl
        rw [this]; exact LieSpan.gen _) hZ
    have hflat0 : ∀ x : (skipLayered d S hS).Input → ℝ,
        IsFlat (LieSpan (genN r hd hh0 hlast)) ϑs (fun η =>
          ℓ (((skipLayered d S hS).family (fun z => z ^ r) ∅).field (extL η) x o)) := by
      intro x Zs hZs
      exact isFlat_conj (B := ((skipLayered d S hS).family (fun z => z ^ r) ∅).gens)
        (fun k => (skipLayered d S hS).contDiff_field hσ k.1 k.2) extL
        (Graph.subRestrL (skipLayered d S hS) (layered d False))
        (fun η => Graph.subRestr_subExt hsub nbN η) (fun k => contDiff_genN r hd hh0 hlast _)
        hext ℓ hℓext hℓ₀ (LieSpan.gen (x, o)) Zs fun Z hZ => hmono Z (hZs Z hZ)
    -- the components `g_t a_u` and their degrees
    set φ : E' → ((skipLayered d S hS).Input → ℝ) → (layered d False).Param → ℝ :=
      fun e x η => Graph.weight (((skipLayered d S hS).family (fun z => z ^ r) ∅).field
        (ext η) x o) e.1.1.1 e.1.1.2 with hφdef
    have hφc : ∀ e x, ContDiff ℝ ∞ (φ e x) := fun e x =>
      (Graph.contDiff_weight e.1.1.1 e.1.1.2).comp
        (((skipLayered d S hS).contDiff_field hσ x o).comp (extL (S := S) (hS := hS)).contDiff)
    have hφe : ∀ e x η, φ e x η = (skipLayered d S hS).back (fun z => z ^ r) (ext η) x
        (outV hlast) e.1.1.2 * (skipLayered d S hS).act (fun z => z ^ r) (ext η) x e.1.1.1 :=
      fun e x η => by
        simp only [hφdef, Graph.weight_field hσd, if_pos e.1.2]; rfl
    set D : E' → ℕ := fun e => (r ^ (h - 1) - r ^ (e.1.1.2.1.val - 1)) + r ^ e.1.1.1.1.val
      with hD
    have hskip : ∀ e : E', S e.1.1.1 e.1.1.2 := fun e => e.1.2.resolve_left e.2
    have hlay : ∀ e : E', e.1.1.1.1.val + 2 ≤ e.1.1.2.1.val := fun e => hS _ _ (hskip e)
    have hφs : ∀ e x η (s : ℝ), φ e (s • x) η = s ^ D e * φ e x η := fun e x η s => by
      rw [hφe, hφe, back_smul_of_noSkip hr hd hlast (noSkip_ext η) _ _ _
        (by have := hlay e; omega), act_smul_of_noSkip hd (noSkip_ext η), hD, pow_add]
      ring
    -- one pair of layers: the component of the degree of `e₀` is flat
    have hclass : ∀ x, IsFlat (LieSpan (genN r hd hh0 hlast)) ϑs
        (fun η => ∑ e, (if D e = D e₀ then c e else 0) * φ e x η) := by
      intro x Zs hZs
      have hZc : ∀ Z ∈ Zs, ContDiff ℝ ∞ Z := fun Z hZ =>
        LieSpan.contDiff (contDiff_genN r hd hh0 hlast) (hZs Z hZ)
      rw [iterD_sum_const_mul Finset.univ _ (fun e => hφc e x) hZc]
      have hpoly : ∀ s : ℝ, ∑ e, c e * s ^ D e * iterD Zs (φ e x) ϑs = 0 := by
        intro s
        have h0 := hflat0 (s • x) Zs hZs
        have e1 : (fun η => ℓ (((skipLayered d S hS).family (fun z => z ^ r) ∅).field (extL η)
            (s • x) o)) = fun η => ∑ e, (c e * s ^ D e) * φ e x η := funext fun η => by
          rw [hℓ]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [show Graph.weight (((skipLayered d S hS).family (fun z => z ^ r) ∅).field
            (extL η) (s • x) o) e.1.1.1 e.1.1.2 = φ e (s • x) η from rfl, hφs]
          ring
        rw [e1, iterD_sum_const_mul Finset.univ _ (fun e => hφc e x) hZc] at h0
        exact h0
      set Q : ℝ[X] := ∑ e, C (c e * iterD Zs (φ e x) ϑs) * X ^ D e with hQdef
      have hQ : Q = 0 := Polynomial.funext fun s => by
        simp only [hQdef, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
        rw [← hpoly s]
        exact Finset.sum_congr rfl fun e _ => by ring
      have hcoeff := congrArg (fun q : ℝ[X] => q.coeff (D e₀)) hQ
      simp only [hQdef, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hcoeff
      refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) hcoeff
      by_cases he : D e = D e₀
      · rw [if_pos he, if_pos he.symm]
      · rw [if_neg he, if_neg (Ne.symm he), zero_mul]
    obtain ⟨i, hidef⟩ : ∃ i : ℕ, i = e₀.1.1.1.1.val := ⟨_, rfl⟩
    obtain ⟨j, hjdef⟩ : ∃ j : ℕ, j = e₀.1.1.2.1.val := ⟨_, rfl⟩
    have hDiff : ∀ e : E', D e = D e₀ ↔ (e.1.1.1.1.val = i ∧ e.1.1.2.1.val = j) := by
      intro e
      have h1 := hlay e
      have h2 := hlay e₀
      have hj := e.1.1.2.1.isLt
      have hj' := e₀.1.1.2.1.isLt
      have hp1 : r ^ (e.1.1.2.1.val - 1) ≤ r ^ (h - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : r ^ (e₀.1.1.2.1.val - 1) ≤ r ^ (h - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      constructor
      · intro hee
        simp only [hD] at hee
        have heq : r ^ (e₀.1.1.2.1.val - 1) + r ^ e.1.1.1.1.val
            = r ^ (e.1.1.2.1.val - 1) + r ^ e₀.1.1.1.1.val := by omega
        obtain ⟨hi, hJ⟩ := pow_add_pow_inj hr (by omega : e.1.1.1.1.val < e.1.1.2.1.val - 1)
          (by omega : e₀.1.1.1.1.val < e₀.1.1.2.1.val - 1) heq
        exact ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩
        simp only [hD]
        rw [h1, h2, hidef, hjdef]
    -- the coefficients of this pair of layers as a function of pairs of vertices
    set c' : LayeredVertex d → LayeredVertex d → ℝ := fun u t =>
      if hq : (skipLayered d S hS).adj u t ∧ ¬ (layered d False).adj u t then
        (if u.1.val = i ∧ t.1.val = j then c ⟨⟨(u, t), hq.1⟩, hq.2⟩ else 0) else 0 with hc'def
    have hc' : ∀ u t, c' u t ≠ 0 → u.1.val = i ∧ t.1.val = j := by
      intro u t hne
      by_contra hn
      apply hne
      rw [hc'def]
      dsimp only
      by_cases hq : (skipLayered d S hS).adj u t ∧ ¬ (layered d False).adj u t
      · rw [dif_pos hq, if_neg hn]
      · rw [dif_neg hq]
    have hconv : ∀ x η, ∑ e, (if D e = D e₀ then c e else 0) * φ e x η
        = ∑ u, ∑ t, c' u t * ((skipLayered d S hS).back (fun z => z ^ r) (ext η) x (outV hlast) t
          * (skipLayered d S hS).act (fun z => z ^ r) (ext η) x u) := by
      intro x η
      rw [← sum_skip (S := S) (hS := hS) (fun u t => c' u t *
        ((skipLayered d S hS).back (fun z => z ^ r) (ext η) x (outV hlast) t
          * (skipLayered d S hS).act (fun z => z ^ r) (ext η) x u)) (fun u t hq => by
        simp only [hc'def, dif_neg hq, zero_mul])]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hφe]
      simp only [hc'def, dif_pos (show (skipLayered d S hS).adj e.1.1.1 e.1.1.2
        ∧ ¬ (layered d False).adj e.1.1.1 e.1.1.2 from ⟨e.1.2, e.2⟩)]
      by_cases hl : e.1.1.1.1.val = i ∧ e.1.1.2.1.val = j
      · rw [if_pos ((hDiff e).mpr hl), if_pos hl]
      · rw [if_neg (fun h' => hl ((hDiff e).mp h')), if_neg hl]
    -- separation of the edges and evaluation at unit vectors
    have hij : i + 2 ≤ j := by have := hlay e₀; omega
    have hjh : j ≤ h := by have := e₀.1.1.2.1.isLt; omega
    have hnz : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < h →
        ∃ a : LayeredVertex d, a.1.val + 1 = v.1.val ∧ Graph.weight ϑs a v ≠ 0 :=
      fun v h1 h2 => exists_weight_ne_zero_of_gram (hgram v h1 h2)
    have hzero := fun x hx p hp => class_eq_zero hr hd hh0 hlast hij hjh c' hc' hfull hnz x hx
      ((hclass x).congr (Eventually.of_forall fun η => (hconv x η).symm)) p hp
    have hc0 := coeff_eq_zero hr hd hlast hij hjh c' hc' (u₀ := e₀.1.1.1) (t₀ := e₀.1.1.2)
      hidef.symm hjdef.symm (fun hj => by
        rw [hjdef]; exact hΓ _ (by omega) (by omega)) hgram hzero
    apply he₀
    rw [← hc0]
    simp only [hc'def, dif_pos (show (skipLayered d S hS).adj e₀.1.1.1 e₀.1.1.2
        ∧ ¬ (layered d False).adj e₀.1.1.1 e₀.1.1.2 from ⟨e₀.1.2, e₀.2⟩),
      if_pos (show e₀.1.1.1.1.val = i ∧ e₀.1.1.2.1.val = j from ⟨hidef.symm, hjdef.symm⟩)]
    rfl
  -- the dimension count
  refine ⟨ext ϑs, le_antisymm (Graph.lieRank_add_card_hidden_le (G := skipLayered d S hS) hσ
    (propertyH₀_monomial (by omega)) (Or.inr rfl) _) ?_⟩
  set A : Submodule ℝ (skipLayered d S hS).Param :=
    (lieEval (genN r hd hh0 hlast) ϑs).map
      (Graph.subExtL (skipLayered d S hS) (layered d False)).toLinearMap with hAdef
  have hA : A ≤ B := by
    have h1 := Graph.map_subExt_lieEval_le (G := skipLayered d S hS) (G' := layered d False)
      (m := fun v => r ^ v.1.val)
      (M := fun v => r ^ (v.1.val - 1)) nb nbN hle hmax hex hm o
      (ext ϑs)
    have hr' : Graph.subRestr (G' := layered d False) (ext (S := S) (hS := hS) ϑs) = ϑs :=
      Graph.subRestr_subExt hsub nbN ϑs
    rw [hr'] at h1
    rw [hB, Family.lieEval_eq]
    exact h1
  have hAker : A ≤ LinearMap.ker P := by
    rintro _ ⟨η, -, rfl⟩
    rw [LinearMap.mem_ker]
    funext e
    simp only [hP, Graph.edgeProj_apply, ContinuousLinearMap.coe_coe, Graph.subExtL_apply,
      Graph.weight_subExt hsub, Pi.zero_apply]
    exact Graph.weight_of_not_adj η e.2
  have hkey := finrank_add_finrank_map_le P A B hAker
  rw [sup_eq_right.mpr hA, hmap, finrank_top, Module.finrank_fintype_fun_eq_card] at hkey
  have hAdim : finrank ℝ A = ((layered d False).family (fun z => z ^ r) ∅).lieRank ϑs := by
    have hinj : Function.Injective
        (Graph.subExtL (skipLayered d S hS) (layered d False)).toLinearMap := fun a b hab => by
      have := congrArg (Graph.subRestr (G' := layered d False)) hab
      simpa [Graph.subRestr_subExt hsub nbN] using this
    rw [Family.lieRank, lieEval_family_eq r hd hh0 hlast ϑs]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have hScard : Fintype.card (layered d False).Hidden
      = Fintype.card (skipLayered d S hS).Hidden :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun v => by
      rw [layered.isHidden_iff hd, isHidden_iff hd])
  have hD : finrank ℝ (skipLayered d S hS).Param
      = finrank ℝ (layered d False).Param + Fintype.card E' := by
    have hb : IsEmpty (skipLayered d S hS).Bias := ⟨fun b => nb b.1 b.2⟩
    have hb' : IsEmpty (layered d False).Bias := ⟨fun b => nbN b.1 b.2⟩
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_eq_zero (α := (skipLayered d S hS).Bias),
      Fintype.card_eq_zero (α := (layered d False).Bias), add_zero, add_zero]
    have e1 : (layered d False).Edge
        ≃ {e : (skipLayered d S hS).Edge // (layered d False).adj e.1.1 e.1.2} :=
      { toFun := fun e => ⟨⟨e.1, hsub _ _ e.2⟩, e.2⟩
        invFun := fun e => ⟨e.1.1, e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e1, ← Fintype.card_sum,
      Fintype.card_congr (Equiv.sumCompl fun e : (skipLayered d S hS).Edge =>
        (layered d False).adj e.1.1 e.1.2)]
  have : ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank (ext ϑs) = finrank ℝ B := rfl
  omega

/-- **Theorem `dag-thm:skip`, form about laws**: near a generic parameter every `C¹`
conservation law of the network with arbitrary skip connections is a `C¹` function of its
balances (`Graph.BalanceComplete`, Lemma `app-lem:balances`). -/
theorem skip_balances (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ) :
    (skipLayered d S hS).BalanceComplete (fun z => z ^ r) 1 0 r :=
  (Graph.balances_iff (fun _ _ => analyticAt_id.pow _) (propertyH₀_monomial (by omega))
    (Or.inr rfl)).mp (skip hr hd hh hlast hwide)

/-- `skip` contains Corollary `dag-cor:one` (`skipLayered.cor_one`): the same conclusion under
the same hypotheses, without using `hone`. -/
theorem cor_one_of_skip (hr : 2 ≤ r) (hd : ∀ ℓ, 0 < d ℓ) (hh : 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (hwide : ∀ ℓ : Fin (h + 1), ℓ.val + 2 ≤ h → 2 ≤ d ℓ)
    (_hone : ∀ a v a' v', S a v → S a' v' → a.1 = a'.1 → v.1 = v'.1 → a = a' ∧ v = v') :
    ∃ θ : (skipLayered d S hS).Param,
      ((skipLayered d S hS).family (fun z => z ^ r) ∅).lieRank θ
        + Fintype.card (skipLayered d S hS).Hidden = finrank ℝ (skipLayered d S hS).Param :=
  skip hr hd hh hlast hwide

end skipLayered

end ConservationLaws
