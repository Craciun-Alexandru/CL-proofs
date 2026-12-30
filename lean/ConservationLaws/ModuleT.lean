/-
The polynomial `T` of a private module.
Paper: Lemma `dag-lem:T` (sections/appendix/h-dag.tex).

In this file `σ(z) = z^r`, and the neurons of the module carry no bias. For a set `B` of
vertices, `G.tau B r θ` is the family of the polynomials `τ_b` of the lemma
(`τ_b = (∑_{a ∈ ant(b)} w_{ab} τ_a)^r` for `b ∈ B`, and `τ = 1` outside of `B`, in particular
at the entry), and `G.moduleT B t r θ = ∑_{b ∈ B} w_{bt} τ_b` is the polynomial `T`. Both are
functions of the parameter `θ` which depend only on the weights of the edges in `E(B)`.

Lemma `dag-lem:T` is
* `IsPrivateModule.act_eq`: `a_b = τ_b(s) a_u^{r^{lev(b)}}`,
* `IsPrivateModule.sum_weight_act_eq`: `∑_{b ∈ B ∩ ant(t)} w_{bt} a_b = T(s) a_u^{r^L}`,
* `moduleT_smul_congr`, `moduleT_entry_smul`: `T` is homogeneous of degree one in the weights
  of the edges into `t` and of degree `r^L` in the weights of the edges out of `u`,
* `IsPrivateModule.pre_congr`: `f_θ(x)` depends on `s` only through `T(s)`.
-/
import ConservationLaws.PrivateModule
import ConservationLaws.NetworkRegularity

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The polynomials `τ_b` and `T` -/

variable (G) in
/-- **The polynomials `τ_b`** of Lemma `dag-lem:T`: `τ_b = (∑_{a ∈ ant(b)} w_{ab} τ_a)^r` for
`b ∈ B`, and `τ_v = 1` for `v ∉ B` (in particular for the entry of a module). -/
noncomputable def tau (B : Finset V) (r : ℕ) (θ : G.Param) : V → ℝ :=
  G.acyclic.fix fun v rec =>
    if v ∈ B then (∑ a, if h : G.adj a v then weight θ a v * rec a h else 0) ^ r else 1

theorem tau_eq (B : Finset V) (r : ℕ) (θ : G.Param) (v : V) :
    G.tau B r θ v = if v ∈ B then (∑ a, weight θ a v * G.tau B r θ a) ^ r else 1 := by
  have h : G.tau B r θ v
      = if v ∈ B then (∑ a, if G.adj a v then weight θ a v * G.tau B r θ a else 0) ^ r
        else 1 := by
    rw [tau, WellFounded.fix_eq]
    rfl
  rw [h]
  split_ifs with hv
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · rw [weight_of_not_adj θ ha, zero_mul]
  · rfl

theorem tau_of_mem {B : Finset V} (r : ℕ) (θ : G.Param) {v : V} (hv : v ∈ B) :
    G.tau B r θ v = (∑ a, weight θ a v * G.tau B r θ a) ^ r := by
  rw [tau_eq]; simp only [hv, ↓reduceIte]

theorem tau_of_notMem {B : Finset V} (r : ℕ) (θ : G.Param) {v : V} (hv : v ∉ B) :
    G.tau B r θ v = 1 := by
  rw [tau_eq]; simp only [hv, ↓reduceIte]

variable (G) in
/-- **The polynomial `T`** of Lemma `dag-lem:T`: `T(s) = ∑_{b ∈ B ∩ ant(t)} w_{bt} τ_b(s)`.
(`w_{bt} = 0` if there is no edge `b → t`.) -/
noncomputable def moduleT (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) : ℝ :=
  ∑ b ∈ B, weight θ b t * G.tau B r θ b

/-- `τ` depends only on the weights of the edges into `B`. -/
theorem tau_congr {B : Finset V} (r : ℕ) {θ θ' : G.Param}
    (h : ∀ a b, b ∈ B → weight θ' a b = weight θ a b) (v : V) :
    G.tau B r θ' v = G.tau B r θ v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    by_cases hv : v ∈ B
    · rw [tau_of_mem r θ' hv, tau_of_mem r θ hv]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : G.adj a v
      · rw [h a v hv, ih a ha]
      · rw [weight_of_not_adj θ' ha, weight_of_not_adj θ ha, zero_mul, zero_mul]
    · rw [tau_of_notMem r θ' hv, tau_of_notMem r θ hv]

/-- **`T` is homogeneous of degree one in the weights of the edges into `t`** (Lemma
`dag-lem:T`), and depends only on the weights of the edges in `E(B)`: if `θ'` has the same
weights as `θ` on the edges into `B`, and `c` times the weights of `θ` on the edges from `B` to
`t`, then `T(θ') = c T(θ)`. -/
theorem moduleT_smul_congr {B : Finset V} {t : V} (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (h : ∀ a b, b ∈ B → weight θ' a b = weight θ a b)
    (ht : ∀ b ∈ B, weight θ' b t = c * weight θ b t) :
    G.moduleT B t r θ' = c * G.moduleT B t r θ := by
  unfold moduleT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [ht b hb, tau_congr r h b]
  ring

/-- `T` depends only on the weights of the edges in `E(B)`. -/
theorem moduleT_congr {B : Finset V} {t : V} (r : ℕ) {θ θ' : G.Param}
    (h : ∀ a b, b ∈ B → weight θ' a b = weight θ a b)
    (ht : ∀ b ∈ B, weight θ' b t = weight θ b t) :
    G.moduleT B t r θ' = G.moduleT B t r θ := by
  have := moduleT_smul_congr (c := 1) r h (fun b hb => by rw [ht b hb, one_mul])
  rwa [one_mul] at this

/-- **The rescaling of a neuron of `B` does not change `T`** (proof of Proposition
`dag-prop:module` (a)): multiply the weights of the edges into `b` by `lam` and those of the
edges out of `b` by `mu`, where `mu lam^r = 1`. -/
theorem tau_rescale {B : Finset V} (r : ℕ) {b : V} (hb : b ∈ B) {lam mu : ℝ}
    (hlm : mu * lam ^ r = 1) {θ θ' : G.Param}
    (hw : ∀ a v, v ∈ B → weight θ' a v
      = (if v = b then lam else 1) * (if a = b then mu else 1) * weight θ a v) (v : V) :
    G.tau B r θ' v = (if v = b then lam ^ r else 1) * G.tau B r θ v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    by_cases hv : v ∈ B
    · rw [tau_of_mem r θ' hv, tau_of_mem r θ hv]
      have hterm : ∀ a, weight θ' a v * G.tau B r θ' a
          = (if v = b then lam else 1) * (weight θ a v * G.tau B r θ a) := by
        intro a
        by_cases ha : G.adj a v
        · rw [hw a v hv, ih a ha]
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte]
            linear_combination (if v = b then lam else 1) * weight θ b v * G.tau B r θ b * hlm
          · simp only [hab, ↓reduceIte]
            ring
        · rw [hw a v hv, weight_of_not_adj θ ha]
          ring
      simp only [hterm, ← Finset.mul_sum, mul_pow]
      split_ifs <;> simp
    · have hvb : v ≠ b := fun h => hv (h ▸ hb)
      rw [tau_of_notMem r θ' hv, tau_of_notMem r θ hv]
      simp [hvb]

theorem moduleT_rescale {B : Finset V} {t : V} (r : ℕ) {b : V} (hb : b ∈ B) {lam mu : ℝ}
    (hlm : mu * lam ^ r = 1) {θ θ' : G.Param}
    (hw : ∀ a v, v ∈ B → weight θ' a v
      = (if v = b then lam else 1) * (if a = b then mu else 1) * weight θ a v)
    (ht : ∀ b' ∈ B, weight θ' b' t = (if b' = b then mu else 1) * weight θ b' t) :
    G.moduleT B t r θ' = G.moduleT B t r θ := by
  unfold moduleT
  refine Finset.sum_congr rfl fun b' hb' => ?_
  rw [ht b' hb', tau_rescale r hb hlm hw b']
  by_cases h : b' = b
  · simp only [h, ↓reduceIte]
    linear_combination weight θ b t * G.tau B r θ b * hlm
  · simp only [h, ↓reduceIte]
    ring

/-! ### Analyticity -/

theorem analyticAt_tau (B : Finset V) (r : ℕ) (v : V) (θ : G.Param) :
    AnalyticAt ℝ (fun θ' : G.Param => G.tau B r θ' v) θ := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    by_cases hv : v ∈ B
    · have hfun : (fun θ' : G.Param => G.tau B r θ' v)
          = fun θ' => (∑ a, if G.adj a v then weight θ' a v * G.tau B r θ' a else 0) ^ r := by
        funext θ'
        rw [tau_of_mem r θ' hv]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with ha
        · rfl
        · rw [weight_of_not_adj θ' ha, zero_mul]
      rw [hfun]
      refine AnalyticAt.fun_pow (Finset.analyticAt_fun_sum _ fun a _ => ?_) r
      by_cases ha : G.adj a v
      · simp only [ha, ↓reduceIte]
        refine AnalyticAt.fun_mul ?_ (ih a ha)
        rw [weight_eq_weightL]; exact (weightL (G := G) a v).analyticAt θ
      · simp only [ha, ↓reduceIte]
        exact analyticAt_const
    · have hfun : (fun θ' : G.Param => G.tau B r θ' v) = fun _ => 1 :=
        funext fun θ' => tau_of_notMem r θ' hv
      rw [hfun]
      exact analyticAt_const

/-- `T` is a polynomial in the weights, in particular analytic. -/
theorem analyticOnNhd_moduleT (B : Finset V) (t : V) (r : ℕ) :
    AnalyticOnNhd ℝ (G.moduleT B t r) Set.univ := by
  intro θ _
  unfold moduleT
  refine Finset.analyticAt_fun_sum _ fun b _ => AnalyticAt.fun_mul ?_ (analyticAt_tau B r b θ)
  rw [weight_eq_weightL]; exact (weightL (G := G) b t).analyticAt θ

theorem contDiff_moduleT (B : Finset V) (t : V) (r : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (G.moduleT B t r) :=
  (analyticOnNhd_moduleT B t r).contDiff

theorem differentiableAt_moduleT (B : Finset V) (t : V) (r : ℕ) (θ : G.Param) :
    DifferentiableAt ℝ (G.moduleT B t r) θ :=
  (analyticOnNhd_moduleT B t r θ (Set.mem_univ θ)).differentiableAt

/-! ### Lemma `dag-lem:T` -/

namespace IsPrivateModule

variable {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t)
include M

/-- **Lemma `dag-lem:T`, first formula:** `a_b = τ_b(s) a_u^{r^{lev(b)}}` for every neuron `b`
of the module, for `σ(z) = z^r`, if the neurons of the module carry no bias. -/
theorem act_eq (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) (θ : G.Param) (x : G.Input → ℝ) {b : V}
    (hb : b ∈ B) :
    G.act (fun z => z ^ r) θ x b
      = G.tau B r θ b * G.act (fun z => z ^ r) θ x u ^ r ^ M.lev b := by
  induction b using G.acyclic.induction with
  | _ b ih =>
    obtain ⟨k, hk⟩ : ∃ k, M.lev b = k + 1 := ⟨M.lev b - 1, by have := M.one_le_lev hb; omega⟩
    have hterm : ∀ a, weight θ a b * G.act (fun z => z ^ r) θ x a
        = weight θ a b * G.tau B r θ a * G.act (fun z => z ^ r) θ x u ^ r ^ k := by
      intro a
      by_cases ha : G.adj a b
      · have hlev : M.lev a = k := by have := M.lev_eq_of_adj hb ha; omega
        rcases M.ant b hb a ha with haB | rfl
        · rw [ih a ha haB, hlev]; ring
        · rw [tau_of_notMem r θ M.entry_notMem, ← hlev, M.lev_entry]; simp
      · rw [weight_of_not_adj θ ha]; ring
    have hin : ¬ G.IsInput b := fun h => (M.hidden b hb).1.elim fun a ha => h a ha
    rw [act_of_not_isInput _ θ x hin, pre_eq, bias_of_not_biased θ (hunb b hb), add_zero,
      tau_of_mem r θ hb, hk]
    simp only [hterm, ← Finset.sum_mul, mul_pow]
    rw [← pow_mul, pow_succ]

/-- **Lemma `dag-lem:T`, second formula:**
`∑_{b ∈ B ∩ ant(t)} w_{bt} a_b = T(s) a_u^{r^L}`. -/
theorem sum_weight_act_eq (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) (θ : G.Param)
    (x : G.Input → ℝ) :
    ∑ b ∈ B, weight θ b t * G.act (fun z => z ^ r) θ x b
      = G.moduleT B t r θ * G.act (fun z => z ^ r) θ x u ^ r ^ M.depth := by
  unfold moduleT
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hbt : G.adj b t
  · rw [M.act_eq r hunb θ x hb, M.lev_eq_depth hb hbt]; ring
  · rw [weight_of_not_adj θ hbt]; ring

omit M in
theorem sum_eq_sum_notMem_add_sum_mem (B : Finset V) (f : V → ℝ) :
    ∑ a, f a = ∑ a, (if a ∈ B then 0 else f a) + ∑ b ∈ B, f b := by
  have h1 : ∑ b ∈ B, f b = ∑ a, if a ∈ B then f a else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

/-- The pre-activation of the exit:
`u_t = ∑_{a ∈ ant(t) ∖ B} w_{at} a_a + T(s) a_u^{r^L} + b_t`. -/
theorem pre_exit (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) (θ : G.Param) (x : G.Input → ℝ) :
    G.pre (fun z => z ^ r) θ x t
      = ∑ a, (if a ∈ B then 0 else weight θ a t * G.act (fun z => z ^ r) θ x a)
        + G.moduleT B t r θ * G.act (fun z => z ^ r) θ x u ^ r ^ M.depth + bias θ t := by
  rw [pre_eq, sum_eq_sum_notMem_add_sum_mem B, M.sum_weight_act_eq r hunb θ x]

/-- **Lemma `dag-lem:T`, last statement: `f_θ(x)` depends on `s` only through `T(s)`.** If two
parameters have the same weights outside of `E(B)`, the same biases, and the same value of
`T`, then all pre-activations outside of the module agree; in particular the outputs agree. -/
theorem pre_congr (r : ℕ) (hunb : ∀ b ∈ B, ¬ G.biased b) {θ θ' : G.Param}
    (hw : ∀ a v, a ∉ B → v ∉ B → weight θ a v = weight θ' a v)
    (hbias : ∀ v, bias θ v = bias θ' v)
    (hT : G.moduleT B t r θ = G.moduleT B t r θ') (x : G.Input → ℝ) {v : V} (hv : v ∉ B) :
    G.pre (fun z => z ^ r) θ x v = G.pre (fun z => z ^ r) θ' x v := by
  induction v using G.acyclic.transGen.induction with
  | _ v ih =>
    have hact : ∀ a, a ∉ B → Relation.TransGen G.adj a v →
        G.act (fun z => z ^ r) θ x a = G.act (fun z => z ^ r) θ' x a := by
      intro a haB hav
      by_cases ha : G.IsInput a
      · rw [act_of_isInput _ θ x ha, act_of_isInput _ θ' x ha]
      · rw [act_of_not_isInput _ θ x ha, act_of_not_isInput _ θ' x ha, ih a hav haB]
    by_cases hvt : v = t
    · subst hvt
      rw [M.pre_exit r hunb θ x, M.pre_exit r hunb θ' x, hT, hbias]
      obtain ⟨n, -, hn⟩ := M.exists_path
      rw [hact u M.entry_notMem hn.transGen]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases haB : a ∈ B
      · simp only [haB, ↓reduceIte]
      · simp only [haB, ↓reduceIte]
        by_cases ha : G.adj a v
        · rw [hw a v haB hv, hact a haB (.single ha)]
        · rw [weight_of_not_adj θ ha, weight_of_not_adj θ' ha, zero_mul, zero_mul]
    · rw [pre_eq, pre_eq, hbias]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : G.adj a v
      · have haB : a ∉ B := fun haB => by
          rcases M.suc a haB v ha with h | h
          · exact hv h
          · exact hvt h
        rw [hw a v haB hv, hact a haB (.single ha)]
      · rw [weight_of_not_adj θ ha, weight_of_not_adj θ' ha, zero_mul, zero_mul]

/-- **Lemma `dag-lem:T`: `T` is homogeneous of degree `r^L` in the weights of the edges out of
`u`.** If `θ'` has `c` times the weights of `θ` on the edges out of the entry into the module,
and the same weights on the other edges of `E(B)`, then `τ_b(θ') = c^{r^{lev(b)}} τ_b(θ)` and
`T(θ') = c^{r^L} T(θ)`. -/
theorem tau_entry_smul (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (hu : ∀ b ∈ B, weight θ' u b = c * weight θ u b)
    (h : ∀ a b, a ∈ B → b ∈ B → weight θ' a b = weight θ a b) {b : V} (hb : b ∈ B) :
    G.tau B r θ' b = c ^ r ^ M.lev b * G.tau B r θ b := by
  induction b using G.acyclic.induction with
  | _ b ih =>
    obtain ⟨k, hk⟩ : ∃ k, M.lev b = k + 1 := ⟨M.lev b - 1, by have := M.one_le_lev hb; omega⟩
    have hterm : ∀ a, weight θ' a b * G.tau B r θ' a
        = c ^ r ^ k * (weight θ a b * G.tau B r θ a) := by
      intro a
      by_cases ha : G.adj a b
      · have hlev : M.lev a = k := by have := M.lev_eq_of_adj hb ha; omega
        rcases M.ant b hb a ha with haB | rfl
        · rw [ih a ha haB, hlev, h a b haB hb]; ring
        · rw [tau_of_notMem r θ M.entry_notMem, tau_of_notMem r θ' M.entry_notMem, hu b hb,
            ← hlev, M.lev_entry]
          simp
      · rw [weight_of_not_adj θ ha, weight_of_not_adj θ' ha]; ring
    rw [tau_of_mem r θ' hb, tau_of_mem r θ hb, hk]
    simp only [hterm, ← Finset.mul_sum, mul_pow]
    rw [← pow_mul, pow_succ]

theorem moduleT_entry_smul (r : ℕ) {θ θ' : G.Param} {c : ℝ}
    (hu : ∀ b ∈ B, weight θ' u b = c * weight θ u b)
    (h : ∀ a b, a ∈ B → b ∈ B → weight θ' a b = weight θ a b)
    (ht : ∀ b ∈ B, weight θ' b t = weight θ b t) :
    G.moduleT B t r θ' = c ^ r ^ M.depth * G.moduleT B t r θ := by
  unfold moduleT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases hbt : G.adj b t
  · rw [ht b hb, M.tau_entry_smul r hu h hb, M.lev_eq_depth hb hbt]; ring
  · rw [weight_of_not_adj θ hbt, weight_of_not_adj θ' hbt]; ring

end IsPrivateModule

end Graph

end ConservationLaws
