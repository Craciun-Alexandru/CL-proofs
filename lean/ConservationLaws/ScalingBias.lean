/-
Adding neurons with small incoming weights, with biases and for `σ(z) = c z^r`: the substitution
of Section `app-m-sec:limit` in the form used in the proof of Theorem `app-m-thm:ext` (ii)
(sections/appendix/e-monomial-proof.tex, paragraph "New neurons").

This file repeats `Scaling.lean` with two changes: the activation is `z ↦ cc * z^(s+2)` with a
constant `cc`, and the vertices may carry biases. The bias of a new neuron is scaled like its
incoming weights from old neurons (the paper: "its bias, which together form `w_i ∈ ℝ²`"); the
biases of the old neurons are not changed. In the new coordinates the bias entry of the field is
the reduced backward pass `ĝ_v`.

* `Graph.Bi.exists_le_lieRank`: the rank of the limit fields `limW 0` at a point is a lower
  bound for the rank of the network at some parameter (Lemma `app-m-lem:lift`).
* Section `zero`: the limit fields at `ε = 0` (Lemma `app-m-lem:limit` with biases).
-/
import ConservationLaws.Scaling

namespace ConservationLaws

open scoped Classical ContDiff Topology
open Finset

namespace Graph

namespace Bi

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### Rescaling for `σ(z) = c z^r` -/

theorem pre_rescale (cc : ℝ) (r : ℕ) {c : V → ℝ} (hc : ∀ v, c v ≠ 0)
    (hin : ∀ v, G.IsInput v → c v = 1) (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    G.pre (fun z => cc * z ^ r) (rescale r c θ) x v
      = c v * G.pre (fun z => cc * z ^ r) θ x v := by
  induction v using G.acyclic.induction with
  | _ v ih =>
    rw [pre_eq_sum_ite, pre_eq_sum_ite, mul_add, Finset.mul_sum, bias_rescale]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : G.adj a v
    · simp only [h, ↓reduceIte, weight_rescale]
      by_cases ha : G.IsInput a
      · rw [act_of_isInput _ _ _ ha, act_of_isInput _ _ _ ha, hin a ha]
        ring
      · rw [act_of_not_isInput _ _ _ ha, act_of_not_isInput _ _ _ ha, ih a h]
        have := hc a
        field_simp
        ring
    · simp [h]

theorem act_rescale (cc : ℝ) (r : ℕ) {c : V → ℝ} (hc : ∀ v, c v ≠ 0)
    (hin : ∀ v, G.IsInput v → c v = 1) (θ : G.Param) (x : G.Input → ℝ) (v : V) :
    G.act (fun z => cc * z ^ r) (rescale r c θ) x v
      = c v ^ r * G.act (fun z => cc * z ^ r) θ x v := by
  by_cases hv : G.IsInput v
  · rw [act_of_isInput _ _ _ hv, act_of_isInput _ _ _ hv, hin v hv, one_pow, one_mul]
  · rw [act_of_not_isInput _ _ _ hv, act_of_not_isInput _ _ _ hv, pre_rescale cc r hc hin,
      mul_pow]
    ring

theorem deriv_cpow (cc : ℝ) (r : ℕ) (u : ℝ) :
    deriv (fun z : ℝ => cc * z ^ r) u = cc * (r * u ^ (r - 1)) :=
  ((hasDerivAt_pow r u).const_mul cc).deriv

theorem back_rescale (cc : ℝ) (r : ℕ) {c : V → ℝ} (hc : ∀ v, c v ≠ 0)
    (hin : ∀ v, G.IsInput v → c v = 1) (θ : G.Param) (x : G.Input → ℝ) {o : V} (ho : c o = 1)
    (v : V) :
    G.back (fun z => cc * z ^ r) (rescale r c θ) x o v
      = G.back (fun z => cc * z ^ r) θ x o v / c v := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o
    · subst hv; simp [ho]
    · rw [back_eq _ _ _ hv, back_eq _ _ _ hv, pre_rescale cc r hc hin]
      have hsum : ∑ t, weight (rescale r c θ) v t
            * G.back (fun z => cc * z ^ r) (rescale r c θ) x o t
          = (1 / c v ^ r) * ∑ t, weight θ v t * G.back (fun z => cc * z ^ r) θ x o t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : G.adj v t
        · rw [ih t h, weight_rescale]
          have := hc t
          have := hc v
          field_simp
        · rw [weight_of_not_adj _ h, weight_of_not_adj _ h]; simp
      rw [hsum, deriv_cpow, deriv_cpow]
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0; simp
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have := hc v
        simp only [Nat.add_sub_cancel, mul_pow]
        field_simp
        ring

/-! ### Diagonal maps of the parameter space, with biases -/

/-- Multiply the weight of every edge `a → v` by `m a v` and the bias of `v` by `mb v`. -/
noncomputable def scaleB (m : V → V → ℝ) (mb : V → ℝ) (θ : G.Param) : G.Param :=
  paramOf (fun a v => m a v * weight θ a v) (fun v => mb v * bias θ v)

@[simp] theorem weight_scaleB (m : V → V → ℝ) (mb : V → ℝ) (θ : G.Param) (a v : V) :
    weight (scaleB m mb θ) a v = m a v * weight θ a v := by
  rw [scaleB, weight_paramOf]
  by_cases h : G.adj a v
  · simp [h]
  · simp [h, weight_of_not_adj θ h]

@[simp] theorem bias_scaleB (m : V → V → ℝ) (mb : V → ℝ) (θ : G.Param) (v : V) :
    bias (scaleB m mb θ) v = mb v * bias θ v := by
  rw [scaleB, bias_paramOf]
  by_cases h : G.biased v
  · simp [h]
  · simp [h, bias_of_not_biased θ h]

/-- The diagonal map as a continuous linear equivalence, if no factor vanishes. -/
noncomputable def scaleBE (m : V → V → ℝ) (mb : V → ℝ) (hm : ∀ a v, m a v ≠ 0)
    (hmb : ∀ v, mb v ≠ 0) : G.Param ≃L[ℝ] G.Param :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := scaleB m mb
      invFun := scaleB (fun a v => (m a v)⁻¹) (fun v => (mb v)⁻¹)
      map_add' := fun θ ξ => ext_weight_bias (fun a v => by simp [mul_add])
        (fun v => by simp [mul_add])
      map_smul' := fun c θ => ext_weight_bias (fun a v => by simp [mul_left_comm])
        (fun v => by simp [mul_left_comm])
      left_inv := fun θ => ext_weight_bias
        (fun a v => by simp [← mul_assoc, inv_mul_cancel₀ (hm a v)])
        (fun v => by simp [← mul_assoc, inv_mul_cancel₀ (hmb v)])
      right_inv := fun θ => ext_weight_bias
        (fun a v => by simp [← mul_assoc, mul_inv_cancel₀ (hm a v)])
        (fun v => by simp [← mul_assoc, mul_inv_cancel₀ (hmb v)]) }

@[simp] theorem scaleBE_apply (m : V → V → ℝ) (mb : V → ℝ) (hm : ∀ a v, m a v ≠ 0)
    (hmb : ∀ v, mb v ≠ 0) (θ : G.Param) : scaleBE m mb hm hmb θ = scaleB m mb θ := rfl

/-! ### The substitution -/

section subst

variable (New : V → Prop) (κ : V → V → ℝ) (T : ℝ) (cc : ℝ) (s : ℕ)

/-- The polynomial part `Ψ_ε` of the substitution; the biases are not changed. -/
noncomputable def psi (ε : ℝ) (p : G.Param) : G.Param :=
  paramOf (psiW New κ T s ε p) (fun v => bias p v)

/-- **The substitution** `Φ_ε`. -/
noncomputable def phi (ε : ℝ) (p : G.Param) : G.Param :=
  rescale (s + 2) (cfac New ε) (psi New κ T s ε p)

/-- The reduced backward pass: `ĝ_v = g_v / ε²` at a new neuron, `g_v` at an old one. -/
noncomputable def bhat (ε : ℝ) (p : G.Param) (x : G.Input → ℝ) (o : V) (v : V) : ℝ :=
  G.backW (fun v => deriv (fun z : ℝ => cc * z ^ (s + 2))
    (G.pre (fun z => cc * z ^ (s + 2)) (psi New κ T s ε p) x v)) (hatW New κ T s ε p) o v

/-- **The fields in the new coordinates**, defined for all `ε`, also `ε = 0`. -/
noncomputable def limW (ε : ℝ) (k : (G.Input → ℝ) × G.Output) (p : G.Param) : G.Param :=
  paramOf (fun a v => (if New a ∧ ¬ New v then T else 1)
    * (bhat New κ T cc s ε p k.1 k.2 v
      * G.act (fun z => cc * z ^ (s + 2)) (psi New κ T s ε p) k.1 a))
    (fun v => bhat New κ T cc s ε p k.1 k.2 v)

variable {New κ T cc s}

omit [Fintype V] in
theorem cfac_ne_zero {ε : ℝ} (hε : ε ≠ 0) (v : V) : cfac New ε v ≠ 0 := by
  unfold cfac; split_ifs <;> simp [hε]

theorem weight_psi (ε : ℝ) (p : G.Param) (a v : V) :
    weight (psi New κ T s ε p) a v = if G.adj a v then psiW New κ T s ε p a v else 0 := by
  rw [psi, weight_paramOf]

theorem bias_psi (ε : ℝ) (p : G.Param) (v : V) : bias (psi New κ T s ε p) v = bias p v := by
  rw [psi, bias_paramOf]
  by_cases h : G.biased v
  · simp [h]
  · simp [h, bias_of_not_biased p h]

theorem back_psi (ε : ℝ) (p : G.Param) (x : G.Input → ℝ) {o : V} (ho : ¬ New o) (v : V) :
    G.back (fun z => cc * z ^ (s + 2)) (psi New κ T s ε p) x o v
      = (if New v then ε ^ 2 else 1) * bhat New κ T cc s ε p x o v := by
  rw [back_eq_backW, bhat]
  refine backW_scale (c := fun v => if New v then ε ^ 2 else 1) (by simp [ho]) ?_ v
  intro a t hadj
  simp only [weight_psi, hadj, ↓reduceIte, psiW, hatW]
  split_ifs <;> ring

/-- `Φ_ε` is affine with linear part `(mu, cfac)`. -/
theorem phi_eq {ε : ℝ} (hε : ε ≠ 0) (p : G.Param) :
    phi New κ T s ε p = scaleB (mu New T s ε) (cfac New ε) p + phi New κ T s ε 0 := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · simp only [phi, weight_add, weight_scaleB, weight_rescale, weight_psi]
    by_cases hadj : G.adj a v
    · simp only [hadj, ↓reduceIte, psiW, mu, cfac]
      have h0 : weight (0 : G.Param) a v = 0 := by simp [weight]
      rw [h0]
      split_ifs <;> field_simp <;> ring
    · simp [hadj, weight_of_not_adj p hadj]
  · simp only [phi, bias_add, bias_scaleB, bias_rescale, bias_psi, bias_zero, mul_zero, add_zero]

/-- **The gradient fields in the new coordinates** (Lemma `app-m-lem:limit`, exact form, with
biases): for `ε ≠ 0` the field `limW ε` is the gradient field of the network, pulled back by
`Φ_ε`. -/
theorem scaleB_limW (hin : ∀ v, G.IsInput v → ¬ New v)
    (hout : ∀ o : G.Output, ¬ New o.1) {ε : ℝ} (hε : ε ≠ 0) (hT : T ≠ 0)
    (k : (G.Input → ℝ) × G.Output) (p : G.Param) :
    scaleB (mu New T s ε) (cfac New ε) (limW New κ T cc s ε k p)
      = (G.family (fun z => cc * z ^ (s + 2)) ∅).field (phi New κ T s ε p) k.1 k.2 := by
  have hσ : Differentiable ℝ fun z : ℝ => cc * z ^ (s + 2) := by fun_prop
  have hc : ∀ v, cfac New ε v ≠ 0 := cfac_ne_zero hε
  have hci : ∀ v, G.IsInput v → cfac New ε v = 1 := fun v hv => by simp [cfac, hin v hv]
  have hco : cfac New ε k.2.1 = 1 := by simp [cfac, hout k.2]
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_scaleB, weight_field hσ, limW, weight_paramOf]
    by_cases hadj : G.adj a v
    · simp only [hadj, ↓reduceIte, phi]
      rw [back_rescale _ _ hc hci _ _ hco, act_rescale _ _ hc hci, back_psi _ _ _ (hout k.2)]
      simp only [mu, cfac]
      split_ifs <;> simp_all <;> field_simp <;> ring
    · simp [hadj]
  · rw [bias_scaleB, bias_field hσ, limW, bias_paramOf]
    by_cases hb : G.biased v
    · simp only [hb, ↓reduceIte, phi]
      rw [back_rescale _ _ hc hci _ _ hco, back_psi _ _ _ (hout k.2)]
      simp only [cfac]
      split_ifs <;> simp_all
      field_simp
    · simp [hb]

/-! ### Smoothness in `(ε, p)` -/

theorem contDiff_psi : ContDiff ℝ ∞ fun q : ℝ × G.Param => psi New κ T s q.1 q.2 := by
  refine contDiff_paramOf (fun a v => ?_) (fun v => (contDiff_bias v).comp contDiff_snd)
  have hw : ContDiff ℝ ∞ fun q : ℝ × G.Param => weight q.2 a v :=
    (contDiff_weight a v).comp contDiff_snd
  have hε : ∀ n : ℕ, ContDiff ℝ ∞ fun q : ℝ × G.Param => q.1 ^ n := fun n => contDiff_fst.pow n
  unfold psiW
  split_ifs
  · exact (hε _).mul hw
  · exact ((hε _).mul contDiff_const).add ((hε _).mul (contDiff_const.mul hw))
  · exact hw

theorem contDiff_bhat (x : G.Input → ℝ) (o v : V) :
    ContDiff ℝ ∞ fun q : ℝ × G.Param => bhat New κ T cc s q.1 q.2 x o v := by
  have hσ : ContDiff ℝ ∞ fun z : ℝ => cc * z ^ (s + 2) := contDiff_const.mul (contDiff_id.pow _)
  have hσ' : ContDiff ℝ ∞ (deriv fun z : ℝ => cc * z ^ (s + 2)) :=
    (contDiff_infty_iff_deriv.mp hσ).2
  exact contDiff_backW (fun v => hσ'.comp ((contDiff_pre hσ x v).comp contDiff_psi))
    (fun a v => contDiff_hatW a v) _ _

theorem contDiff_limW (k : (G.Input → ℝ) × G.Output) :
    ContDiff ℝ ∞ fun q : ℝ × G.Param => limW New κ T cc s q.1 k q.2 := by
  have hσ : ContDiff ℝ ∞ fun z : ℝ => cc * z ^ (s + 2) := contDiff_const.mul (contDiff_id.pow _)
  refine contDiff_paramOf (fun a v => ?_) (fun v => contDiff_bhat _ _ _)
  exact contDiff_const.mul
    ((contDiff_bhat _ _ _).mul ((contDiff_act hσ k.1 a).comp contDiff_psi))

/-! ### The limit `ε → 0` -/

/-- **Lemma `app-m-lem:lift`, for the substitution on a graph with biases.** The rank at a
point `p` of the Lie algebra generated by the limit fields `limW 0` is a lower bound for the
rank `K(θ)` of the network at some parameter `θ`. -/
theorem exists_le_lieRank (hin : ∀ v, G.IsInput v → ¬ New v)
    (hout : ∀ o : G.Output, ¬ New o.1) (hT : T ≠ 0) (p : G.Param) :
    ∃ θ : G.Param, lieDim (limW New κ T cc s 0) p
      ≤ (G.family (fun z => cc * z ^ (s + 2)) ∅).lieRank θ := by
  have hW : ∀ k, ContDiff ℝ ∞ fun q : ℝ × G.Param => limW New κ T cc s q.1 k q.2 :=
    contDiff_limW
  have hev := eventually_lieDim_le hW 0 p
  have hne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨ε, hle, hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨phi New κ T s ε p, hle.trans (le_of_eq ?_)⟩
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => cc * z ^ (s + 2)) Set.univ :=
    fun z _ => analyticAt_const.mul ((analyticAt_id (𝕜 := ℝ) (z := z)).pow (s + 2))
  have h := lieDim_eq_of_equiv
    (scaleBE (mu New T s ε) (cfac New ε) (mu_ne_zero hε hT) (cfac_ne_zero hε))
    (phi New κ T s ε 0)
    (B := limW New κ T cc s ε) (B' := (G.family (fun z => cc * z ^ (s + 2)) ∅).gens)
    (contDiff_param hW ε) (fun k => G.contDiff_field hσ k.1 k.2)
    (fun k q => by
      rw [scaleBE_apply, scaleB_limW hin hout hε hT, scaleBE_apply, ← phi_eq hε]; rfl) p
  rw [Family.lieRank_eq, ← h, scaleBE_apply, ← phi_eq hε]

end subst

/-! ### The limit fields at `ε = 0` -/

section zero

variable {V' : Type*} [Fintype V'] {G' : Graph V'} {New : V → Prop} {κ : V → V → ℝ} {T cc : ℝ}
  {s : ℕ}

/-- The restriction of a parameter to a subnetwork, with its biases. -/
noncomputable def restrB (ι : V' → V) (p : G.Param) : G'.Param :=
  paramOf (fun a v => weight p (ι a) (ι v)) (fun v => bias p (ι v))

theorem weight_restrB {ι : V' → V} (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (p : G.Param)
    (a v : V') : weight (restrB (G' := G') ι p) a v = weight p (ι a) (ι v) := by
  rw [restrB, weight_paramOf]
  by_cases h : G'.adj a v
  · simp [h]
  · simp [h, weight_of_not_adj p (fun h' => h ((hadj a v).mpr h'))]

theorem bias_restrB {ι : V' → V} (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (p : G.Param)
    (v : V') : bias (restrB (G' := G') ι p) v = bias p (ι v) := by
  rw [restrB, bias_paramOf]
  by_cases h : G'.biased v
  · simp [h]
  · simp [h, bias_of_not_biased p (fun h' => h ((hbi v).mpr h'))]

theorem weight_psi_zero (p : G.Param) (a v : V) :
    weight (psi New κ T s 0 p) a v = if New a then 0 else weight p a v := by
  rw [weight_psi]
  have h4 : (0 : ℝ) ^ (2 * s + 4) = 0 := zero_pow (by omega)
  by_cases h : G.adj a v
  · simp only [h, ↓reduceIte, psiW, h4]
    split_ifs <;> simp
  · simp [h, weight_of_not_adj p h]

variable {ι : V' → V}

/-- At `ε = 0` the pre-activations of the old vertices are those of the old network. -/
theorem pre_psi_zero (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (σ : ℝ → ℝ) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (v : V') :
    G.pre σ (psi New κ T s 0 p) x (ι v) = G'.pre σ (restrB ι p) x' v := by
  refine pre_embed hι hadj hinp σ (fun a v => ?_) (fun v => ?_) (fun a ha v => ?_) hx v
  · rw [weight_restrB hadj, weight_psi_zero, if_neg ((hold _).mpr ⟨a, rfl⟩ : ¬ New (ι a))]
  · rw [bias_restrB hbi, bias_psi]
  · rw [weight_psi_zero, if_pos (by by_contra h; exact ha ((hold a).mp h))]

/-- At `ε = 0` the activations of the old vertices are those of the old network. -/
theorem act_psi_zero (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (σ : ℝ → ℝ) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (v : V') :
    G.act σ (psi New κ T s 0 p) x (ι v) = G'.act σ (restrB ι p) x' v := by
  refine act_embed hι hadj hinp σ (fun a v => ?_) (fun v => ?_) (fun a ha v => ?_) hx v
  · rw [weight_restrB hadj, weight_psi_zero, if_neg ((hold _).mpr ⟨a, rfl⟩ : ¬ New (ι a))]
  · rw [bias_restrB hbi, bias_psi]
  · rw [weight_psi_zero, if_pos (by by_contra h; exact ha ((hold a).mp h))]

/-- At `ε = 0` the pre-activation of any vertex is a combination of the activations of the old
network, plus its bias. For a new neuron this is `u_i = ⟨v_i, (a^{ℓ-1}, 1)⟩`. -/
theorem pre_psi_zero' (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (σ : ℝ → ℝ) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (v : V) :
    G.pre σ (psi New κ T s 0 p) x v
      = ∑ a', weight p (ι a') v * G'.act σ (restrB ι p) x' a' + bias p v := by
  rw [pre_eq, bias_psi]
  congr 1
  symm
  refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun a => ?_)
  · rw [weight_psi_zero, if_pos (by by_contra h; exact ha ((hold a).mp h)), zero_mul]
  · rw [weight_psi_zero, if_neg ((hold _).mpr ⟨a, rfl⟩ : ¬ New (ι a)),
      act_psi_zero hι hadj hinp hold hbi σ p hx]

/-- At `ε = 0` the reduced backward pass on the old vertices is the backward pass of the old
network. -/
theorem bhat_zero_old (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (o' v : V') :
    bhat New κ T cc s 0 p x (ι o') (ι v)
      = G'.back (fun z => cc * z ^ (s + 2)) (restrB ι p) x' o' v := by
  induction v using G'.wf_flip.induction with
  | _ v ih =>
    unfold bhat at ih ⊢
    rw [backW_eq_ite, back_eq_ite]
    by_cases hv : v = o'
    · simp [hv]
    · have hv' : ι v ≠ ι o' := fun h => hv (hι h)
      simp only [hv, hv', ↓reduceIte]
      rw [pre_psi_zero hι hadj hinp hold hbi _ p hx]
      congr 1
      symm
      refine Fintype.sum_of_injective ι hι _ _ (fun t ht => ?_) (fun t => ?_)
      · have hN : New t := by by_contra h; exact ht ((hold t).mp h)
        rw [hatW_zero]
        simp [hN]
      · have hNv : ¬ New (ι v) := (hold _).mpr ⟨v, rfl⟩
        have hNt : ¬ New (ι t) := (hold _).mpr ⟨t, rfl⟩
        by_cases h : G'.adj v t
        · have h' : G.adj (ι v) (ι t) := (hadj v t).mp h
          simp only [h, h', ↓reduceIte]
          rw [ih t h, hatW_zero, weight_restrB hadj]
          simp [hNv, hNt]
        · have h' : ¬ G.adj (ι v) (ι t) := fun h' => h ((hadj v t).mpr h')
          simp [h, h']

/-- At `ε = 0` the reduced backward pass at a new neuron `i` is
`ĝ_i = σ'(u_i) ∑_t T κ_{it} g_t`, with the backward pass `g` of the old network. -/
theorem bhat_zero_new (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hbi : ∀ v, G'.biased v ↔ G.biased (ι v)) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (o' : V') {v : V}
    (hv : New v) :
    bhat New κ T cc s 0 p x (ι o') v
      = deriv (fun z : ℝ => cc * z ^ (s + 2))
          (G.pre (fun z => cc * z ^ (s + 2)) (psi New κ T s 0 p) x v)
        * ∑ t', (if G.adj v (ι t') then T * κ v (ι t') else 0)
            * G'.back (fun z => cc * z ^ (s + 2)) (restrB ι p) x' o' t' := by
  have hold' := bhat_zero_old (κ := κ) (T := T) (cc := cc) (s := s) hι hadj hinp hold hbi p hx o'
  have hvo : v ≠ ι o' := fun h => (hold v).mpr ⟨o', h.symm⟩ hv
  unfold bhat at hold' ⊢
  rw [backW_eq_ite]
  simp only [hvo, ↓reduceIte]
  congr 1
  symm
  refine Fintype.sum_of_injective ι hι _ _ (fun t ht => ?_) (fun t => ?_)
  · have hN : New t := by by_contra h; exact ht ((hold t).mp h)
    rw [hatW_zero]
    simp [hN]
  · have hNt : ¬ New (ι t) := (hold _).mpr ⟨t, rfl⟩
    rw [hold' t, hatW_zero]
    by_cases h : G.adj v (ι t)
    · simp [h, hv, hNt]
    · simp [h]

end zero

end Bi

end Graph

end ConservationLaws
