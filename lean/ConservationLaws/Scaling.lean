/-
Adding neurons with small incoming weights: the substitution of Section `app-m-sec:limit`
(sections/appendix/e-monomial-proof.tex), on an arbitrary graph.

Paper: Lemma `app-m-lem:limit` and Lemma `app-m-lem:lift`. The vertices of a graph are divided
into *old* and *new* ones. The substitution

  old → old : `w`,            old → new : `ε v`,
  new → old : `ε^{2-r} T κ + ε^r T⁻¹ γ`,      new → new : `ε^{r+1} ω`

is an invertible affine map `Φ_ε` of the parameter space for `ε ≠ 0`. In the new coordinates the
gradient fields are the fields `limW ε` below, which are smooth in `(ε, p)` *including* `ε = 0`.
Hence the rank of the Lie algebra of the limit fields `limW 0` at any point is a lower bound for
the rank of the network at some parameter (`exists_le_lieRank`).

The paper obtains the expansion in `ε` from the forward and the backward pass. Here the
substitution is factored as `Φ_ε = rescale (c_ε) ∘ Ψ_ε`, where `c_ε = ε` on the new neurons and
`Ψ_ε` is a polynomial map (also at `ε = 0`), and the factor `ε²` of the backward pass at a new
neuron is taken out by `backW_scale`.
-/
import ConservationLaws.SubNetwork
import ConservationLaws.Lift
import ConservationLaws.NetworkRegularity

namespace ConservationLaws

open scoped Classical ContDiff Topology
open Finset

namespace Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The backward recursion with prescribed coefficients -/

variable (G) in
/-- The backward recursion `g_o = 1`, `g_v = d_v ∑_t W_{vt} g_t` with arbitrary numbers `d_v` in
place of `σ'(u_v)` and `W_{vt}` in place of the weights. -/
noncomputable def backW (d : V → ℝ) (W : V → V → ℝ) (o : V) : V → ℝ :=
  G.wf_flip.fix fun v rec =>
    if v = o then 1 else d v * ∑ t, if h : G.adj v t then W v t * rec t h else 0

theorem backW_eq_ite (d : V → ℝ) (W : V → V → ℝ) (o v : V) :
    G.backW d W o v = if v = o then 1
      else d v * ∑ t, if G.adj v t then W v t * G.backW d W o t else 0 := by
  rw [backW, WellFounded.fix_eq]
  rfl

theorem back_eq_backW (σ : ℝ → ℝ) (θ : G.Param) (x : G.Input → ℝ) (o v : V) :
    G.back σ θ x o v
      = G.backW (fun v => deriv σ (G.pre σ θ x v)) (fun a v => weight θ a v) o v := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    rw [back_eq_ite, backW_eq_ite]
    by_cases hv : v = o
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hsum : ∀ t ∈ (Finset.univ : Finset V),
          (if G.adj v t then weight θ v t * G.back σ θ x o t else 0)
            = if G.adj v t then weight θ v t * G.backW (fun v => deriv σ (G.pre σ θ x v))
                (fun a v => weight θ a v) o t else 0 := by
        intro t _
        by_cases h : G.adj v t
        · simp only [h, ↓reduceIte]; rw [ih t h]
        · simp [h]
      rw [Finset.sum_congr rfl hsum]

/-- If `W_{vt} c_t = c_v W'_{vt}` on all edges and `c_o = 1`, then the solutions of the two
backward recursions differ by the factor `c_v`. No `c_v` has to be nonzero. -/
theorem backW_scale {d : V → ℝ} {W W' : V → V → ℝ} {c : V → ℝ} {o : V} (ho : c o = 1)
    (h : ∀ v t, G.adj v t → W v t * c t = c v * W' v t) (v : V) :
    G.backW d W o v = c v * G.backW d W' o v := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    rw [backW_eq_ite, backW_eq_ite (W := W')]
    by_cases hv : v = o
    · simp [hv, ho]
    · simp only [hv, ↓reduceIte]
      have hsum : ∀ t ∈ (Finset.univ : Finset V),
          (if G.adj v t then W v t * G.backW d W o t else 0)
            = c v * if G.adj v t then W' v t * G.backW d W' o t else 0 := by
        intro t _
        by_cases hadj : G.adj v t
        · simp only [hadj, ↓reduceIte]
          rw [ih t hadj, ← mul_assoc, h v t hadj, mul_assoc]
        · simp only [hadj, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum, mul_left_comm]

theorem contDiff_backW {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : F → V → ℝ}
    {W : F → V → V → ℝ} (hd : ∀ v, ContDiff ℝ ∞ fun q => d q v)
    (hW : ∀ a v, ContDiff ℝ ∞ fun q => W q a v) (o v : V) :
    ContDiff ℝ ∞ fun q => G.backW (d q) (W q) o v := by
  induction v using G.wf_flip.induction with
  | _ v ih =>
    have hfun : (fun q => G.backW (d q) (W q) o v) = fun q =>
        if v = o then 1
        else d q v * ∑ t, if G.adj v t then W q v t * G.backW (d q) (W q) o t else 0 :=
      funext fun q => backW_eq_ite _ _ o v
    rw [hfun]
    by_cases hvo : v = o
    · simp only [hvo, ↓reduceIte]
      exact contDiff_const
    · simp only [hvo, ↓reduceIte]
      refine (hd v).mul (ContDiff.sum fun t _ => ?_)
      by_cases h : G.adj v t
      · simp only [h, ↓reduceIte]
        exact (hW v t).mul (ih t h)
      · simp only [h, ↓reduceIte]
        exact contDiff_const

/-! ### Diagonal maps of the parameter space -/

/-- Multiply the weight of every edge `a → v` by `m a v`. -/
noncomputable def scaleP (m : V → V → ℝ) (θ : G.Param) : G.Param :=
  paramOf (fun a v => m a v * weight θ a v) (fun v => bias θ v)

@[simp] theorem weight_scaleP (m : V → V → ℝ) (θ : G.Param) (a v : V) :
    weight (scaleP m θ) a v = m a v * weight θ a v := by
  rw [scaleP, weight_paramOf]
  by_cases h : G.adj a v
  · simp [h]
  · simp [h, weight_of_not_adj θ h]

@[simp] theorem bias_scaleP (m : V → V → ℝ) (θ : G.Param) (v : V) :
    bias (scaleP m θ) v = bias θ v := by
  rw [scaleP, bias_paramOf]
  by_cases h : G.biased v
  · simp [h]
  · simp [h, bias_of_not_biased θ h]

/-- The diagonal map as a continuous linear equivalence, if no factor vanishes. -/
noncomputable def scaleE (m : V → V → ℝ) (hm : ∀ a v, m a v ≠ 0) : G.Param ≃L[ℝ] G.Param :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := scaleP m
      invFun := scaleP fun a v => (m a v)⁻¹
      map_add' := fun θ ξ => ext_weight_bias (fun a v => by simp [mul_add]) (fun v => by simp)
      map_smul' := fun c θ => ext_weight_bias (fun a v => by simp [mul_left_comm])
        (fun v => by simp)
      left_inv := fun θ => ext_weight_bias
        (fun a v => by simp [← mul_assoc, inv_mul_cancel₀ (hm a v)]) (fun v => by simp)
      right_inv := fun θ => ext_weight_bias
        (fun a v => by simp [← mul_assoc, mul_inv_cancel₀ (hm a v)]) (fun v => by simp) }

@[simp] theorem scaleE_apply (m : V → V → ℝ) (hm : ∀ a v, m a v ≠ 0) (θ : G.Param) :
    scaleE m hm θ = scaleP m θ := rfl

/-! ### The substitution -/

section subst

variable (New : V → Prop) (κ : V → V → ℝ) (T : ℝ) (s : ℕ)

/-- The weights of `Ψ_ε p`. The degree of the activation is `r = s + 2`. -/
noncomputable def psiW (ε : ℝ) (p : G.Param) (a v : V) : ℝ :=
  if New a then
    if New v then ε ^ (2 * s + 4) * weight p a v
    else ε ^ 2 * (T * κ a v) + ε ^ (2 * s + 4) * (T⁻¹ * weight p a v)
  else weight p a v

/-- The polynomial part `Ψ_ε` of the substitution. -/
noncomputable def psi (ε : ℝ) (p : G.Param) : G.Param :=
  paramOf (psiW New κ T s ε p) (fun v => bias p v)

/-- The scaling factor of a neuron: `ε` for a new neuron, `1` for an old one. -/
noncomputable def cfac (ε : ℝ) (v : V) : ℝ := if New v then ε else 1

/-- **The substitution** `Φ_ε` of Section `app-m-sec:limit`. -/
noncomputable def phi (ε : ℝ) (p : G.Param) : G.Param :=
  rescale (s + 2) (cfac New ε) (psi New κ T s ε p)

/-- The linear part of `Φ_ε`. -/
noncomputable def mu (ε : ℝ) (a v : V) : ℝ :=
  if New a then (if New v then ε ^ (s + 3) else ε ^ (s + 2) * T⁻¹)
  else (if New v then ε else 1)

/-- The weights `ŵ` of the reduced backward pass. -/
noncomputable def hatW (ε : ℝ) (p : G.Param) (a v : V) : ℝ :=
  (if New a then
    if New v then ε ^ (2 * s + 2) * weight p a v
    else T * κ a v + ε ^ (2 * s + 2) * (T⁻¹ * weight p a v)
  else weight p a v) * (if New v then ε ^ 2 else 1)

/-- The reduced backward pass: `ĝ_v = g_v / ε²` at a new neuron, `g_v` at an old one. -/
noncomputable def bhat (ε : ℝ) (p : G.Param) (x : G.Input → ℝ) (o : V) (v : V) : ℝ :=
  G.backW (fun v => deriv (fun z : ℝ => z ^ (s + 2))
    (G.pre (fun z => z ^ (s + 2)) (psi New κ T s ε p) x v)) (hatW New κ T s ε p) o v

/-- **The fields in the new coordinates** (`X̃^ε_x` of Lemma `app-m-lem:limit`), defined for all
`ε`, also `ε = 0`. -/
noncomputable def limW (ε : ℝ) (k : (G.Input → ℝ) × G.Output) (p : G.Param) : G.Param :=
  paramOf (fun a v => (if New a ∧ ¬ New v then T else 1)
    * (bhat New κ T s ε p k.1 k.2 v * G.act (fun z => z ^ (s + 2)) (psi New κ T s ε p) k.1 a))
    (fun _ => 0)

variable {New κ T s}

theorem mu_ne_zero {ε : ℝ} (hε : ε ≠ 0) (hT : T ≠ 0) (a v : V) : mu New T s ε a v ≠ 0 := by
  unfold mu
  split_ifs
  · exact pow_ne_zero _ hε
  · exact mul_ne_zero (pow_ne_zero _ hε) (inv_ne_zero hT)
  · exact hε
  · exact one_ne_zero

theorem weight_psi (ε : ℝ) (p : G.Param) (a v : V) :
    weight (psi New κ T s ε p) a v = if G.adj a v then psiW New κ T s ε p a v else 0 := by
  rw [psi, weight_paramOf]

theorem back_psi (ε : ℝ) (p : G.Param) (x : G.Input → ℝ) {o : V} (ho : ¬ New o) (v : V) :
    G.back (fun z => z ^ (s + 2)) (psi New κ T s ε p) x o v
      = (if New v then ε ^ 2 else 1) * bhat New κ T s ε p x o v := by
  rw [back_eq_backW, bhat]
  refine backW_scale (c := fun v => if New v then ε ^ 2 else 1) (by simp [ho]) ?_ v
  intro a t hadj
  simp only [weight_psi, hadj, ↓reduceIte, psiW, hatW]
  split_ifs <;> ring

/-- `Φ_ε` is affine with linear part `mu`. -/
theorem phi_eq (hnb : ∀ v, ¬ G.biased v) {ε : ℝ} (hε : ε ≠ 0) (p : G.Param) :
    phi New κ T s ε p = scaleP (mu New T s ε) p + phi New κ T s ε 0 := by
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · simp only [phi, weight_add, weight_scaleP, weight_rescale, weight_psi]
    by_cases hadj : G.adj a v
    · simp only [hadj, ↓reduceIte, psiW, mu, cfac]
      have h0 : weight (0 : G.Param) a v = 0 := by simp [weight]
      rw [h0]
      split_ifs <;> field_simp <;> ring
    · simp [hadj, weight_of_not_adj p hadj]
  · simp [bias_of_not_biased _ (hnb v)]

/-- **The gradient fields in the new coordinates** (Lemma `app-m-lem:limit`, exact form): for
`ε ≠ 0` the field `limW ε` is the gradient field of the network, pulled back by `Φ_ε`. -/
theorem scaleP_limW (hnb : ∀ v, ¬ G.biased v) (hin : ∀ v, G.IsInput v → ¬ New v)
    (hout : ∀ o : G.Output, ¬ New o.1) {ε : ℝ} (hε : ε ≠ 0) (hT : T ≠ 0)
    (k : (G.Input → ℝ) × G.Output) (p : G.Param) :
    scaleP (mu New T s ε) (limW New κ T s ε k p)
      = (G.family (fun z => z ^ (s + 2)) ∅).field (phi New κ T s ε p) k.1 k.2 := by
  have hσ : Differentiable ℝ fun z : ℝ => z ^ (s + 2) := by fun_prop
  have hc : ∀ v, cfac New ε v ≠ 0 := fun v => by unfold cfac; split_ifs <;> simp [hε]
  have hci : ∀ v, G.IsInput v → cfac New ε v = 1 := fun v hv => by simp [cfac, hin v hv]
  have hco : cfac New ε k.2.1 = 1 := by simp [cfac, hout k.2]
  refine ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [weight_scaleP, weight_field hσ, limW, weight_paramOf]
    by_cases hadj : G.adj a v
    · simp only [hadj, ↓reduceIte, phi]
      rw [back_rescale _ hc hci _ _ hco, act_rescale _ hc hci, back_psi _ _ _ (hout k.2)]
      simp only [mu, cfac]
      split_ifs <;> simp_all <;> field_simp <;> ring
    · simp [hadj]
  · rw [bias_of_not_biased _ (hnb v), bias_of_not_biased _ (hnb v)]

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

theorem contDiff_hatW (a v : V) :
    ContDiff ℝ ∞ fun q : ℝ × G.Param => hatW New κ T s q.1 q.2 a v := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × G.Param => weight q.2 a v :=
    (contDiff_weight a v).comp contDiff_snd
  have hε : ∀ n : ℕ, ContDiff ℝ ∞ fun q : ℝ × G.Param => q.1 ^ n := fun n => contDiff_fst.pow n
  unfold hatW
  split_ifs
  · exact ((hε _).mul hw).mul (hε _)
  · exact (contDiff_const.add ((hε _).mul (contDiff_const.mul hw))).mul contDiff_const
  · exact hw.mul (hε _)
  · exact hw.mul contDiff_const

theorem contDiff_limW (k : (G.Input → ℝ) × G.Output) :
    ContDiff ℝ ∞ fun q : ℝ × G.Param => limW New κ T s q.1 k q.2 := by
  have hσ : ContDiff ℝ ∞ fun z : ℝ => z ^ (s + 2) := contDiff_id.pow _
  have hσ' : ContDiff ℝ ∞ (deriv fun z : ℝ => z ^ (s + 2)) := (contDiff_infty_iff_deriv.mp hσ).2
  refine contDiff_paramOf (fun a v => ?_) (fun v => contDiff_const)
  refine contDiff_const.mul (ContDiff.mul ?_ ((contDiff_act hσ k.1 a).comp contDiff_psi))
  exact contDiff_backW (fun v => hσ'.comp ((contDiff_pre hσ k.1 v).comp contDiff_psi))
    (fun a v => contDiff_hatW a v) _ _

/-! ### The limit `ε → 0` -/

/-- **Lemma `app-m-lem:lift`, for the substitution on a graph.** The rank at a point `p` of the
Lie algebra generated by the limit fields `limW 0` is a lower bound for the rank `K(θ)` of the
network at some parameter `θ`. -/
theorem exists_le_lieRank (hnb : ∀ v, ¬ G.biased v) (hin : ∀ v, G.IsInput v → ¬ New v)
    (hout : ∀ o : G.Output, ¬ New o.1) (hT : T ≠ 0) (p : G.Param) :
    ∃ θ : G.Param, lieDim (limW New κ T s 0) p
      ≤ (G.family (fun z => z ^ (s + 2)) ∅).lieRank θ := by
  have hW : ∀ k, ContDiff ℝ ∞ fun q : ℝ × G.Param => limW New κ T s q.1 k q.2 := contDiff_limW
  have hev := eventually_lieDim_le hW 0 p
  have hne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨ε, hle, hε⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨phi New κ T s ε p, hle.trans (le_of_eq ?_)⟩
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ (s + 2)) Set.univ :=
    fun z _ => (analyticAt_id.pow _)
  have h := lieDim_eq_of_equiv (scaleE (mu New T s ε) (mu_ne_zero hε hT)) (phi New κ T s ε 0)
    (B := limW New κ T s ε) (B' := (G.family (fun z => z ^ (s + 2)) ∅).gens)
    (contDiff_param hW ε) (fun k => G.contDiff_field hσ k.1 k.2)
    (fun k q => by
      rw [scaleE_apply, scaleP_limW hnb hin hout hε hT, scaleE_apply, ← phi_eq hnb hε]; rfl) p
  rw [Family.lieRank_eq, ← h, scaleE_apply, ← phi_eq hnb hε]

end subst

/-! ### The limit fields at `ε = 0`

At `ε = 0` the new neurons do not act on the old ones: on the old vertices the forward and the
(reduced) backward pass are those of the old network, and a new neuron reads the activations
of the old network and the backward pass of the old network. -/

section zero

variable {V' : Type*} [Fintype V'] {G' : Graph V'} {New : V → Prop} {κ : V → V → ℝ} {T : ℝ}
  {s : ℕ}

/-- The restriction of a parameter to a subnetwork. -/
noncomputable def restr (ι : V' → V) (p : G.Param) : G'.Param :=
  paramOf (fun a v => weight p (ι a) (ι v)) (fun _ => 0)

theorem weight_restr {ι : V' → V} (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (p : G.Param)
    (a v : V') : weight (restr (G' := G') ι p) a v = weight p (ι a) (ι v) := by
  rw [restr, weight_paramOf]
  by_cases h : G'.adj a v
  · simp [h]
  · simp [h, weight_of_not_adj p (fun h' => h ((hadj a v).mpr h'))]

theorem weight_psi_zero (p : G.Param) (a v : V) :
    weight (psi New κ T s 0 p) a v = if New a then 0 else weight p a v := by
  rw [weight_psi]
  have h4 : (0 : ℝ) ^ (2 * s + 4) = 0 := zero_pow (by omega)
  by_cases h : G.adj a v
  · simp only [h, ↓reduceIte, psiW, h4]
    split_ifs <;> simp
  · simp [h, weight_of_not_adj p h]

theorem hatW_zero (p : G.Param) (a v : V) :
    hatW New κ T s 0 p a v
      = (if New a then (if New v then 0 else T * κ a v) else weight p a v)
        * (if New v then 0 else 1) := by
  have h2 : (0 : ℝ) ^ (2 * s + 2) = 0 := zero_pow (by omega)
  unfold hatW
  rw [h2]
  split_ifs <;> simp

variable {ι : V' → V}

/-- At `ε = 0` the pre-activations of the old vertices are those of the old network. -/
theorem pre_psi_zero (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (σ : ℝ → ℝ) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (v : V') :
    G.pre σ (psi New κ T s 0 p) x (ι v) = G'.pre σ (restr ι p) x' v := by
  refine pre_embed hι hadj hinp σ (fun a v => ?_) (fun v => ?_) (fun a ha v => ?_) hx v
  · rw [weight_restr hadj, weight_psi_zero, if_neg ((hold _).mpr ⟨a, rfl⟩ : ¬ New (ι a))]
  · rw [bias_of_not_biased _ (hnb' v), bias_of_not_biased _ (hnb _)]
  · rw [weight_psi_zero, if_pos (by by_contra h; exact ha ((hold a).mp h))]

/-- At `ε = 0` the activations of the old vertices are those of the old network. -/
theorem act_psi_zero (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (σ : ℝ → ℝ) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (v : V') :
    G.act σ (psi New κ T s 0 p) x (ι v) = G'.act σ (restr ι p) x' v := by
  refine act_embed hι hadj hinp σ (fun a v => ?_) (fun v => ?_) (fun a ha v => ?_) hx v
  · rw [weight_restr hadj, weight_psi_zero, if_neg ((hold _).mpr ⟨a, rfl⟩ : ¬ New (ι a))]
  · rw [bias_of_not_biased _ (hnb' v), bias_of_not_biased _ (hnb _)]
  · rw [weight_psi_zero, if_pos (by by_contra h; exact ha ((hold a).mp h))]

/-- At `ε = 0` the pre-activation of any vertex is a combination of the activations of the old
network. For a new neuron this is `u_i = ⟨v_i, a^{ℓ-1}⟩`. -/
theorem pre_psi_zero' (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (σ : ℝ → ℝ) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (v : V) :
    G.pre σ (psi New κ T s 0 p) x v
      = ∑ a', weight p (ι a') v * G'.act σ (restr ι p) x' a' := by
  rw [pre_eq, bias_of_not_biased _ (hnb v), add_zero]
  symm
  refine Fintype.sum_of_injective ι hι _ _ (fun a ha => ?_) (fun a => ?_)
  · rw [weight_psi_zero, if_pos (by by_contra h; exact ha ((hold a).mp h)), zero_mul]
  · rw [weight_psi_zero, if_neg ((hold _).mpr ⟨a, rfl⟩ : ¬ New (ι a)),
      act_psi_zero hι hadj hinp hold hnb hnb' σ p hx]

/-- At `ε = 0` the reduced backward pass on the old vertices is the backward pass of the old
network. -/
theorem bhat_zero_old (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (o' v : V') :
    bhat New κ T s 0 p x (ι o') (ι v)
      = G'.back (fun z => z ^ (s + 2)) (restr ι p) x' o' v := by
  induction v using G'.wf_flip.induction with
  | _ v ih =>
    unfold bhat at ih ⊢
    rw [backW_eq_ite, back_eq_ite]
    by_cases hv : v = o'
    · simp [hv]
    · have hv' : ι v ≠ ι o' := fun h => hv (hι h)
      simp only [hv, hv', ↓reduceIte]
      rw [pre_psi_zero hι hadj hinp hold hnb hnb' _ p hx]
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
          rw [ih t h, hatW_zero, weight_restr hadj]
          simp [hNv, hNt]
        · have h' : ¬ G.adj (ι v) (ι t) := fun h' => h ((hadj v t).mpr h')
          simp [h, h']

/-- At `ε = 0` the reduced backward pass at a new neuron `i` is
`ĝ_i = σ'(u_i) ∑_t T κ_{it} g_t`, with the backward pass `g` of the old network. -/
theorem bhat_zero_new (hι : Function.Injective ι) (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v))
    (hinp : ∀ v, G'.IsInput v ↔ G.IsInput (ι v)) (hold : ∀ v, ¬ New v ↔ v ∈ Set.range ι)
    (hnb : ∀ v, ¬ G.biased v) (hnb' : ∀ v, ¬ G'.biased v) (p : G.Param)
    {x : G.Input → ℝ} {x' : G'.Input → ℝ}
    (hx : ∀ v (hv : G'.IsInput v), x' ⟨v, hv⟩ = x ⟨ι v, (hinp v).mp hv⟩) (o' : V') {v : V}
    (hv : New v) :
    bhat New κ T s 0 p x (ι o') v
      = deriv (fun z : ℝ => z ^ (s + 2)) (G.pre (fun z => z ^ (s + 2)) (psi New κ T s 0 p) x v)
        * ∑ t', (if G.adj v (ι t') then T * κ v (ι t') else 0)
            * G'.back (fun z => z ^ (s + 2)) (restr ι p) x' o' t' := by
  have hold' := bhat_zero_old (κ := κ) (T := T) (s := s) hι hadj hinp hold hnb hnb' p hx o'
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

end Graph

end ConservationLaws
