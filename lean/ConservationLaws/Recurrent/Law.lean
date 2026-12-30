/-
The laws `Λ_k` of a recurrent network: Theorem `thm:recurrent`, step (i) of the proof, and the
independence of the `Λ_k`.

Along `ζ_k = ∇Λ_k` the pre-activations and the states move by
`δu_t = (p u_{t,k} + q) e_k` and `δh_t = r h_{t,k} e_k` (induction on `t`), so that
`δy_t = 0` for every `t`. As in `NeuronLawDAG.lean` this is proved with derivatives along the
line `τ ↦ θ + τ ζ_k(θ)` and not with the flow of `ζ_k`.
-/
import ConservationLaws.Recurrent.Basic

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Recurrent

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### `∇Λ_k = ζ_k` -/

theorem inner_zetaW (p r : ℝ) (k : G.Hidden) (θ ξ : RParam G) :
    ⟪zetaW p r k θ, wpart ξ⟫ = ∑ j, p * θ (Sum.inr (k, j)) * ξ (Sum.inr (k, j))
      - ∑ j, r * θ (Sum.inr (j, k)) * ξ (Sum.inr (j, k)) := by
  simp only [PiLp.inner_apply, zetaW, wpart_apply, RCLike.inner_apply, conj_trivial,
    Fintype.sum_prod_type]
  have h : ∀ i j : G.Hidden, ξ (Sum.inr (i, j)) * ((if i = k then p * θ (Sum.inr (i, j)) else 0)
      + if j = k then -(r * θ (Sum.inr (i, j))) else 0)
      = (if i = k then p * θ (Sum.inr (i, j)) * ξ (Sum.inr (i, j)) else 0)
        + (if j = k then -(r * θ (Sum.inr (i, j)) * ξ (Sum.inr (i, j))) else 0) := by
    intro i j; split_ifs <;> ring
  simp only [h, sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib]
  rw [Fintype.sum_eq_single k (fun x hx => by simp [hx])]
  simp only [↓reduceIte]
  ring

open ContinuousLinearMap in
/-- **`∇Λ_k = ζ_k`.** -/
theorem hasGradientAt_Lambda (p q r : ℝ) (k : G.Hidden) (θ : RParam G) :
    HasGradientAt (Lambda p q r k) (zeta p q r k θ) θ := by
  have h1 : HasFDerivAt (fun θ : RParam G => Graph.Lambda p q r k.1 (eta θ))
      ((InnerProductSpace.toDual ℝ G.Param (Graph.zeta p q r k.1 (eta θ))).comp eta) θ :=
    (hasGradientAt_iff_hasFDerivAt.mp (Graph.hasGradientAt_Lambda p q r k.1 (eta θ))).comp θ
      eta.hasFDerivAt
  have hs : ∀ f : G.Hidden → G.Hidden × G.Hidden, HasFDerivAt
      (fun θ : RParam G => ∑ j, θ (Sum.inr (f j)) ^ 2)
      (∑ j, (2 * θ (Sum.inr (f j))) • (EuclideanSpace.proj (Sum.inr (f j) :
        G.Index ⊕ (G.Hidden × G.Hidden)) : RParam G →L[ℝ] ℝ)) θ := by
    intro f
    refine (HasFDerivAt.fun_sum (u := univ) fun j _ =>
      ((hasFDerivAt_coord (Sum.inr (f j)) θ).pow 2)).congr_fderiv ?_
    ext ξ
    simp
  have h := (h1.add ((hs fun j => (k, j)).const_mul (p / 2))).sub
    ((hs fun j => (j, k)).const_mul (r / 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  ext ξ
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, sum_apply, PiLp.proj_apply,
    comp_apply, InnerProductSpace.toDual_apply_apply, zeta, inner_add_left, inner_embEta,
    inner_embW, inner_zetaW, mul_sum]
  have e1 : ∑ j, p / 2 * (2 * θ (Sum.inr (k, j)) * ξ (Sum.inr (k, j)))
      = ∑ j, p * θ (Sum.inr (k, j)) * ξ (Sum.inr (k, j)) := sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, r / 2 * (2 * θ (Sum.inr (j, k)) * ξ (Sum.inr (j, k)))
      = ∑ j, r * θ (Sum.inr (j, k)) * ξ (Sum.inr (j, k)) := sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  ring

theorem gradient_Lambda (p q r : ℝ) (k : G.Hidden) (θ : RParam G) :
    ∇ (Lambda p q r k) θ = zeta p q r k θ :=
  (hasGradientAt_Lambda p q r k θ).gradient

theorem contDiff_Lambda (p q r : ℝ) (k : G.Hidden) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Lambda (G := G) p q r k) := by
  have hcoord : ∀ i, ContDiff ℝ n (fun θ : RParam G => θ i) := fun i => by
    simpa using (EuclideanSpace.proj i : RParam G →L[ℝ] ℝ).contDiff (n := n)
  have hc : ∀ f : G.Hidden → G.Hidden × G.Hidden,
      ContDiff ℝ n (fun θ : RParam G => ∑ j, θ (Sum.inr (f j)) ^ 2) := fun f =>
    ContDiff.sum fun j _ => (hcoord _).pow 2
  have h0 : ContDiff ℝ n (fun θ : RParam G => Graph.Lambda p q r k.1 (eta θ)) :=
    (Graph.contDiff_Lambda p q r k.1).comp (eta : RParam G →L[ℝ] G.Param).contDiff
  exact (h0.add (contDiff_const.mul (hc fun j => (k, j)))).sub
    (contDiff_const.mul (hc fun j => (j, k)))

/-! ### Regularity of the forward pass -/

theorem differentiable_gpre {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : G.Input → ℝ) (v : V) :
    Differentiable ℝ fun θ : RParam G => G.pre σ (eta θ) x v := fun θ =>
  (Graph.differentiableAt_pre (K := ∅) (fun z _ => hσ z)
    (x := x) (θ := eta θ) (by simp [Graph.admissible]) v).comp θ eta.differentiableAt

theorem differentiable_hid {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ)
    (t : ℕ) (v : G.Hidden) : Differentiable ℝ fun θ : RParam G => hid G σ θ xs t v := by
  induction t generalizing v with
  | zero => exact differentiable_const _
  | succ t ih =>
    show Differentiable ℝ fun θ : RParam G =>
      σ (∑ j, θ (Sum.inr (v, j)) * hid G σ θ xs t j + G.pre σ (eta θ) (xs t) v)
    exact hσ.comp ((Differentiable.fun_sum fun j _ =>
      Differentiable.mul (fun θ => differentiableAt_coord (Sum.inr (v, j)) θ) (ih j)).add (differentiable_gpre hσ _ _))

theorem differentiable_preR {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ)
    (t : ℕ) (v : G.Hidden) : Differentiable ℝ fun θ : RParam G => preR G σ θ xs t v :=
  (Differentiable.fun_sum fun j _ => Differentiable.mul
    (fun θ => differentiableAt_coord (Sum.inr (v, j)) θ) (differentiable_hid hσ xs t j)).add (differentiable_gpre hσ _ _)

theorem differentiable_out {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ)
    (t : ℕ) (o : G.Output) : Differentiable ℝ fun θ : RParam G => out G σ θ xs t o := by
  have hw : ∀ a v : V, Differentiable ℝ fun θ : RParam G => Graph.weight (eta θ) a v :=
    fun a v θ => (Graph.differentiableAt_weight a v (eta θ)).comp θ eta.differentiableAt
  have hb : ∀ v : V, Differentiable ℝ fun θ : RParam G => Graph.bias (eta θ) v :=
    fun v θ => (Graph.differentiableAt_bias v (eta θ)).comp θ eta.differentiableAt
  exact (Differentiable.fun_sum fun v _ => (hw _ _).mul (differentiable_hid hσ xs _ v)).add
    (hb _)

/-! ### Step (i): the derivatives along `ζ_k` -/

theorem eta_line (p q r : ℝ) (k : G.Hidden) (θ : RParam G) (τ : ℝ) :
    eta (θ + τ • zeta p q r k θ) = eta θ + τ • Graph.zeta p q r k.1 (eta θ) := by
  simp [zeta]

theorem inr_line (p q r : ℝ) (k : G.Hidden) (θ : RParam G) (τ : ℝ) (i : G.Hidden × G.Hidden) :
    (θ + τ • zeta p q r k θ) (Sum.inr i) = θ (Sum.inr i) + τ * zetaW p r k θ i := by
  simp [zeta]

/-- The pre-activation `u_{t+1} = W h_t + U x_{t+1} + b` along `τ ↦ θ + τ ζ_k(θ)`, given the
derivative `r h_{t,k} e_k` of the state `h_t`. -/
theorem hasDerivAt_preR_line {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (t : ℕ)
    (hh : ∀ v, HasDerivAt (fun τ : ℝ => hid G σ (θ + τ • zeta p q r k θ) xs t v)
      (if v = k then r * hid G σ θ xs t k else 0) 0) (v : G.Hidden) :
    HasDerivAt (fun τ : ℝ => preR G σ (θ + τ • zeta p q r k θ) xs t v)
      (if v = k then p * preR G σ θ xs t k + q else 0) 0 := by
  have hpre := Graph.hasDerivAt_pre_line hσ (K := ∅) (fun z _ => hd z) k.2.1 hbias
    (θ := eta θ) (x := xs t) (by simp [Graph.admissible]) (v : V)
  have hpre' : HasDerivAt (fun τ : ℝ => G.pre σ (eta (θ + τ • zeta p q r k θ)) (xs t) v)
      (if (v : V) = k.1 then p * G.pre σ (eta θ) (xs t) k.1 + q else 0) 0 := by
    simpa only [eta_line] using hpre
  have hW : ∀ j, HasDerivAt (fun τ : ℝ => (θ + τ • zeta p q r k θ) (Sum.inr (v, j)))
      (zetaW p r k θ (v, j)) 0 := by
    intro j
    simp only [inr_line]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (zetaW p r k θ (v, j))).const_add
      (θ (Sum.inr (v, j)))
  have hsum := (HasDerivAt.fun_sum (u := univ) fun j _ => (hW j).mul (hh j)).add hpre'
  refine hsum.congr_deriv ?_
  have hz : ∀ j, zetaW p r k θ (v, j) = (if v = k then p * θ (Sum.inr (v, j)) else 0)
      + (if j = k then -(r * θ (Sum.inr (v, j))) else 0) := fun j => rfl
  simp only [hz, add_mul, sum_add_distrib, Subtype.ext_iff.symm, zero_smul, add_zero]
  have h1 : ∑ j : G.Hidden, (if j = k then -(r * θ (Sum.inr (v, j))) else 0) * hid G σ θ xs t j
      + ∑ j : G.Hidden, θ (Sum.inr (v, j)) * (if j = k then r * hid G σ θ xs t k else 0) = 0 := by
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  by_cases hvk : v = k
  · subst hvk
    simp only [↓reduceIte, preR]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte] at h1 ⊢
    have hs : ∑ x : G.Hidden, p * θ (Sum.inr (v, x)) * hid G σ θ xs t x
        = p * ∑ x : G.Hidden, θ (Sum.inr (v, x)) * hid G σ θ xs t x := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    linear_combination h1 + hs
  · simp only [hvk, ↓reduceIte, zero_mul, sum_const_zero, zero_add, add_zero]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte] at h1 ⊢
    linear_combination h1

/-- **Step (i) of the proof of Theorem `thm:recurrent`.** Along the line `τ ↦ θ + τ ζ_k(θ)`
the state `h_t` has the derivative `r h_{t,k} e_k` at `τ = 0`. -/
theorem hasDerivAt_hid_line {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (t : ℕ) (v : G.Hidden) :
    HasDerivAt (fun τ : ℝ => hid G σ (θ + τ • zeta p q r k θ) xs t v)
      (if v = k then r * hid G σ θ xs t k else 0) 0 := by
  induction t generalizing v with
  | zero =>
    simp only [hid_zero, mul_zero, ite_self]
    exact hasDerivAt_const _ _
  | succ t ih =>
    have hu := hasDerivAt_preR_line hσ hd hbias θ xs t ih v
    have h2 := (hd (preR G σ θ xs t v)).hasDerivAt.comp_of_eq (0 : ℝ) hu (by simp)
    refine h2.congr_deriv ?_
    by_cases hvk : v = k
    · subst hvk
      simp only [↓reduceIte, hid_succ]
      have := hσ.eqn (preR G σ θ xs t v) (hd _)
      linear_combination this
    · simp [hvk]

/-- **Step (i), the outputs**: `y_{t+1}` has the derivative `0` along `τ ↦ θ + τ ζ_k(θ)`. -/
theorem hasDerivAt_out_line {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (t : ℕ) (o : G.Output) :
    HasDerivAt (fun τ : ℝ => out G σ (θ + τ • zeta p q r k θ) xs t o) 0 0 := by
  have hne : ∀ v : G.Hidden, (o : V) ≠ v.1 := by
    intro v h
    obtain ⟨t', ht'⟩ := v.2.2
    exact o.2.2 t' (h ▸ ht')
  set gz := Graph.zeta p q r k.1 (eta θ)
  have hw : ∀ v : G.Hidden, HasDerivAt
      (fun τ : ℝ => Graph.weight (eta (θ + τ • zeta p q r k θ)) v o)
      (Graph.weight gz v o) 0 := by
    intro v
    simp only [eta_line, Graph.weight_add, Graph.weight_smul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Graph.weight gz v o)).const_add
      (Graph.weight (eta θ) v o)
  have hb : HasDerivAt (fun τ : ℝ => Graph.bias (eta (θ + τ • zeta p q r k θ)) o)
      (Graph.bias gz o) 0 := by
    simp only [eta_line, Graph.bias_add, Graph.bias_smul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Graph.bias gz o)).const_add
      (Graph.bias (eta θ) o)
  have hsum := (HasDerivAt.fun_sum (u := univ) fun v _ =>
    (hw v).mul (hasDerivAt_hid_line hσ hd hbias θ xs (t + 1) v)).add hb
  refine hsum.congr_deriv ?_
  have hbz : Graph.bias gz o = 0 := by
    simp only [gz, Graph.bias_zeta, hne k, ↓reduceIte]
  have hwz : ∀ v : G.Hidden, Graph.weight gz v o
      = if v = k then -(r * Graph.weight (eta θ) v o) else 0 := by
    intro v
    simp only [gz, Graph.weight_zeta, hne k, ↓reduceIte, zero_add, Subtype.ext_iff]
  simp only [hbz, hwz, ite_mul, zero_mul, mul_ite, mul_zero, sum_add_distrib,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, add_zero, zero_smul]
  ring

/-- **Step (i): `⟨ζ_k(θ), ∇_θ y^o_t⟩ = 0`** for every time, every input sequence and every
output. -/
theorem inner_zeta_field {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (x : ℕ × (ℕ → G.Input → ℝ)) (o : G.Output) :
    ⟪zeta p q r k θ, (family G σ).field θ x o⟫ = 0 :=
  inner_gradient_eq_of_hasDerivAt_line (differentiable_out hd x.2 x.1 o θ)
    (hasDerivAt_out_line hσ hd hbias θ x.2 x.1 o)

/-- **Theorem `thm:recurrent`, the laws.** If `σ` is differentiable and has property (H) with
`(p, q, r)`, and the hidden neuron `k` is biased or `q = 0`, then
`Λ_k = p/2 (‖W[k,:]‖² + ‖U[k,:]‖² + b_k²) + q b_k - r/2 (‖W[:,k]‖² + ‖V[:,k]‖²)` is a
conservation law of the recurrent network on the whole parameter space: for every time `t`,
every input sequence and every output. -/
theorem isLaw_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) :
    (family G σ).IsLaw Set.univ (Lambda p q r k) where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_Lambda p q r k).contDiffOn
  orth := fun θ _ x _ o => by
    rw [gradient_Lambda]
    exact inner_zeta_field hσ hd hbias θ x o

/-- **Theorem `thm:recurrent`, independence.** If `r ≠ 0` and no column `V[:,k]` vanishes, the
vectors `ζ_k(θ) = ∇Λ_k(θ)` are linearly independent. -/
theorem linearIndependent_zeta (p q : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : RParam G)
    (hV : ∀ k : G.Hidden, ∃ o : G.Output, Graph.weight (eta θ) k o ≠ 0) :
    LinearIndependent ℝ fun k : G.Hidden => zeta p q r k θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  obtain ⟨o, ho⟩ := hV k
  have hne : ∀ v : G.Hidden, (o : V) ≠ v.1 := by
    intro v h
    obtain ⟨t', ht'⟩ := v.2.2
    exact o.2.2 t' (h ▸ ht')
  have h := congrArg (fun ξ : RParam G => Graph.weight (eta ξ) k o) hg
  simp only [map_sum, map_smul, Graph.weight_sum, Graph.weight_smul, zeta, map_add,
    eta_embEta, eta_embW, add_zero, Graph.weight_zeta, hne, ↓reduceIte, zero_add,
    map_zero, Graph.weight_zero] at h
  simp only [mul_ite, mul_zero, Subtype.ext_iff.symm, Finset.sum_ite_eq, mem_univ,
    ↓reduceIte] at h
  have : g k * r * Graph.weight (eta θ) k o = 0 := by linear_combination -h
  simpa [hr, ho] using this

/-- `Λ_1, …, Λ_m` have linearly independent gradients where no column `V[:,k]` vanishes. -/
theorem linearIndependent_gradient_Lambda (p q : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : RParam G)
    (hV : ∀ k : G.Hidden, ∃ o : G.Output, Graph.weight (eta θ) k o ≠ 0) :
    LinearIndependent ℝ fun k : G.Hidden => ∇ (Lambda p q r k) θ := by
  simp only [gradient_Lambda]
  exact linearIndependent_zeta p q hr θ hV

end Recurrent

end ConservationLaws
