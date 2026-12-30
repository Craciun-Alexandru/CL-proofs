/-
A hidden unit of a recurrent layer is a unit in the sense of `arch-sec:shared`, whose places are
the times.
Paper: Appendix J (`appendix/j-architectures.tex`), Section `arch-sec:shared` and Lemma
`arch-lem:shared`.

For the recurrent network of `Recurrent/Basic.lean`, whose feedforward part has one hidden layer,
a hidden unit `k` and a horizon `T`, the network with the states `h_{s+1,k}` (`s < T`) of the unit
as free variables `α_s` is `hidFree`: the states of the network in which the state of `k` at the
time `s + 1` is replaced by `α_s` wherever it is used (in `u_{s+2}` and in `y_{s+1}`). The unit
network (`unitNet`) has the places `s < T`, the pre-activations
`u_{s+1,k} = ∑_j W[k, j] h_{s,j} + U[k, :] x_{s+1} + b_k`, which depend on `α_{s'}` with `s' < s`
only, and the outputs `y_{t+1}` (`t < T`). Its directions are
`ζ_in = ζ_k(p, q, 0)` (`p` times the row `k` of `W` and of `U`, and `p b_k + q`) and
`ζ_out = ζ_k(0, 0, r)` (`-r` times the column `k` of `W` and of `V`); the self-weight `W[k, k]`
has entries in both. Their sum is the vector `ζ_k(p, q, r) = ∇Λ_k` of Theorem `thm:recurrent`
(`zeta_add`).

* `isUnit`: the conditions of `SharedUnit.IsUnit` hold;
* `f_eq`: the outputs of the unit network are the outputs `y_{t+1}` of the recurrent network,
  and `pre_act_eq`: its pre-activations are the `u_{s+1,k}`;
* `unitPartial_eq_gPartial`: the total derivative of the abstract lemma is the derivative of the
  perturbed forward pass `SharedRec.gPartial`;
* `inner_zeta_gradient_comp`: the formula `SharedRec.inner_zeta_gradient_comp` of Lemma
  `arch-lem:shared` for the recurrent unit, as a consequence of the abstract lemma
  `SharedUnit.UnitNet.inner_zeta_gradient_comp`.
-/
import ConservationLaws.Appendix.SharedDag
import ConservationLaws.Appendix.SharedRecurrent

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.InstRec

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Recurrent Drift SharedUnit SharedRec

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The network with the states of the unit as free variables -/

variable (G) in
/-- **The states with the free states `α` of the unit `k`**: `h_0 = 0`, `h_{s+1,k} = α_s` for
`s < T`, and `h_{s+1,v} = σ(∑_j W[v, j] h_{s,j} + U[v, :] x_{s+1} + b_v)` otherwise. -/
noncomputable def hidFree (σ : ℝ → ℝ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) (T : ℕ)
    (θ : RParam G) (α : Fin T → ℝ) : ℕ → G.Hidden → ℝ
  | 0 => fun _ => 0
  | s + 1 => fun v => if hv : v = k ∧ s < T then α ⟨s, hv.2⟩ else
      σ (∑ j, θ (Sum.inr (v, j)) * hidFree σ xs k T θ α s j + G.pre σ (eta θ) (xs s) v)

variable (G) in
/-- The pre-activation `u_{s+1,k} = ∑_j W[k, j] h_{s,j} + U[k, :] x_{s+1} + b_k` of the unit,
with the free states. -/
noncomputable def preFree (σ : ℝ → ℝ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) (T : ℕ)
    (θ : RParam G) (α : Fin T → ℝ) (s : ℕ) : ℝ :=
  ∑ j, θ (Sum.inr (k, j)) * hidFree G σ xs k T θ α s j + G.pre σ (eta θ) (xs s) k

variable (G) in
/-- The output `y_{t+1} = V h_{t+1} + c`, with the free states. -/
noncomputable def outFree (σ : ℝ → ℝ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) (T : ℕ)
    (θ : RParam G) (α : Fin T → ℝ) (t : ℕ) (o : G.Output) : ℝ :=
  ∑ v : G.Hidden, Graph.weight (eta θ) v o * hidFree G σ xs k T θ α (t + 1) v
    + Graph.bias (eta θ) o

theorem hidFree_succ_self (σ : ℝ → ℝ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) {T : ℕ}
    (θ : RParam G) (α : Fin T → ℝ) {s : ℕ} (hs : s < T) :
    hidFree G σ xs k T θ α (s + 1) k = α ⟨s, hs⟩ := by
  simp [hidFree, hs]

theorem hidFree_succ_of_ne (σ : ℝ → ℝ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) {T : ℕ}
    (θ : RParam G) (α : Fin T → ℝ) (s : ℕ) {v : G.Hidden} (hv : v ≠ k) :
    hidFree G σ xs k T θ α (s + 1) v
      = σ (∑ j, θ (Sum.inr (v, j)) * hidFree G σ xs k T θ α s j + G.pre σ (eta θ) (xs s) v) := by
  simp [hidFree, hv]

/-- The states at the time `n` see only the free states at the times before `n`. -/
theorem hidFree_congr (σ : ℝ → ℝ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) {T : ℕ}
    (θ : RParam G) {α α' : Fin T → ℝ} (n : ℕ) (h : ∀ s : Fin T, s.val < n → α s = α' s) :
    hidFree G σ xs k T θ α n = hidFree G σ xs k T θ α' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    have ih' := ih fun s hs => h s (by omega)
    by_cases hv : v = k ∧ n < T
    · obtain ⟨rfl, hn⟩ := hv
      rw [hidFree_succ_self σ xs v θ α hn, hidFree_succ_self σ xs v θ α' hn]
      exact h _ (by simp)
    · simp only [hidFree, hv, ↓reduceDIte, ih']

theorem differentiable_hidFree {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ)
    (k : G.Hidden) (T : ℕ) (n : ℕ) (v : G.Hidden) :
    Differentiable ℝ fun z : RParam G × (Fin T → ℝ) => hidFree G σ xs k T z.1 z.2 n v := by
  induction n generalizing v with
  | zero => exact differentiable_const _
  | succ n ih =>
    by_cases hv : v = k ∧ n < T
    · have e : (fun z : RParam G × (Fin T → ℝ) => hidFree G σ xs k T z.1 z.2 (n + 1) v)
          = fun z => z.2 ⟨n, hv.2⟩ := by
        funext z; simp [hidFree, hv]
      rw [e]
      exact (differentiable_apply _).comp differentiable_snd
    · have e : (fun z : RParam G × (Fin T → ℝ) => hidFree G σ xs k T z.1 z.2 (n + 1) v)
          = fun z => σ (∑ j, z.1 (Sum.inr (v, j)) * hidFree G σ xs k T z.1 z.2 n j
              + G.pre σ (eta z.1) (xs n) v) := by
        funext z; simp [hidFree, hv]
      rw [e]
      exact hσ.comp ((Differentiable.fun_sum fun j _ => Differentiable.mul
        (fun z => (differentiableAt_coord (Sum.inr (v, j)) z.1).comp z differentiableAt_fst)
          (ih j)).add ((differentiable_gpre hσ _ _).comp differentiable_fst))

/-! ### Along the directions `ζ_k(p, q, r)` -/

/-- **The free states along `τ ↦ (θ + τ ζ_k(θ), α + τ r α)`**, up to the time `T`: only the
states of the unit move, by `r α`. The weights of the column `k` of `W` move by `-r` times
themselves, and in `∑_j W[v, j] h_{s,j}` the two changes cancel. -/
theorem hasDerivAt_hidFree_line {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (p q r : ℝ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (xs : ℕ → G.Input → ℝ)
    {T : ℕ} (θ : RParam G) (α : Fin T → ℝ) (n : ℕ) (hn : n ≤ T) (v : G.Hidden) :
    HasDerivAt (fun τ : ℝ => hidFree G σ xs k T (θ + τ • zeta p q r k θ) (α + τ • (r • α)) n v)
      (if v = k then r * hidFree G σ xs k T θ α n k else 0) 0 := by
  induction n generalizing v with
  | zero => simpa [hidFree] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ n ih =>
    by_cases hv : v = k
    · subst hv
      have e : (fun τ : ℝ => hidFree G σ xs v T (θ + τ • zeta p q r v θ) (α + τ • (r • α))
          (n + 1) v) = fun τ => α ⟨n, by omega⟩ + τ * (r * α ⟨n, by omega⟩) := by
        funext τ
        rw [hidFree_succ_self σ xs v _ _ (by omega)]
        simp
      rw [e, if_pos rfl, hidFree_succ_self σ xs v θ α (by omega)]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r * α ⟨n, by omega⟩)).const_add
        (α ⟨n, by omega⟩)
    · have e : (fun τ : ℝ => hidFree G σ xs k T (θ + τ • zeta p q r k θ) (α + τ • (r • α))
          (n + 1) v) = σ ∘ fun τ : ℝ => ∑ j, (θ + τ • zeta p q r k θ) (Sum.inr (v, j))
            * hidFree G σ xs k T (θ + τ • zeta p q r k θ) (α + τ • (r • α)) n j
            + G.pre σ (eta (θ + τ • zeta p q r k θ)) (xs n) v := by
        funext τ
        rw [Function.comp_apply, hidFree_succ_of_ne σ xs k _ _ n hv]
      rw [e, if_neg hv]
      have hW : ∀ j, HasDerivAt (fun τ : ℝ => (θ + τ • zeta p q r k θ) (Sum.inr (v, j)))
          (zetaW p r k θ (v, j)) 0 := by
        intro j
        simp only [inr_line]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (zetaW p r k θ (v, j))).const_add
          (θ (Sum.inr (v, j)))
      have hsum := (HasDerivAt.fun_sum (u := univ) fun j _ =>
        (hW j).mul (ih (by omega) j)).add (hasDerivAt_gpre_line p q r hd hG hbias θ (xs n) v)
      have hz : ∀ j, zetaW p r k θ (v, j) = (if v = k then p * θ (Sum.inr (v, j)) else 0)
          + (if j = k then -(r * θ (Sum.inr (v, j))) else 0) := fun j => rfl
      have hinner := hsum.congr_deriv (g' := 0) (by
        simp only [hz, hv, ↓reduceIte, zero_add, zero_smul, add_zero, ite_mul, zero_mul,
          mul_ite, mul_zero, sum_add_distrib, Finset.sum_ite_eq', mem_univ]
        ring)
      exact ((hd _).hasDerivAt.comp (0 : ℝ) hinner).congr_deriv (mul_zero _)

/-- The pre-activation of the unit along `τ ↦ (θ + τ ζ_k(θ), α + τ r α)` moves by `p u + q`. -/
theorem hasDerivAt_preFree_line {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (p q r : ℝ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (xs : ℕ → G.Input → ℝ)
    {T : ℕ} (θ : RParam G) (α : Fin T → ℝ) (s : ℕ) (hs : s ≤ T) :
    HasDerivAt (fun τ : ℝ => preFree G σ xs k T (θ + τ • zeta p q r k θ) (α + τ • (r • α)) s)
      (p * preFree G σ xs k T θ α s + q) 0 := by
  have hW : ∀ j, HasDerivAt (fun τ : ℝ => (θ + τ • zeta p q r k θ) (Sum.inr (k, j)))
      (zetaW p r k θ (k, j)) 0 := by
    intro j
    simp only [inr_line]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (zetaW p r k θ (k, j))).const_add
      (θ (Sum.inr (k, j)))
  have hsum := (HasDerivAt.fun_sum (u := univ) fun j _ =>
    (hW j).mul (hasDerivAt_hidFree_line hd p q r hG hbias xs θ α s hs j)).add
      (hasDerivAt_gpre_line p q r hd hG hbias θ (xs s) k)
  have hz : ∀ j, zetaW p r k θ (k, j) = p * θ (Sum.inr (k, j))
      + (if j = k then -(r * θ (Sum.inr (k, j))) else 0) := fun j => by
    show (if k = k then _ else _) + _ = _
    rw [if_pos rfl]
  refine hsum.congr_deriv ?_
  simp only [hz, ↓reduceIte, zero_smul, add_zero, add_mul, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_add_distrib, Finset.sum_ite_eq', mem_univ, preFree]
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  ring

/-- The outputs along `τ ↦ (θ + τ ζ_k(θ), α + τ r α)` do not move, up to the time `T`. -/
theorem hasDerivAt_outFree_line {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (p q r : ℝ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (xs : ℕ → G.Input → ℝ)
    {T : ℕ} (θ : RParam G) (α : Fin T → ℝ) (t : ℕ) (ht : t < T) (o : G.Output) :
    HasDerivAt (fun τ : ℝ => outFree G σ xs k T (θ + τ • zeta p q r k θ) (α + τ • (r • α)) t o)
      0 0 := by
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
    (hw v).mul (hasDerivAt_hidFree_line hd p q r hG hbias xs θ α (t + 1) ht v)).add hb
  refine hsum.congr_deriv ?_
  have hbz : Graph.bias gz o = 0 := by
    simp only [gz, Graph.bias_zeta, output_ne_hidden o k, ↓reduceIte]
  have hwz : ∀ v : G.Hidden, Graph.weight gz v o
      = if v = k then -(r * Graph.weight (eta θ) v o) else 0 := by
    intro v
    simp only [gz, Graph.weight_zeta, output_ne_hidden o k, ↓reduceIte, zero_add,
      Subtype.ext_iff]
  simp only [hbz, hwz, ite_mul, zero_mul, mul_ite, mul_zero, sum_add_distrib,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, add_zero, zero_smul]
  ring

/-! ### The unit network -/

variable (G) in
/-- **The unit network of the hidden unit `k` of the recurrent layer**, for the input sequence
`xs` and the horizon `T`: the places are the times `s < T`, the pre-activation at `s` is
`u_{s+1,k}`, and the outputs are the `y_{t+1}` with `t < T`, all with the free states. -/
noncomputable def unitNet {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ)
    (k : G.Hidden) (T : ℕ) : UnitNet (RParam G) T (Fin T × G.Output) where
  pre θ α s := preFree G σ xs k T θ α s
  out θ α i := outFree G σ xs k T θ α i.1 i.2
  pre_tri θ α α' s h := by
    simp only [preFree, hidFree_congr σ xs k θ s.val fun s' hs' => h s' hs']
  pre_diff s := by
    simp only [preFree]
    exact (Differentiable.fun_sum fun j _ => Differentiable.mul
      (fun z => (differentiableAt_coord (Sum.inr (k, j)) z.1).comp z differentiableAt_fst)
        (differentiable_hidFree hσ xs k T s j)).add
      ((differentiable_gpre hσ (xs s) k).comp differentiable_fst)
  out_diff i := by
    have hw : ∀ v : G.Hidden, Differentiable ℝ fun z : RParam G × (Fin T → ℝ) =>
        Graph.weight (eta z.1) v i.2 := fun v z =>
      ((Graph.differentiableAt_weight _ _ (eta z.1)).comp z.1 eta.differentiableAt).comp z
        differentiableAt_fst
    have hb : Differentiable ℝ fun z : RParam G × (Fin T → ℝ) => Graph.bias (eta z.1) i.2 :=
      fun z => ((Graph.differentiableAt_bias _ (eta z.1)).comp z.1 eta.differentiableAt).comp z
        differentiableAt_fst
    exact (Differentiable.fun_sum fun v _ => (hw v).mul
      (differentiable_hidFree hσ xs k T (i.1.val + 1) v)).add hb

/-- **A hidden unit of a recurrent layer is a unit** with the places `s < T` and the directions
`ζ_in = ζ_k(p, q, 0)` and `ζ_out = ζ_k(0, 0, r)`. -/
theorem isUnit {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) (hG : HiddenOfInput G)
    {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (xs : ℕ → G.Input → ℝ) (T : ℕ) :
    IsUnit (unitNet G hσ xs k T) p q r (zeta p q 0 k) (zeta 0 0 r k) where
  in_pre θ α s := by
    have h := hasDerivAt_preFree_line hσ p q 0 hG hbias xs θ α s.val s.2.le
    simp only [zero_smul, smul_zero, add_zero] at h
    exact h
  in_out θ α i := by
    have h := hasDerivAt_outFree_line hσ p q 0 hG hbias xs θ α i.1.val i.1.2 i.2
    simp only [zero_smul, smul_zero, add_zero] at h
    exact h
  out_pre θ α s := by
    have h := hasDerivAt_preFree_line (k := k) hσ 0 0 r hG (Or.inr rfl) xs θ α s.val s.2.le
    simp only [zero_mul, add_zero] at h
    exact h
  out_out θ α i := hasDerivAt_outFree_line (k := k) hσ 0 0 r hG (Or.inr rfl) xs θ α i.1.val i.1.2 i.2

/-- `ζ_in + ζ_out = ζ_k(p, q, r)`. -/
theorem zeta_add (p q r : ℝ) (k : G.Hidden) (θ : RParam G) :
    zeta p q 0 k θ + zeta 0 0 r k θ = zeta p q r k θ := by
  have h1 := SharedDag.zeta_add p q r k.1 (eta θ)
  have h2 : zetaW p 0 k θ + zetaW 0 r k θ = zetaW p r k θ := by
    ext ij
    simp only [zetaW, PiLp.add_apply]
    split_ifs <;> ring
  simp only [zeta]
  rw [← h1, ← h2, map_add, map_add]
  abel

/-- `ζ_in + ζ_out = ∇Λ_k`. -/
theorem zeta_add_eq_gradient (p q r : ℝ) (k : G.Hidden) (θ : RParam G) :
    zeta p q 0 k θ + zeta 0 0 r k θ = ∇ (Recurrent.Lambda p q r k) θ := by
  rw [zeta_add, gradient_Lambda]

/-! ### The forward pass of the unit network -/

/-- With the activations `α_s = σ(u_{s+1,k}) + ε d_s` of the perturbed pass of the unit network,
the free states are the states of the perturbed recurrent network `SharedRec.hidAdd`, up to the
time `T`. -/
theorem hidFree_act {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden)
    (T : ℕ) (θ : RParam G) (d : Fin T → ℝ) (ε : ℝ) (n : ℕ) (hn : n ≤ T) :
    hidFree G σ xs k T θ ((unitNet G hσ xs k T).act σ θ (ε • d)) n
      = hidAdd G σ θ xs (fun s v => if hv : v = k ∧ s < T then d ⟨s, hv.2⟩ else 0) ε n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    have ih' := ih (by omega)
    by_cases hv : v = k
    · subst hv
      have hnT : n < T := by omega
      rw [hidFree_succ_self σ xs v θ _ hnT, UnitNet.act_eq]
      show σ (preFree G σ xs v T θ ((unitNet G hσ xs v T).act σ θ (ε • d)) n) + (ε • d) ⟨n, hnT⟩
        = _
      rw [preFree, ih']
      simp only [hidAdd, Pi.smul_apply, smul_eq_mul, and_self, hnT, ↓reduceDIte]
    · rw [hidFree_succ_of_ne σ xs k θ _ n hv]
      simp only [hidAdd, ih', hv, false_and, ↓reduceDIte, mul_zero, add_zero]

theorem act_zero_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden)
    (T : ℕ) (θ : RParam G) (n : ℕ) (hn : n ≤ T) :
    hidFree G σ xs k T θ ((unitNet G hσ xs k T).act σ θ 0) n = hid G σ θ xs n := by
  have h := hidFree_act hσ xs k T θ 0 0 n hn
  rw [smul_zero, hidAdd_zero] at h
  exact h

/-- **The outputs of the unit network are the outputs `y_{t+1}` of the recurrent network.** -/
theorem f_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden)
    (T : ℕ) (θ : RParam G) (i : Fin T × G.Output) :
    (unitNet G hσ xs k T).f σ θ i = out G σ θ xs i.1 i.2 := by
  show outFree G σ xs k T θ _ i.1 i.2 = _
  rw [outFree, act_zero_eq hσ xs k T θ (i.1.val + 1) i.1.2]
  rfl

/-- **The pre-activations of the unit network at its forward pass are the `u_{s+1,k}`.** -/
theorem pre_act_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ) (k : G.Hidden)
    (T : ℕ) (θ : RParam G) (s : Fin T) :
    (unitNet G hσ xs k T).pre θ ((unitNet G hσ xs k T).act σ θ 0) s = preR G σ θ xs s k := by
  show preFree G σ xs k T θ _ s = _
  rw [preFree, act_zero_eq hσ xs k T θ s.val s.2.le]
  rfl

/-- The total derivative of the unit network with respect to the activation at the place `s` is
the total derivative `SharedRec.gPartial` with respect to the state `h_{s+1,k}`. -/
theorem unitPartial_eq_gPartial {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (xs : ℕ → G.Input → ℝ)
    (k : G.Hidden) (T : ℕ) (θ : RParam G) (s : Fin T) (g : (Fin T → G.Output → ℝ) → ℝ) :
    (unitNet G hσ xs k T).unitPartial σ θ s (fun y => g fun t o => y (t, o))
      = SharedRec.gPartial G σ θ xs k s g := by
  have hD : (fun s' v => if hv : v = k ∧ s' < T then (Pi.single s (1 : ℝ) : Fin T → ℝ)
      ⟨s', hv.2⟩ else 0) = unitDir s.val k := by
    funext s' v
    simp only [unitDir]
    by_cases hv : v = k ∧ s' < T
    · simp only [hv, ↓reduceDIte, Pi.single_apply, Fin.ext_iff, and_true]
    · simp only [hv, ↓reduceDIte]
      by_cases hvk : v = k
      · have : ¬ s' = s.val := fun h => hv ⟨hvk, h ▸ s.2⟩
        simp [this]
      · simp [hvk]
  rw [UnitNet.unitPartial, SharedRec.gPartial]
  congr 1
  funext ε
  congr 1
  funext t o
  show outFree G σ xs k T θ _ t o = _
  rw [outFree, hidFree_act hσ xs k T θ _ ε (t.val + 1) t.2, hD]
  rfl

/-! ### Lemma `arch-lem:shared` for the recurrent unit, from the abstract lemma -/

/-- **Lemma `arch-lem:shared` for a hidden unit of a recurrent layer, from the abstract lemma.**
Let the feedforward part have one hidden layer, let `σ` be differentiable, let the hidden unit `k`
be biased or `q = 0`, and let `g` be a function of the outputs `y_1, …, y_T`, differentiable at the
outputs of the network. Then
`⟨ζ_k(θ), ∇_θ g(y_1, …, y_T)⟩ = ∑_{s < T} (∂g/∂h_{s+1,k}) Δ(u_{s+1,k})`, where `∂g/∂h_{s+1,k}` is
the total derivative of `g` with respect to the state of the unit at the time `s + 1` and
`Δ(z) = (p z + q) σ'(z) - r σ(z)`. This is `SharedRec.inner_zeta_gradient_comp`, here deduced from
`SharedUnit.UnitNet.inner_zeta_gradient_comp` for the unit network `unitNet`. -/
theorem inner_zeta_gradient_comp {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) {T : ℕ} {g : (Fin T → G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun t o => out G σ θ xs t o) :
    ⟪zeta p q r k θ, ∇ (fun θ' : RParam G => g fun t o => out G σ θ' xs t o) θ⟫
      = ∑ s ∈ range T, SharedRec.gPartial G σ θ xs k s g * defect σ p q r (preR G σ θ xs s k) := by
  set N := unitNet G hσ xs k T
  set g' : (Fin T × G.Output → ℝ) → ℝ := fun y => g fun t o => y (t, o)
  have hf : ∀ θ', (fun i => N.f σ θ' i) = fun i : Fin T × G.Output => out G σ θ' xs i.1 i.2 :=
    fun θ' => funext fun i => f_eq hσ xs k T θ' i
  have hC : DifferentiableAt ℝ (fun y : Fin T × G.Output → ℝ => fun t o => y (t, o))
      (fun i => N.f σ θ i) :=
    differentiableAt_pi.2 fun t => differentiableAt_pi.2 fun o => differentiableAt_apply _ _
  have hg' : DifferentiableAt ℝ g' fun i => N.f σ θ i := by
    refine DifferentiableAt.comp _ ?_ hC
    rw [hf]
    exact hg
  have h := N.inner_zeta_gradient_comp σ hσ (isUnit hσ p q r hG hbias xs T) θ hg'
  have e : (fun θ' => g' fun i => N.f σ θ' i) = fun θ' : RParam G =>
      g fun t o => out G σ θ' xs t o := by
    funext θ'; simp only [g', hf]
  rw [e, zeta_add] at h
  rw [h, Finset.sum_range (fun s => SharedRec.gPartial G σ θ xs k s g * defect σ p q r (preR G σ θ xs s k))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pre_act_eq hσ xs k T θ s, unitPartial_eq_gPartial hσ xs k T θ s g]

end ConservationLaws.Appendix.InstRec
