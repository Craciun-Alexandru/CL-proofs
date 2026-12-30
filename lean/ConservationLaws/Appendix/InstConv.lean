/-
A hidden channel of a convolutional network is a unit in the sense of `arch-sec:shared`, whose
places are the positions of the channel.
Paper: Appendix J (`appendix/j-architectures.tex`), Section `arch-sec:shared` and Lemma
`arch-lem:shared`.

For the convolutional network of `Conv/Model.lean`, a channel `c` of the hidden level `m + 1`
(`m < L`) and an input `x`, the network with the activations `a_{m,c}(s)` of the channel as free
variables is `actFree`: the activations of the network in which the activation of the channel `c`
of level `m + 1` at the position `s` is replaced by a free variable wherever it is used. The
places of the unit are the positions `s` of level `m + 1`, numbered by `Fintype.equivFin`. The
unit network (`unitNet`) has the pre-activations `u_{m,c}(s)`, which do not depend on the free
variables, and the outputs `u^{L+1}`. Its directions are `ζ_in = ζ_{m,c}(p, q, 0)` (`p` times the
incoming kernel `K_m[c, :, :]`, and `p b^{m+1}_c + q`) and `ζ_out = ζ_{m,c}(0, 0, r)` (`-r` times
the outgoing kernel `K_{m+1}[:, c, :]`); their sum is the vector `ζ_{m,c} = ∇Λ_{m,c}` of
Proposition `prop:shared` (`zeta_add`, `zeta_add_eq_gradient`).

* `isUnit`: the conditions of `SharedUnit.IsUnit` hold;
* `f_eq`: the outputs of the unit network are those of the convolutional network (its
  pre-activations are the `u_{m,c}(s)` by definition);
* `unitPartial_eq`: the total derivative of the abstract lemma is the derivative of the perturbed
  forward pass `Drift.ConvNet.preAdd` with the unit perturbation at one position;
* `inner_zeta_gradient_comp`: Lemma `arch-lem:shared` for the channel and a function of the
  outputs, from the abstract lemma `SharedUnit.UnitNet.inner_zeta_gradient_comp`;
* `inner_zeta_field_eq`: the formula `Drift.ConvNet.inner_zeta_field_eq`, for a differentiable
  activation, as a consequence of the abstract lemma.
-/
import ConservationLaws.Appendix.SharedUnit
import ConservationLaws.Drift.Conv

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.InstConv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Conv Conv.Arch SharedUnit

variable {N : Arch} {wb : Prop}

/-! ### The network with the activations of the channel as free variables -/

/-- The free variable at the position `s` of level `k`: `α` at the position of level `m + 1`
which is numbered `e(s)`, and `0` at the other levels. -/
noncomputable def posVal (m : ℕ) {n : ℕ} (e : N.S (m + 1) ≃ Fin n) (α : Fin n → ℝ) (k : ℕ)
    (s : N.S k) : ℝ :=
  if h : k = m + 1 then α (e (cast (congrArg N.S h) s)) else 0

theorem posVal_self (m : ℕ) {n : ℕ} (e : N.S (m + 1) ≃ Fin n) (α : Fin n → ℝ)
    (s : N.S (m + 1)) : posVal m e α (m + 1) s = α (e s) := by
  simp [posVal]

/-- **The activations with the free activations `α` of the channel `c` of level `m + 1`**:
`a^0 = x`, `a^{m+1}_c(s) = α_{e(s)}`, and `a^{k+1}_d(s) = σ(u^{k+1}_d(s))` otherwise. -/
noncomputable def actFree (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) (m : ℕ)
    (c : Fin (N.C (m + 1))) {n : ℕ} (e : N.S (m + 1) ≃ Fin n) (α : Fin n → ℝ) :
    (k : ℕ) → Fin (N.C k) → N.S k → ℝ
  | 0 => x
  | k + 1 => fun d s => if k = m ∧ d.1 = c.1 then posVal m e α (k + 1) s
      else σ (layer θ k (actFree σ θ x m c e α k) d s)

section

variable {σ : ℝ → ℝ} {x : N.Input} {m : ℕ} {c : Fin (N.C (m + 1))} {n : ℕ}
  {e : N.S (m + 1) ≃ Fin n}

/-- Up to the level `m` the free activations are the activations. -/
theorem actFree_of_le (θ : N.Param wb) (α : Fin n → ℝ) (k : ℕ) (hk : k ≤ m) :
    actFree σ θ x m c e α k = act σ θ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext d s
    have hP : ¬ (k = m ∧ d.1 = c.1) := fun h => by omega
    simp only [actFree, hP, ↓reduceIte, ih (by omega)]
    rfl

/-- The pre-activations of the channel are computed from the free activations of level `m`. -/
theorem pre_eq_layer (θ : N.Param wb) (α : Fin n → ℝ) :
    pre σ θ x m = layer θ m (actFree σ θ x m c e α m) := by
  rw [actFree_of_le θ α m le_rfl]; rfl

theorem differentiable_actFree (hσ : Differentiable ℝ σ) (k : ℕ) (d : Fin (N.C k)) (s : N.S k) :
    Differentiable ℝ fun z : N.Param wb × (Fin n → ℝ) => actFree σ z.1 x m c e z.2 k d s := by
  induction k with
  | zero => exact differentiable_const _
  | succ k ih =>
    by_cases hP : k = m ∧ d.1 = c.1
    · have h : (fun z : N.Param wb × (Fin n → ℝ) => actFree σ z.1 x m c e z.2 (k + 1) d s)
          = fun z => posVal m e z.2 (k + 1) s := by
        funext z; simp [actFree, hP]
      rw [h]
      by_cases hk : k + 1 = m + 1
      · simp only [posVal, hk, ↓reduceDIte]
        exact (differentiable_apply _).comp differentiable_snd
      · simp only [posVal, hk, ↓reduceDIte]
        exact differentiable_const _
    · have h : (fun z : N.Param wb × (Fin n → ℝ) => actFree σ z.1 x m c e z.2 (k + 1) d s)
          = fun z => σ (layer z.1 k (actFree σ z.1 x m c e z.2 k) d s) := by
        funext z; simp [actFree, hP]
      rw [h]
      intro z
      refine (hσ _).comp z (DifferentiableAt.add (DifferentiableAt.fun_sum fun d' _ =>
        DifferentiableAt.fun_sum fun τ _ => DifferentiableAt.mul ?_ ?_) ?_)
      · exact (differentiableAt_kern k d d' τ z.1).comp z differentiableAt_fst
      · exact LinearMap.differentiableAt_comp_apply (N.A k d') (fun s' => ih d' s' z) (s, τ)
      · exact (differentiableAt_bias k d z.1).comp z differentiableAt_fst

/-! ### Along the directions `ζ_{m,c}(p, q, r)` -/

/-- **The free activations along `t ↦ (θ + t ζ_{m,c}(θ), α + t r α)`**: only the free
activations of the channel move, by `r α`. -/
theorem hasDerivAt_actFree_line (hσ : Differentiable ℝ σ) (p q r : ℝ) (hm : m < N.L)
    (hbias : wb ∨ q = 0) (θ : N.Param wb) (α : Fin n → ℝ) (k : ℕ) (d : Fin (N.C k))
    (s : N.S k) :
    HasDerivAt (fun t : ℝ => actFree σ (θ + t • zeta p q r m c θ) x m c e (α + t • (r • α)) k d s)
      (if k = m + 1 ∧ d.1 = c.1 then r * actFree σ θ x m c e α k d s else 0) 0 := by
  induction k with
  | zero =>
    have hk : ¬ (0 = m + 1 ∧ d.1 = c.1) := fun h => by omega
    simp only [hk, ↓reduceIte]
    exact hasDerivAt_const _ _
  | succ k ih =>
    by_cases hP : k = m ∧ d.1 = c.1
    · obtain ⟨rfl, hd⟩ := hP
      have e1 : (fun t : ℝ => actFree σ (θ + t • zeta p q r k c θ) x k c e (α + t • (r • α))
          (k + 1) d s) = fun t => α (e (cast rfl s)) + t * (r * α (e (cast rfl s))) := by
        funext t; simp [actFree, hd, posVal]
      have e2 : actFree σ θ x k c e α (k + 1) d s = α (e (cast rfl s)) := by
        simp [actFree, hd, posVal]
      rw [e1, e2, if_pos ⟨rfl, hd⟩]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r * α (e (cast rfl s)))).const_add
        (α (e (cast rfl s)))
    · have hP' : ¬ (k + 1 = m + 1 ∧ d.1 = c.1) := fun h => hP ⟨by omega, h.2⟩
      have e1 : (fun t : ℝ => actFree σ (θ + t • zeta p q r m c θ) x m c e (α + t • (r • α))
          (k + 1) d s) = σ ∘ fun t : ℝ => layer (θ + t • zeta p q r m c θ) k
            (actFree σ (θ + t • zeta p q r m c θ) x m c e (α + t • (r • α)) k) d s := by
        funext t; simp [actFree, hP]
      rw [e1, if_neg hP']
      have hl := hasDerivAt_layer_line p q r (by omega : m < N.L + 1) c hbias θ k
        (F := fun t : ℝ => actFree σ (θ + t • zeta p q r m c θ) x m c e (α + t • (r • α)) k)
        (a := actFree σ θ x m c e α k) (by simp) (fun d' s' => ih d' s') d s
      rw [if_neg hP] at hl
      exact ((hσ _).hasDerivAt.comp (0 : ℝ) hl).congr_deriv (mul_zero _)

/-- The pre-activations of the channel along `t ↦ θ + t ζ_{m,c}(θ)` move by `p u + q`. -/
theorem hasDerivAt_pre_line' (hσ : Differentiable ℝ σ) (p q r : ℝ) (hm : m < N.L)
    (hbias : wb ∨ q = 0) (θ : N.Param wb) (s : N.S (m + 1)) :
    HasDerivAt (fun t : ℝ => pre σ (θ + t • zeta p q r m c θ) x m c s)
      (p * pre σ θ x m c s + q) 0 := by
  have e1 : (fun t : ℝ => pre σ (θ + t • zeta p q r m c θ) x m c s)
      = fun t : ℝ => layer (θ + t • zeta p q r m c θ) m (actFree σ (θ + t • zeta p q r m c θ) x
          m c (Fintype.equivFin (N.S (m + 1))) ((0 : Fin (Fintype.card (N.S (m + 1))) → ℝ)
          + t • (r • (0 : Fin (Fintype.card (N.S (m + 1))) → ℝ))) m) c s := by
    funext t; rw [pre_eq_layer]
  have hl := hasDerivAt_layer_line p q r (by omega : m < N.L + 1) c hbias θ m
    (F := fun t : ℝ => actFree σ (θ + t • zeta p q r m c θ) x m c (Fintype.equivFin (N.S (m + 1)))
      ((0 : Fin (Fintype.card (N.S (m + 1))) → ℝ)
        + t • (r • (0 : Fin (Fintype.card (N.S (m + 1))) → ℝ))) m)
    (a := actFree σ θ x m c (Fintype.equivFin (N.S (m + 1))) 0 m) (by simp)
    (fun d' s' => hasDerivAt_actFree_line hσ p q r hm hbias θ 0 m d' s') c s
  rw [e1, pre_eq_layer (e := Fintype.equivFin (N.S (m + 1))) θ 0]
  simpa using hl

/-- The outputs along `t ↦ (θ + t ζ_{m,c}(θ), α + t r α)` do not move. -/
theorem hasDerivAt_out_line (hσ : Differentiable ℝ σ) (p q r : ℝ) (hm : m < N.L)
    (hbias : wb ∨ q = 0) (θ : N.Param wb) (α : Fin n → ℝ) (o : N.Output) :
    HasDerivAt (fun t : ℝ => layer (θ + t • zeta p q r m c θ) N.L
      (actFree σ (θ + t • zeta p q r m c θ) x m c e (α + t • (r • α)) N.L) o.1 o.2) 0 0 := by
  have hl := hasDerivAt_layer_line p q r (by omega : m < N.L + 1) c hbias θ N.L
    (F := fun t : ℝ => actFree σ (θ + t • zeta p q r m c θ) x m c e (α + t • (r • α)) N.L)
    (a := actFree σ θ x m c e α N.L) (by simp)
    (fun d' s' => hasDerivAt_actFree_line hσ p q r hm hbias θ α N.L d' s') o.1 o.2
  have hne : ¬ (N.L = m ∧ o.1.1 = c.1) := fun h => by omega
  rwa [if_neg hne] at hl

end

/-! ### The unit network -/

variable (N wb) in
/-- **The unit network of the channel `c` of the hidden level `m + 1`** at the input `x`: the
places are the positions of level `m + 1`, numbered by `Fintype.equivFin`; the pre-activation at
a place is `u_{m,c}(s)`, and the outputs are the `u^{L+1}` of the network with the free
activations. -/
noncomputable def unitNet {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : N.Input) {m : ℕ}
    (hm : m < N.L) (c : Fin (N.C (m + 1))) :
    UnitNet (N.Param wb) (Fintype.card (N.S (m + 1))) N.Output where
  pre θ _ i := pre σ θ x m c ((Fintype.equivFin (N.S (m + 1))).symm i)
  out θ α o := layer θ N.L (actFree σ θ x m c (Fintype.equivFin (N.S (m + 1))) α N.L) o.1 o.2
  pre_tri _ _ _ _ _ := rfl
  pre_diff i := fun z => (differentiableAt_pre (K := ∅) (fun w _ => hσ w)
    (θ := z.1) (x := x) (by simp [admissible]) m hm.le c _).comp z differentiableAt_fst
  out_diff o := by
    intro z
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun d' _ =>
      DifferentiableAt.fun_sum fun τ _ => DifferentiableAt.mul ?_ ?_) ?_
    · exact (differentiableAt_kern N.L o.1 d' τ z.1).comp z differentiableAt_fst
    · exact LinearMap.differentiableAt_comp_apply (N.A N.L d')
        (fun s' => differentiable_actFree hσ N.L d' s' z) (o.2, τ)
    · exact (differentiableAt_bias N.L o.1 z.1).comp z differentiableAt_fst

/-- **A hidden channel of a convolutional network is a unit**, with the positions as places and
the directions `ζ_in = ζ_{m,c}(p, q, 0)` and `ζ_out = ζ_{m,c}(0, 0, r)`. -/
theorem isUnit {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) (x : N.Input) {m : ℕ}
    (hm : m < N.L) (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) :
    IsUnit (unitNet N wb hσ x hm c) p q r (zeta p q 0 m c) (zeta 0 0 r m c) where
  in_pre θ _ i := hasDerivAt_pre_line' (x := x) (c := c) hσ p q 0 hm hbias θ
    ((Fintype.equivFin (N.S (m + 1))).symm i)
  in_out θ α o := by
    have h := hasDerivAt_out_line (e := Fintype.equivFin (N.S (m + 1))) (x := x) (c := c) hσ p q 0 hm
      hbias θ α o
    simp only [zero_smul, smul_zero, add_zero] at h
    exact h
  out_pre θ _ i := by
    have h := hasDerivAt_pre_line' (x := x) (c := c) hσ 0 0 r hm
      (Or.inr rfl) θ ((Fintype.equivFin (N.S (m + 1))).symm i)
    simp only [zero_mul, add_zero] at h
    exact h
  out_out θ α o := hasDerivAt_out_line (c := c) hσ 0 0 r hm (Or.inr rfl) θ α o

/-- `ζ_in + ζ_out = ζ_{m,c}(p, q, r)`. -/
theorem zeta_add (p q r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) (θ : N.Param wb) :
    zeta p q 0 m c θ + zeta 0 0 r m c θ = zeta p q r m c θ := by
  ext i
  rcases i with ⟨l, d, d', τ⟩ | ⟨⟨l, d⟩, h⟩
  · simp only [zeta, PiLp.add_apply, WithLp.ofLp_toLp, wcoef, bcoef]
    split_ifs <;> ring
  · simp only [zeta, PiLp.add_apply, WithLp.ofLp_toLp, wcoef, bcoef]
    split_ifs <;> ring

/-- `ζ_in + ζ_out = ∇Λ_{m,c}`. -/
theorem zeta_add_eq_gradient (p q r : ℝ) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1)))
    (θ : N.Param wb) :
    zeta p q 0 m c θ + zeta 0 0 r m c θ = ∇ (Conv.Arch.Lambda p q r m c) θ := by
  rw [zeta_add, gradient_Lambda p q r hm c]

/-! ### The forward pass of the unit network -/

/-- With the activations `α = σ(u_{m,c}) + ε δ` of the perturbed pass of the unit network, the
free activations are the activations of the perturbed convolutional network
`Drift.ConvNet.actAdd`, in the direction `δ` on the channel `c` of level `m + 1`. -/
theorem actFree_act {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : N.Input) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (θ : N.Param wb) (δ : Fin (Fintype.card (N.S (m + 1))) → ℝ) (ε : ℝ)
    (k : ℕ) :
    actFree σ θ x m c (Fintype.equivFin (N.S (m + 1))) ((unitNet N wb hσ x hm c).act σ θ (ε • δ)) k
      = Drift.ConvNet.actAdd σ θ x (fun k d s => if k = m + 1 ∧ d.1 = c.1 then
          posVal m (Fintype.equivFin (N.S (m + 1))) δ k s else 0) ε k := by
  set E := Fintype.equivFin (N.S (m + 1))
  induction k with
  | zero => rfl
  | succ k ih =>
    funext d s
    by_cases hP : k = m ∧ d.1 = c.1
    · obtain ⟨rfl, hd⟩ := hP
      have hdc : d = c := Fin.ext hd
      subst hdc
      simp only [actFree, Drift.ConvNet.actAdd, and_self, ↓reduceIte, posVal_self]
      rw [UnitNet.act_eq, ← ih, ← pre_eq_layer]
      simp [unitNet, E]
    · have hP' : ¬ (k + 1 = m + 1 ∧ d.1 = c.1) := fun h => hP ⟨by omega, h.2⟩
      simp only [actFree, Drift.ConvNet.actAdd, hP, hP', ↓reduceIte, ih, mul_zero, add_zero]

theorem actFree_act_zero {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : N.Input) {m : ℕ}
    (hm : m < N.L) (c : Fin (N.C (m + 1))) (θ : N.Param wb) (k : ℕ) :
    actFree σ θ x m c (Fintype.equivFin (N.S (m + 1))) ((unitNet N wb hσ x hm c).act σ θ 0) k
      = act σ θ x k := by
  have h := actFree_act hσ x hm c θ 0 0 k
  rw [smul_zero, Drift.ConvNet.actAdd_zero] at h
  exact h

/-- **The outputs of the unit network are the outputs of the convolutional network.** -/
theorem f_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : N.Input) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (θ : N.Param wb) (o : N.Output) :
    (unitNet N wb hσ x hm c).f σ θ o = pre σ θ x N.L o.1 o.2 := by
  show layer θ N.L (actFree σ θ x m c _ _ N.L) o.1 o.2 = _
  rw [actFree_act_zero hσ x hm c θ N.L]
  rfl

/-- The total derivative of the unit network with respect to the activation at the place `i` is
the derivative of the perturbed forward pass with the unit perturbation at the position
`s = e⁻¹(i)`. -/
theorem unitPartial_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (x : N.Input) {m : ℕ}
    (hm : m < N.L) (c : Fin (N.C (m + 1))) (θ : N.Param wb)
    (i : Fin (Fintype.card (N.S (m + 1)))) (g : (N.Output → ℝ) → ℝ) :
    (unitNet N wb hσ x hm c).unitPartial σ θ i g
      = deriv (fun ε => g fun o => Drift.ConvNet.preAdd σ θ x
          (Drift.ConvNet.unitDir m c ((Fintype.equivFin (N.S (m + 1))).symm i)) ε N.L o.1 o.2)
        0 := by
  set E := Fintype.equivFin (N.S (m + 1))
  have hD : (fun k (d : Fin (N.C k)) (s : N.S k) => if k = m + 1 ∧ d.1 = c.1 then
      posVal m E (Pi.single i (1 : ℝ)) k s else 0) = Drift.ConvNet.unitDir m c (E.symm i) := by
    funext k d s
    cases k with
    | zero => simp [Drift.ConvNet.unitDir]
    | succ k =>
      simp only [Drift.ConvNet.unitDir]
      by_cases hP : k = m ∧ d.1 = c.1
      · obtain ⟨rfl, hd⟩ := hP
        have hdc : d = c := Fin.ext hd
        subst hdc
        simp only [and_self, ↓reduceIte, posVal_self, heq_eq_eq, true_and, Pi.single_apply]
        by_cases hs : s = E.symm i
        · simp [hs]
        · have : E s ≠ i := fun h => hs (by rw [← h]; simp)
          simp [hs, this]
      · have hP' : ¬ (k + 1 = m + 1 ∧ d.1 = c.1) := fun h => hP ⟨by omega, h.2⟩
        have hP'' : ¬ (k = m ∧ d.1 = c.1 ∧ HEq s (E.symm i)) := fun h => hP ⟨h.1, h.2.1⟩
        simp only [hP', hP'', ↓reduceIte]
  rw [UnitNet.unitPartial]
  congr 1
  funext ε
  congr 1
  funext o
  show layer θ N.L (actFree σ θ x m c E _ N.L) o.1 o.2 = _
  rw [actFree_act hσ x hm c θ _ ε N.L, hD]
  rfl

/-! ### Lemma `arch-lem:shared` for the channel, from the abstract lemma -/

/-- **Lemma `arch-lem:shared` for a hidden channel of a convolutional network, from the abstract
lemma.** Let `σ` be differentiable, let `c` be a channel of the hidden level `m + 1`, let the
network have biases or `q = 0`, and let `g` be a function of the outputs, differentiable at the
outputs `f_θ(x)`. Then `⟨ζ_{m,c}(θ), ∇_θ g(f_θ(x))⟩ = ∑_s (∂g/∂a_{m,c}(s)) Δ(u_{m,c}(s))`, the sum
over the positions `s` of level `m + 1`, where `∂g/∂a_{m,c}(s)` is the derivative at `ε = 0` of
`g` at the outputs of the network in which the activation of the channel at the position `s` is
replaced by `σ(u_{m,c}(s)) + ε`, and `Δ(z) = (p z + q) σ'(z) - r σ(z)`. -/
theorem inner_zeta_gradient_comp {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ)
    (x : N.Input) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0)
    (θ : N.Param wb) {g : (N.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun o : N.Output => pre σ θ x N.L o.1 o.2) :
    ⟪zeta p q r m c θ, ∇ (fun θ' : N.Param wb => g fun o : N.Output => pre σ θ' x N.L o.1 o.2) θ⟫
      = ∑ s, deriv (fun ε => g fun o => Drift.ConvNet.preAdd σ θ x
            (Drift.ConvNet.unitDir m c s) ε N.L o.1 o.2) 0
          * Drift.defect σ p q r (pre σ θ x m c s) := by
  set U := unitNet N wb hσ x hm c
  have hf : ∀ θ', (fun o => U.f σ θ' o) = fun o : N.Output => pre σ θ' x N.L o.1 o.2 :=
    fun θ' => funext fun o => f_eq hσ x hm c θ' o
  have h := U.inner_zeta_gradient_comp σ hσ (isUnit hσ p q r x hm c hbias) θ (g := g)
    (by rw [hf]; exact hg)
  simp only [hf, zeta_add] at h
  rw [h]
  refine Fintype.sum_equiv (Fintype.equivFin (N.S (m + 1))).symm _ _ fun i => ?_
  rw [unitPartial_eq hσ x hm c θ i g]
  rfl

/-- **Lemma `arch-lem:shared` for a hidden channel of a convolutional network, for one output,
from the abstract lemma**: for a differentiable `σ`, a channel `c` of the hidden level `m + 1`
and a network with biases or `q = 0`, at every input and for every output coordinate `o`,
`⟨ζ_{m,c}(θ), ∇_θ f^o_θ(x)⟩ = ∑_s (∂f^o/∂a_{m,c}(s)) Δ(u_{m,c}(s))`. This is
`Drift.ConvNet.inner_zeta_field_eq` for a differentiable activation. -/
theorem inner_zeta_field_eq {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p q r : ℝ) (K : Set ℝ)
    (x : N.Input) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0)
    (θ : N.Param wb) (o : N.Output) :
    ⟪zeta p q r m c θ, (family N wb σ K).field θ x o⟫
      = ∑ s, Drift.ConvNet.posPartial N wb σ θ x m c s o
          * Drift.defect σ p q r (pre σ θ x m c s) :=
  inner_zeta_gradient_comp hσ p q r x hm c hbias θ (g := fun y => y o)
    (differentiableAt_apply o _)

end ConservationLaws.Appendix.InstConv
