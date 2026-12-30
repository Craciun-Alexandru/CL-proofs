/-
The defect for a hidden channel of a convolutional network: a unit with several places.
Paper: Lemma `arch-lem:shared` (the places of a channel are the positions).

For the channel `c` of the hidden level `m + 1` and the vector `ζ_{m,c}(θ)` of Proposition
`prop:shared`, at an admissible input and for every output coordinate `o`,

  `⟨ζ_{m,c}(θ), ∇_θ f^o_θ(x)⟩ = ∑_s (∂f^o/∂a_{m,c}(s)) Δ(u_{m,c}(s))`,

where the sum is over the positions `s` of level `m + 1`, `Δ(z) = (p z + q) σ'(z) - r σ(z)`, and
`∂f^o/∂a_{m,c}(s)` is the derivative at `ε = 0` of the output of the network in which the
activation `σ(u_{m,c}(s))` at the single position `s` is replaced by `σ(u_{m,c}(s)) + ε`
(`posPartial`).

The perturbed forward pass `preAdd δ ε` adds `ε δ^n_d(s)` to every activation of the hidden
levels, for a direction `δ`; its derivative in `ε` is given by the linear recursion `dact`, and
is linear in `δ` (`dact_lincomb`). Along the line `t ↦ θ + t ζ_{m,c}(θ)` the pre-activations
move as the perturbed pass in the direction `δ = Δ(u_{m,c})` on the channel `c` of level `m + 1`
(`hasDerivAt_pre_line_defect`), and this direction is the sum over the positions of `Δ(u_{m,c}(s))`
times the unit perturbation at `s`.
-/
import ConservationLaws.Conv.ChannelLaw
import ConservationLaws.Drift.Shared

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Drift

namespace ConvNet

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Conv Conv.Arch

variable {N : Arch} {wb : Prop}

/-! ### The linear part of a layer -/

/-- The linear part of a layer: `∑_{d'} ∑_τ K_n[d, d', τ] (A_{n,d'} a_{d'})(s, τ)`. -/
noncomputable def linLayer (θ : N.Param wb) (n : ℕ) (a : Fin (N.C n) → N.S n → ℝ)
    (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) : ℝ :=
  ∑ d', ∑ τ, kern θ n d d' τ * N.A n d' (a d') (s, τ)

theorem layer_eq_linLayer (θ : N.Param wb) (n : ℕ) (a : Fin (N.C n) → N.S n → ℝ)
    (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) :
    layer θ n a d s = linLayer θ n a d s + bias θ n d := rfl

/-- The linear part of a layer is linear in the activations. -/
theorem linLayer_lincomb {ι : Type*} (θ : N.Param wb) (n : ℕ) (u : Finset ι) (w : ι → ℝ)
    (g : ι → Fin (N.C n) → N.S n → ℝ) (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) :
    linLayer θ n (fun d' s' => ∑ i ∈ u, w i * g i d' s') d s
      = ∑ i ∈ u, w i * linLayer θ n (g i) d s := by
  have hA : ∀ d', N.A n d' (fun s' => ∑ i ∈ u, w i * g i d' s')
      = ∑ i ∈ u, w i • N.A n d' (g i d') := by
    intro d'
    have : (fun s' => ∑ i ∈ u, w i * g i d' s') = ∑ i ∈ u, w i • g i d' := by
      ext s'; simp [Finset.sum_apply]
    rw [this, map_sum]
    simp [map_smul]
  simp only [linLayer, hA, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc (∑ d', ∑ τ, kern θ n d d' τ * ∑ i ∈ u, w i * N.A n d' (g i d') (s, τ))
      = ∑ d', ∑ τ, ∑ i ∈ u, w i * (kern θ n d d' τ * N.A n d' (g i d') (s, τ)) :=
        Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun τ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ d', ∑ i ∈ u, ∑ τ, w i * (kern θ n d d' τ * N.A n d' (g i d') (s, τ)) :=
        Finset.sum_congr rfl fun d' _ => Finset.sum_comm
    _ = ∑ i ∈ u, ∑ d', ∑ τ, w i * (kern θ n d d' τ * N.A n d' (g i d') (s, τ)) :=
        Finset.sum_comm
    _ = ∑ i ∈ u, w i * ∑ d', ∑ τ, kern θ n d d' τ * N.A n d' (g i d') (s, τ) := by
        simp only [Finset.mul_sum]

theorem linLayer_add_smul (θ : N.Param wb) (n : ℕ) (a b : Fin (N.C n) → N.S n → ℝ)
    (coef : Fin (N.C n) → ℝ) (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) :
    linLayer θ n (fun d' => a d' + coef d' • b d') d s
      = linLayer θ n a d s + ∑ d', ∑ τ, coef d' * (kern θ n d d' τ * N.A n d' (b d') (s, τ)) := by
  have hA : ∀ d', N.A n d' (a d' + coef d' • b d')
      = N.A n d' (a d') + coef d' • N.A n d' (b d') := fun d' => by
    rw [LinearMap.map_add, LinearMap.map_smul]
  simp only [linLayer, hA, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun τ _ => by ring

/-! ### The perturbed forward pass -/

/-- **The perturbed activations**: `a^0 = x` and `a^{n+1} = σ(u^{n+1}) + ε δ^{n+1}` for a
direction `δ`, the pre-activations being computed from the perturbed activations. -/
noncomputable def actAdd (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input)
    (δ : (n : ℕ) → Fin (N.C n) → N.S n → ℝ) (ε : ℝ) : (n : ℕ) → Fin (N.C n) → N.S n → ℝ
  | 0 => x
  | n + 1 => fun d s => σ (layer θ n (actAdd σ θ x δ ε n) d s) + ε * δ (n + 1) d s

/-- **The perturbed pre-activations** of level `n + 1`. -/
noncomputable def preAdd (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input)
    (δ : (n : ℕ) → Fin (N.C n) → N.S n → ℝ) (ε : ℝ) (n : ℕ) :
    Fin (N.C (n + 1)) → N.S (n + 1) → ℝ :=
  layer θ n (actAdd σ θ x δ ε n)

theorem actAdd_zero (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input)
    (δ : (n : ℕ) → Fin (N.C n) → N.S n → ℝ) (n : ℕ) : actAdd σ θ x δ 0 n = act σ θ x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext d s
    simp only [actAdd, ih, zero_mul, add_zero]
    rfl

theorem preAdd_zero (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input)
    (δ : (n : ℕ) → Fin (N.C n) → N.S n → ℝ) (n : ℕ) : preAdd σ θ x δ 0 n = pre σ θ x n := by
  rw [preAdd, actAdd_zero]; rfl

/-- **The derivative of the perturbed activations** in `ε` at `ε = 0`, by the linear recursion
`ȧ^0 = 0`, `ȧ^{n+1} = σ'(u^{n+1}) (linear part of the layer applied to ȧ^n) + δ^{n+1}`. -/
noncomputable def dact (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input)
    (δ : (n : ℕ) → Fin (N.C n) → N.S n → ℝ) : (n : ℕ) → Fin (N.C n) → N.S n → ℝ
  | 0 => 0
  | n + 1 => fun d s => deriv σ (pre σ θ x n d s) * linLayer θ n (dact σ θ x δ n) d s
      + δ (n + 1) d s

/-- One layer: the derivative in `ε` of `layer θ n (F ε)` at `ε = 0`. -/
theorem hasDerivAt_layer_eps (θ : N.Param wb) (n : ℕ) {F : ℝ → Fin (N.C n) → N.S n → ℝ}
    {F' : Fin (N.C n) → N.S n → ℝ} (hF : ∀ d' s', HasDerivAt (fun ε => F ε d' s') (F' d' s') 0)
    (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) :
    HasDerivAt (fun ε => layer θ n (F ε) d s) (linLayer θ n F' d s) 0 := by
  have h := (HasDerivAt.fun_sum fun d' (_ : d' ∈ (univ : Finset _)) =>
    HasDerivAt.fun_sum fun τ (_ : τ ∈ (univ : Finset _)) =>
      (LinearMap.hasDerivAt_comp_apply (N.A n d') (fun s' => hF d' s') (s, τ)).const_mul
        (kern θ n d d' τ)).add (hasDerivAt_const (0 : ℝ) (bias θ n d))
  rw [add_zero] at h
  exact h

/-- **The derivative of the perturbed forward pass**: at an admissible input, for `n ≤ L`,
`d/dε u^{n+1}(ε) |_{ε=0}` is the linear part of the layer applied to `ȧ^n`. -/
theorem hasDerivAt_preAdd {σ : ℝ → ℝ} {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z)
    {θ : N.Param wb} {x : N.Input} (hx : x ∈ admissible N wb σ K θ)
    (δ : (n : ℕ) → Fin (N.C n) → N.S n → ℝ) (n : ℕ) (hn : n ≤ N.L) (d : Fin (N.C (n + 1)))
    (s : N.S (n + 1)) :
    HasDerivAt (fun ε => preAdd σ θ x δ ε n d s) (linLayer θ n (dact σ θ x δ n) d s) 0 := by
  have hact : ∀ n, n ≤ N.L → ∀ d' s',
      HasDerivAt (fun ε => actAdd σ θ x δ ε n d' s') (dact σ θ x δ n d' s') 0 := by
    intro n
    induction n with
    | zero =>
      intro _ d' s'
      exact hasDerivAt_const _ _
    | succ k ih =>
      intro hk d' s'
      have hpre : HasDerivAt (fun ε => preAdd σ θ x δ ε k d' s')
          (linLayer θ k (dact σ θ x δ k) d' s') 0 :=
        hasDerivAt_layer_eps θ k (fun d'' s'' => ih (by omega) d'' s'') d' s'
      have hσ := hK _ (hx k (by omega) d' s')
      have hc : HasDerivAt (fun ε => σ (preAdd σ θ x δ ε k d' s'))
          (deriv σ (pre σ θ x k d' s') * linLayer θ k (dact σ θ x δ k) d' s') 0 :=
        hσ.hasDerivAt.comp_of_eq 0 hpre (by rw [preAdd_zero])
      have hlin : HasDerivAt (fun ε : ℝ => ε * δ (k + 1) d' s') (δ (k + 1) d' s') 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (δ (k + 1) d' s')
      have hfun : (fun ε => actAdd σ θ x δ ε (k + 1) d' s')
          = fun ε => σ (preAdd σ θ x δ ε k d' s') + ε * δ (k + 1) d' s' := by
        funext ε; simp only [actAdd, preAdd]
      have hval : dact σ θ x δ (k + 1) d' s' = deriv σ (pre σ θ x k d' s')
          * linLayer θ k (dact σ θ x δ k) d' s' + δ (k + 1) d' s' := by
        simp only [dact]
      rw [hfun, hval]
      exact hc.add hlin
  exact hasDerivAt_layer_eps θ n (fun d' s' => hact n hn d' s') d s

/-- **The derivative of the perturbed pass is linear in the direction.** -/
theorem dact_lincomb {ι : Type*} (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) (u : Finset ι)
    (w : ι → ℝ) (δs : ι → (n : ℕ) → Fin (N.C n) → N.S n → ℝ) (n : ℕ) :
    dact σ θ x (fun n d s => ∑ i ∈ u, w i * δs i n d s) n
      = fun d s => ∑ i ∈ u, w i * dact σ θ x (δs i) n d s := by
  induction n with
  | zero =>
    funext d s
    simp [dact]
  | succ k ih =>
    funext d s
    simp only [dact, ih, linLayer_lincomb, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The derivative along `ζ_{m,c}` -/

/-- The direction `Δ(u_{m,c})`: the defect of the pre-activations on the channel `c` of level
`m + 1`, and zero on the other channels and levels. -/
noncomputable def defectDir (σ : ℝ → ℝ) (p q r : ℝ) (θ : N.Param wb) (x : N.Input) (m : ℕ)
    (c : Fin (N.C (m + 1))) : (n : ℕ) → Fin (N.C n) → N.S n → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => fun d s => if k = m ∧ d.1 = c.1 then defect σ p q r (pre σ θ x k d s) else 0

/-- The unit perturbation at the position `s₀` of the channel `c` of level `m + 1`. -/
noncomputable def unitDir (m : ℕ) (c : Fin (N.C (m + 1))) (s₀ : N.S (m + 1)) :
    (n : ℕ) → Fin (N.C n) → N.S n → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => fun d s => if k = m ∧ d.1 = c.1 ∧ HEq s s₀ then 1 else 0

variable (N wb) in
/-- **The total derivative of the output `f^o` with respect to the activation of the channel `c`
of level `m + 1` at the position `s₀`**: the derivative at `ε = 0` of the output of the network
in which this one activation is replaced by `σ(u_{m,c}(s₀)) + ε`. -/
noncomputable def posPartial (σ : ℝ → ℝ) (θ : N.Param wb) (x : N.Input) (m : ℕ)
    (c : Fin (N.C (m + 1))) (s₀ : N.S (m + 1)) (o : N.Output) : ℝ :=
  deriv (fun ε => preAdd σ θ x (unitDir m c s₀) ε N.L o.1 o.2) 0

/-- The direction `Δ(u_{m,c})` is the sum over the positions of `Δ(u_{m,c}(s₀))` times the unit
perturbation at `s₀`. -/
theorem defectDir_eq_sum (σ : ℝ → ℝ) (p q r : ℝ) (θ : N.Param wb) (x : N.Input) (m : ℕ)
    (c : Fin (N.C (m + 1))) :
    defectDir σ p q r θ x m c = fun n d s =>
      ∑ s₀, defect σ p q r (pre σ θ x m c s₀) * unitDir m c s₀ n d s := by
  funext n d s
  cases n with
  | zero => simp [defectDir, unitDir]
  | succ k =>
    simp only [defectDir, unitDir]
    by_cases h : k = m ∧ d.1 = c.1
    · obtain ⟨hk, hd⟩ := h
      subst hk
      have hdc : d = c := Fin.ext hd
      subst hdc
      simp
    · have h' : ∀ s₀ : N.S (m + 1), ¬ (k = m ∧ d.1 = c.1 ∧ HEq s s₀) :=
        fun s₀ h'' => h ⟨h''.1, h''.2.1⟩
      simp [h, h']

/-- **The pre-activations along the line `t ↦ θ + t ζ_{m,c}(θ)`, for any activation.** Let `c`
be a channel of the hidden level `m + 1`, and let the network have biases or `q = 0`. At an
admissible input, the pre-activation `u^{n+1}_d(s)` (`n ≤ L`) has the derivative
`[n = m, d = c] (p u + q) + u̇^{n+1}_d(s)` at `t = 0`, where `u̇` is the derivative of the forward
pass perturbed in the direction `Δ(u_{m,c})` (`defectDir`). Under property (H) the direction is
zero, and this is `Conv.Arch.hasDerivAt_pre_line`. -/
theorem hasDerivAt_pre_line_defect {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) {θ : N.Param wb} {x : N.Input}
    (hx : x ∈ admissible N wb σ K θ) (n : ℕ) (hn : n ≤ N.L) (d : Fin (N.C (n + 1)))
    (s : N.S (n + 1)) :
    HasDerivAt (fun t : ℝ => pre σ (θ + t • zeta p q r m c θ) x n d s)
      ((if n = m ∧ d.1 = c.1 then p * pre σ θ x n d s + q else 0)
        + linLayer θ n (dact σ θ x (defectDir σ p q r θ x m c) n) d s) 0 := by
  have hm1 : m < N.L + 1 := by omega
  set ζ := zeta (wb := wb) p q r m c θ with hζ
  set δ := defectDir σ p q r θ x m c with hδ
  -- one layer, with any rates `G` of the activations of level `n` which differ from `ȧ^n` by
  -- `r a` on the channel `c` of level `m + 1`
  have hstep : ∀ n (F : ℝ → Fin (N.C n) → N.S n → ℝ) (a : Fin (N.C n) → N.S n → ℝ)
      (G : Fin (N.C n) → N.S n → ℝ), F 0 = a →
      (∀ d' s', HasDerivAt (fun t => F t d' s') (G d' s') 0) →
      (∀ d', G d' = dact σ θ x δ n d'
        + (if n = m + 1 ∧ d'.1 = c.1 then r else 0) • a d') →
      ∀ d s, HasDerivAt (fun t : ℝ => layer (θ + t • ζ) n (F t) d s)
        ((if n = m ∧ d.1 = c.1 then p * layer θ n a d s + q else 0)
          + linLayer θ n (dact σ θ x δ n) d s) 0 := by
    intro n F a G hF0 hF hG d s
    subst hF0
    have hterm : ∀ d' τ, HasDerivAt
        (fun t : ℝ => kern (θ + t • ζ) n d d' τ * N.A n d' (F t d') (s, τ))
        (kern ζ n d d' τ * N.A n d' (F 0 d') (s, τ) + kern θ n d d' τ * N.A n d' (G d') (s, τ))
        0 := by
      intro d' τ
      have hk : HasDerivAt (fun t : ℝ => kern (θ + t • ζ) n d d' τ) (kern ζ n d d' τ) 0 := by
        simp only [kern_add_smul]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (kern ζ n d d' τ)).const_add
          (kern θ n d d' τ)
      have hA := LinearMap.hasDerivAt_comp_apply (N.A n d') (fun s' => hF d' s') (s, τ)
      have := hk.fun_mul hA
      simpa using this
    have hb : HasDerivAt (fun t : ℝ => bias (θ + t • ζ) n d) (bias ζ n d) 0 := by
      simp only [bias_add_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (bias ζ n d)).const_add (bias θ n d)
    have hsum := (HasDerivAt.fun_sum fun d' (_ : d' ∈ (univ : Finset _)) =>
      HasDerivAt.fun_sum fun τ (_ : τ ∈ (univ : Finset _)) => hterm d' τ).add hb
    refine hsum.congr_deriv ?_
    have hGlin : linLayer θ n G d s = linLayer θ n (dact σ θ x δ n) d s
        + ∑ d', ∑ τ, (if n = m + 1 ∧ d'.1 = c.1 then r else 0)
          * (kern θ n d d' τ * N.A n d' (F 0 d') (s, τ)) := by
      rw [← linLayer_add_smul]
      congr 1
      funext d'
      exact hG d'
    have hsplit : ∑ d', ∑ τ, (kern ζ n d d' τ * N.A n d' (F 0 d') (s, τ)
          + kern θ n d d' τ * N.A n d' (G d') (s, τ))
        = ∑ d', ∑ τ, kern ζ n d d' τ * N.A n d' (F 0 d') (s, τ) + linLayer θ n G d s := by
      simp only [linLayer, ← Finset.sum_add_distrib]
    rw [hsplit, hGlin]
    have hcancel : ∀ d' τ, kern ζ n d d' τ * N.A n d' (F 0 d') (s, τ)
        + (if n = m + 1 ∧ d'.1 = c.1 then r else 0)
          * (kern θ n d d' τ * N.A n d' (F 0 d') (s, τ))
        = if n = m ∧ d.1 = c.1 then p * (kern θ n d d' τ * N.A n d' (F 0 d') (s, τ)) else 0 := by
      intro d' τ
      rw [hζ, kern_zeta]
      split_ifs <;> ring
    have hcomb : ∑ d', ∑ τ, kern ζ n d d' τ * N.A n d' (F 0 d') (s, τ)
        + (linLayer θ n (dact σ θ x δ n) d s
          + ∑ d', ∑ τ, (if n = m + 1 ∧ d'.1 = c.1 then r else 0)
            * (kern θ n d d' τ * N.A n d' (F 0 d') (s, τ)))
        = ∑ d', ∑ τ, (if n = m ∧ d.1 = c.1
            then p * (kern θ n d d' τ * N.A n d' (F 0 d') (s, τ)) else 0)
          + linLayer θ n (dact σ θ x δ n) d s := by
      simp only [← hcancel, Finset.sum_add_distrib]
      ring
    rw [hcomb]
    by_cases hP : n = m ∧ d.1 = c.1
    · simp only [hP, and_self, ↓reduceIte, ← Finset.mul_sum]
      have hbz : bias ζ n d = p * bias θ n d + q := by
        rw [hζ, bias_zeta p q r hm1 c θ n d]
        simp only [hP, and_self, ↓reduceIte]
        rcases hbias with h | h
        · simp [h]
        · by_cases hwb : wb
          · simp [hwb]
          · simp [hwb, bias_of_not θ hwb, h]
      rw [hbz, layer]
      ring
    · have hbz : bias ζ n d = 0 := by
        rw [hζ, bias_zeta p q r hm1 c θ n d]
        simp [hP]
      simp [hP, hbz]
  induction n with
  | zero =>
    refine hstep 0 (fun t => act σ (θ + t • ζ) x 0) x 0 rfl (fun d' s' => ?_) (fun d' => ?_) d s
    · exact hasDerivAt_const _ _
    · funext s'
      simp [dact]
  | succ k ih =>
    refine hstep (k + 1) (fun t => act σ (θ + t • ζ) x (k + 1)) (act σ θ x (k + 1))
      (fun d' s' => deriv σ (pre σ θ x k d' s') * ((if k = m ∧ d'.1 = c.1
        then p * pre σ θ x k d' s' + q else 0)
          + linLayer θ k (dact σ θ x δ k) d' s')) (by simp) (fun d' s' => ?_) (fun d' => ?_) d s
    · simp only [act_succ]
      have hd := hK _ (hx k (by omega) d' s')
      exact hd.hasDerivAt.comp_of_eq 0 (ih (by omega) d' s') (by simp)
    · funext s'
      simp only [dact, hδ, defectDir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, act_succ,
        add_left_inj]
      by_cases hP : k = m ∧ d'.1 = c.1
      · simp only [hP, and_self, ↓reduceIte, defect]
        ring
      · simp only [hP, ↓reduceIte]
        ring

/-- **Lemma `arch-lem:shared` for a hidden channel of a convolutional network.** Let `c` be a
channel of the hidden level `m + 1` and let the network have biases or `q = 0`. At an
admissible input `x`, for every output coordinate `o`,
`⟨ζ_{m,c}(θ), ∇_θ f^o_θ(x)⟩ = ∑_s (∂f^o/∂a_{m,c}(s)) Δ(u_{m,c}(s))`, the sum over the positions
`s` of level `m + 1`. -/
theorem inner_zeta_field_eq {σ : ℝ → ℝ} (p q r : ℝ) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) {θ : N.Param wb} {x : N.Input}
    (hx : x ∈ admissible N wb σ K θ) (o : N.Output) :
    ⟪zeta p q r m c θ, (family N wb σ K).field θ x o⟫
      = ∑ s, posPartial N wb σ θ x m c s o * defect σ p q r (pre σ θ x m c s) := by
  have h := hasDerivAt_pre_line_defect p q r hK hm c hbias hx N.L le_rfl o.1 o.2
  have hne : ¬ (N.L = m ∧ o.1.1 = c.1) := fun h => by omega
  simp only [hne, ↓reduceIte, zero_add] at h
  refine (inner_gradient_eq_of_hasDerivAt_line
    (differentiableAt_pre hK hx N.L le_rfl o.1 o.2) h).trans ?_
  rw [defectDir_eq_sum, dact_lincomb, linLayer_lincomb]
  refine Finset.sum_congr rfl fun s₀ _ => ?_
  rw [posPartial, (hasDerivAt_preAdd hK hx _ N.L le_rfl o.1 o.2).deriv, mul_comm]

/-- Under property (H), `inner_zeta_field_eq` gives back `Conv.Arch.inner_zeta_field`. -/
theorem inner_zeta_field_eq_zero {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) {θ : N.Param wb} {x : N.Input}
    (hx : x ∈ admissible N wb σ K θ) (o : N.Output) :
    ⟪zeta p q r m c θ, (family N wb σ K).field θ x o⟫ = 0 := by
  rw [inner_zeta_field_eq p q r hK hm c hbias hx o]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [defect_eq_zero hσ (hK _ (hx m hm c s)), mul_zero]

end ConvNet

end Drift

end ConservationLaws
