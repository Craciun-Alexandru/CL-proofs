/-
Units with shared weights: the abstract model of `arch-sec:shared` and Lemma `arch-lem:shared`.
Paper: Appendix J (`appendix/j-architectures.tex`), Section `arch-sec:shared`.

A hidden *unit* is evaluated at finitely many places `s = 0, …, n - 1`, in this order. The
network is described with the activations `α_s` of the unit at its places as free variables:
`pre θ α s` is the pre-activation `u(s)` of the unit at the place `s`, and `out θ α` are the
outputs, both computed from the parameter `θ` and the activations `α` (`UnitNet`). The
pre-activation at `s` depends only on the activations at the earlier places. The actual forward
pass has `α_s = σ(u(s))`; the forward pass perturbed by `δ` has `α_s = σ(u(s)) + δ_s` (`act`).

The unit has incoming weights `w`, a bias `b` and outgoing weights `a`, and the directions
`ζ_in = (p w, p b + q)` (in the coordinates of `w` and `b`) and `ζ_out = -r a` (in the
coordinates of `a`), with `ζ_in + ζ_out = ∇Λ` for `Λ = p/2 (‖w‖² + b²) + q b - r/2 ‖a‖²`. The
paper's conditions on a unit are, in infinitesimal form (`IsUnit`):

* `u(s) = ⟨w, y(s)⟩ + b`, where `y(s)` does not contain `w`, `b`, and the outputs do not contain
  `w`, `b` except through the activations: at fixed `α`, along `ζ_in` the pre-activation `u(s)`
  moves by `p u(s) + q`, and the outputs do not move;
* the activations enter all later computations linearly, multiplied by entries of `a`, and `a`
  is used only in this way: at fixed `θ`, `(a, α) ↦ (λ a, α / λ)` does not change any `u(s)` or
  output; infinitesimally, moving `θ` along `ζ_out` and `α` by `r α` changes nothing.

An entry which is both incoming and outgoing (the weight from a recurrent unit to itself) has
entries in both `ζ_in` and `ζ_out`.

`SharedUnit.inner_zeta_gradient_comp` (**Lemma `arch-lem:shared`**): for a differentiable `σ` and
a function `g` of the outputs, differentiable at the outputs,
`⟨ζ_in + ζ_out, ∇_θ g(f_θ)⟩ = ∑_s (∂g/∂α_s) Δ(u(s))`, where `∂g/∂α_s` is the derivative of `g` at
`ε = 0` for the forward pass perturbed by `ε` at the place `s` (`unitPartial`), and
`Δ(z) = (p z + q) σ'(z) - r σ(z)`.

The proof: along `ζ = ζ_in + ζ_out` the activations move by `α̇`, and `γ = α̇ - r α` solves the
linear system of the perturbed pass with the right-hand side `Δ(u)`; this triangular system has
one solution, which is linear in the right-hand side.
-/
import ConservationLaws.Drift.Shared

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace SharedUnit

open scoped RealInnerProductSpace Gradient Topology
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n : ℕ} {ι : Type*}

/-- **A network with one distinguished unit used at the places `0, …, n - 1`**, written with the
activations `α` of the unit at its places as free variables: the pre-activations `pre θ α s` of
the unit and the outputs `out θ α i`. The pre-activation at `s` depends only on the activations at
the earlier places. -/
structure UnitNet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ)
    (ι : Type*) where
  /-- The pre-activation `u(s)` of the unit at the place `s`. -/
  pre : E → (Fin n → ℝ) → Fin n → ℝ
  /-- The outputs. -/
  out : E → (Fin n → ℝ) → ι → ℝ
  pre_tri : ∀ θ α α' s, (∀ s', s' < s → α s' = α' s') → pre θ α s = pre θ α' s
  pre_diff : ∀ s, Differentiable ℝ fun z : E × (Fin n → ℝ) => pre z.1 z.2 s
  out_diff : ∀ i, Differentiable ℝ fun z : E × (Fin n → ℝ) => out z.1 z.2 i

/-- **The conditions on the unit**, for the directions `ζ_in` (incoming weights and bias) and
`ζ_out` (outgoing weights): along `ζ_in` at fixed activations the pre-activations move by
`p u + q` and the outputs do not move; moving `θ` along `ζ_out` and the activations by `r α`
changes nothing. -/
structure IsUnit (N : UnitNet E n ι) (p q r : ℝ) (ζin ζout : E → E) : Prop where
  in_pre : ∀ θ α s, HasDerivAt (fun τ : ℝ => N.pre (θ + τ • ζin θ) α s) (p * N.pre θ α s + q) 0
  in_out : ∀ θ α i, HasDerivAt (fun τ : ℝ => N.out (θ + τ • ζin θ) α i) 0 0
  out_pre : ∀ θ α s,
    HasDerivAt (fun τ : ℝ => N.pre (θ + τ • ζout θ) (α + τ • (r • α)) s) 0 0
  out_out : ∀ θ α i,
    HasDerivAt (fun τ : ℝ => N.out (θ + τ • ζout θ) (α + τ • (r • α)) i) 0 0

namespace UnitNet

variable (N : UnitNet E n ι) (σ : ℝ → ℝ)

/-! ### The forward pass -/

/-- The iteration `α ↦ σ(u(α)) + δ`, started at `0`. -/
noncomputable def iter (θ : E) (δ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => fun s => σ (N.pre θ (iter θ δ k) s) + δ s

/-- **The forward pass perturbed by `δ`**: the activations `α_s = σ(u(s)) + δ_s` (the `n`-th
iterate, which is the fixed point by `act_eq`). -/
noncomputable def act (θ : E) (δ : Fin n → ℝ) : Fin n → ℝ := N.iter σ θ δ n

/-- **The outputs of the network**: `f_θ = out θ (act θ 0)`. -/
noncomputable def f (θ : E) (i : ι) : ℝ := N.out θ (N.act σ θ 0) i

theorem iter_stable (θ : E) (δ : Fin n → ℝ) (k : ℕ) :
    ∀ s : Fin n, s.val < k → N.iter σ θ δ k s = N.iter σ θ δ (k + 1) s := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    show σ (N.pre θ (N.iter σ θ δ k) s) + δ s = σ (N.pre θ (N.iter σ θ δ (k + 1)) s) + δ s
    rw [N.pre_tri θ (N.iter σ θ δ k) (N.iter σ θ δ (k + 1)) s fun s' hs' =>
      ih s' (by have : s'.val < s.val := hs'; omega)]

theorem iter_n_eq_succ (θ : E) (δ : Fin n → ℝ) : N.iter σ θ δ n = N.iter σ θ δ (n + 1) :=
  funext fun s => N.iter_stable σ θ δ n s s.2

/-- The perturbed activations solve `α_s = σ(u(s)) + δ_s`. -/
theorem act_eq (θ : E) (δ : Fin n → ℝ) (s : Fin n) :
    N.act σ θ δ s = σ (N.pre θ (N.act σ θ δ) s) + δ s := by
  rw [act]
  conv_lhs => rw [N.iter_n_eq_succ σ θ δ]
  rfl

/-! ### Derivatives along lines -/

/-- The derivatives of the iterates along the line `τ ↦ (θ + τ ξ, δ + τ η)`. -/
noncomputable def dIter (θ : E) (δ : Fin n → ℝ) (ξ : E) (η : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | k + 1 => fun s => deriv σ (N.pre θ (N.iter σ θ δ k) s)
      * fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, N.iter σ θ δ k)
          (ξ, dIter θ δ ξ η k) + η s

theorem hasDerivAt_iter (hσ : Differentiable ℝ σ) (θ : E) (δ : Fin n → ℝ) (ξ : E)
    (η : Fin n → ℝ) (k : ℕ) (s : Fin n) :
    HasDerivAt (fun τ : ℝ => N.iter σ (θ + τ • ξ) (δ + τ • η) k s) (N.dIter σ θ δ ξ η k s) 0 := by
  induction k generalizing s with
  | zero => exact hasDerivAt_const _ _
  | succ k ih =>
    have hcurve : HasDerivAt (fun τ : ℝ => (θ + τ • ξ, N.iter σ (θ + τ • ξ) (δ + τ • η) k))
        (ξ, N.dIter σ θ δ ξ η k) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.2 fun s' => ih s')
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add θ
    have hF : HasFDerivAt (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s)
        (fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, N.iter σ θ δ k))
        (θ + (0 : ℝ) • ξ, N.iter σ (θ + (0 : ℝ) • ξ) (δ + (0 : ℝ) • η) k) := by
      simpa using (N.pre_diff s _).hasFDerivAt
    have hu := hF.comp_hasDerivAt (0 : ℝ) hcurve
    have hσu := (hσ (N.pre θ (N.iter σ θ δ k) s)).hasDerivAt.comp_of_eq (0 : ℝ) hu (by simp)
    have hlin : HasDerivAt (fun τ : ℝ => (δ + τ • η) s) (η s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η s)).const_add (δ s)
    exact hσu.add hlin

/-- The derivative of the perturbed activations along `τ ↦ (θ + τ ξ, δ + τ η)`. -/
noncomputable def dAct (θ : E) (δ : Fin n → ℝ) (ξ : E) (η : Fin n → ℝ) : Fin n → ℝ :=
  N.dIter σ θ δ ξ η n

theorem hasDerivAt_act (hσ : Differentiable ℝ σ) (θ : E) (δ : Fin n → ℝ) (ξ : E)
    (η : Fin n → ℝ) (s : Fin n) :
    HasDerivAt (fun τ : ℝ => N.act σ (θ + τ • ξ) (δ + τ • η) s) (N.dAct σ θ δ ξ η s) 0 :=
  N.hasDerivAt_iter σ hσ θ δ ξ η n s

/-- **The linear system for the derivative**:
`α̇_s = σ'(u(s)) Du(s)[ξ, α̇] + η_s`. -/
theorem dAct_eq (hσ : Differentiable ℝ σ) (θ : E) (δ : Fin n → ℝ) (ξ : E) (η : Fin n → ℝ)
    (s : Fin n) :
    N.dAct σ θ δ ξ η s = deriv σ (N.pre θ (N.act σ θ δ) s)
      * fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, N.act σ θ δ)
          (ξ, N.dAct σ θ δ ξ η) + η s := by
  have h1 := N.hasDerivAt_iter σ hσ θ δ ξ η n s
  have h2 := N.hasDerivAt_iter σ hσ θ δ ξ η (n + 1) s
  have he : (fun τ : ℝ => N.iter σ (θ + τ • ξ) (δ + τ • η) n s)
      = fun τ : ℝ => N.iter σ (θ + τ • ξ) (δ + τ • η) (n + 1) s :=
    funext fun τ => congrFun (N.iter_n_eq_succ σ _ _) s
  rw [he] at h1
  rw [dAct, h1.unique h2]
  rfl

theorem differentiableAt_act (hσ : Differentiable ℝ σ) (δ : Fin n → ℝ) (k : ℕ) (s : Fin n)
    (θ : E) : DifferentiableAt ℝ (fun θ' => N.iter σ θ' δ k s) θ := by
  induction k generalizing s θ with
  | zero => exact differentiableAt_const _
  | succ k ih =>
    show DifferentiableAt ℝ (fun θ' => σ (N.pre θ' (N.iter σ θ' δ k) s) + δ s) θ
    refine ((hσ _).comp θ ?_).add_const _
    exact (N.pre_diff s _).comp θ (differentiableAt_id.prodMk
      (differentiableAt_pi.2 fun s' => ih s' θ))

/-! ### Triangularity -/

/-- The derivative of `u(s)` in the activations sees only the earlier places. -/
theorem fderiv_pre_of_eq_zero (θ : E) (α w : Fin n → ℝ) (s : Fin n)
    (hw : ∀ s', s' < s → w s' = 0) :
    fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, α) (0, w) = 0 := by
  have hF : HasFDerivAt (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s)
      (fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, α))
      ((θ, α) + (0 : ℝ) • (0, w)) := by
    simpa using (N.pre_diff s _).hasFDerivAt
  have hl : HasDerivAt (fun τ : ℝ => (θ, α) + τ • ((0 : E), w)) ((0 : E), w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : E), w)).const_add (θ, α)
  have h1 := hF.comp_hasDerivAt (0 : ℝ) hl
  have hc : (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) ∘ (fun τ : ℝ => (θ, α) + τ • ((0 : E), w))
      = fun _ => N.pre θ α s := by
    funext τ
    simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero]
    exact N.pre_tri θ _ α s fun s' hs' => by simp [hw s' hs']
  rw [hc] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- **The triangular linear system has at most one solution.** -/
theorem eq_of_linSys (θ : E) (α : Fin n → ℝ) (c b v v' : Fin n → ℝ)
    (hv : ∀ s, v s = c s * fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, α) (0, v)
      + b s)
    (hv' : ∀ s, v' s = c s * fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, α) (0, v')
      + b s) : v = v' := by
  have key : ∀ k : ℕ, ∀ s : Fin n, s.val < k → v s = v' s := by
    intro k
    induction k with
    | zero => intro s hs; omega
    | succ k ih =>
      intro s hs
      have h0 : fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, α) (0, v - v') = 0 :=
        N.fderiv_pre_of_eq_zero θ α (v - v') s fun s' hs' => by
          simp [ih s' (by have : s'.val < s.val := hs'; omega)]
      have hsub : ((0 : E), v - v') = ((0 : E), v) - ((0 : E), v') := by simp
      rw [hsub, map_sub, sub_eq_zero] at h0
      rw [hv s, hv' s, h0]
  exact funext fun s => key n s s.2

/-! ### Lemma `arch-lem:shared` -/

/-- The derivative of a differentiable function along a line through `z` is its differential at
`z` applied to the direction. -/
theorem fderiv_apply_eq_of_hasDerivAt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : Z → ℝ} {z w : Z} {d : ℝ} (hF : DifferentiableAt ℝ F z)
    (h : HasDerivAt (fun τ : ℝ => F (z + τ • w)) d 0) : fderiv ℝ F z w = d := by
  have h1 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • w) := by simpa using hF.hasFDerivAt
  have hl : HasDerivAt (fun τ : ℝ => z + τ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  exact (h1.comp_hasDerivAt (0 : ℝ) hl).unique h

variable [Fintype ι]

/-- **The total derivative of a function `g` of the outputs with respect to the activation of
the unit at the place `s`**: the derivative at `ε = 0` of `g` at the outputs of the forward pass
perturbed by `ε` at the place `s`. -/
noncomputable def unitPartial (θ : E) (s : Fin n) (g : (ι → ℝ) → ℝ) : ℝ :=
  deriv (fun ε : ℝ => g fun i => N.out θ (N.act σ θ (ε • Pi.single s 1)) i) 0

/-- The outputs along the line `τ ↦ (θ + τ ξ, τ η)` of parameters and perturbations. -/
theorem hasDerivAt_out_line (hσ : Differentiable ℝ σ) (θ ξ : E) (η : Fin n → ℝ) :
    HasDerivAt (fun τ : ℝ => fun i => N.out (θ + τ • ξ) (N.act σ (θ + τ • ξ) (τ • η)) i)
      (fun i => fderiv ℝ (fun z : E × (Fin n → ℝ) => N.out z.1 z.2 i) (θ, N.act σ θ 0)
        (ξ, N.dAct σ θ 0 ξ η)) 0 := by
  refine hasDerivAt_pi.2 fun i => ?_
  have hcurve : HasDerivAt (fun τ : ℝ => (θ + τ • ξ, N.act σ (θ + τ • ξ) (0 + τ • η)))
      (ξ, N.dAct σ θ 0 ξ η) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.2 fun s => N.hasDerivAt_act σ hσ θ 0 ξ η s)
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add θ
  have hF : HasFDerivAt (fun z : E × (Fin n → ℝ) => N.out z.1 z.2 i)
      (fderiv ℝ (fun z : E × (Fin n → ℝ) => N.out z.1 z.2 i) (θ, N.act σ θ 0))
      (θ + (0 : ℝ) • ξ, N.act σ (θ + (0 : ℝ) • ξ) (0 + (0 : ℝ) • η)) := by
    simpa using (N.out_diff i _).hasFDerivAt
  have h := hF.comp_hasDerivAt (0 : ℝ) hcurve
  convert h using 1
  funext τ
  simp

/-- **Lemma `arch-lem:shared`** for the abstract unit. Let `σ` be differentiable, let the unit
satisfy the conditions `IsUnit` for `(p, q, r)`, and let `g` be a function of the outputs which is
differentiable at the outputs `f_θ`. Then
`⟨ζ_in(θ) + ζ_out(θ), ∇_θ g(f_θ)⟩ = ∑_s (∂g/∂α_s) Δ(u(s))`, the sum over the places of the unit,
where `∂g/∂α_s` is the total derivative of `g` with respect to the activation of the unit at the
place `s` and `Δ(z) = (p z + q) σ'(z) - r σ(z)`. -/
theorem inner_zeta_gradient_comp (hσ : Differentiable ℝ σ) {p q r : ℝ} {ζin ζout : E → E}
    (hu : IsUnit N p q r ζin ζout) (θ : E) {g : (ι → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun i => N.f σ θ i) :
    ⟪ζin θ + ζout θ, ∇ (fun θ' => g fun i => N.f σ θ' i) θ⟫
      = ∑ s, N.unitPartial σ θ s g * Drift.defect σ p q r (N.pre θ (N.act σ θ 0) s) := by
  set A := N.act σ θ 0 with hA
  set Dp : Fin n → (E × (Fin n → ℝ) →L[ℝ] ℝ) := fun s =>
    fderiv ℝ (fun z : E × (Fin n → ℝ) => N.pre z.1 z.2 s) (θ, A) with hDp
  set Do : ι → (E × (Fin n → ℝ) →L[ℝ] ℝ) := fun i =>
    fderiv ℝ (fun z : E × (Fin n → ℝ) => N.out z.1 z.2 i) (θ, A) with hDo
  set Δ : Fin n → ℝ := fun s => Drift.defect σ p q r (N.pre θ A s) with hΔ
  set ζ := ζin θ + ζout θ with hζ
  -- the conditions on the unit, as differentials
  have ha : ∀ s, Dp s (ζin θ, 0) = p * N.pre θ A s + q := fun s =>
    fderiv_apply_eq_of_hasDerivAt (N.pre_diff s _) (by simpa using hu.in_pre θ A s)
  have hb : ∀ s, Dp s (ζout θ, r • A) = 0 := fun s =>
    fderiv_apply_eq_of_hasDerivAt (N.pre_diff s _) (by simpa using hu.out_pre θ A s)
  have hc : ∀ i, Do i (ζin θ, 0) = 0 := fun i =>
    fderiv_apply_eq_of_hasDerivAt (N.out_diff i _) (by simpa using hu.in_out θ A i)
  have hd : ∀ i, Do i (ζout θ, r • A) = 0 := fun i =>
    fderiv_apply_eq_of_hasDerivAt (N.out_diff i _) (by simpa using hu.out_out θ A i)
  -- `γ = α̇ - r α` along `ζ`
  set J := N.dAct σ θ 0 ζ 0 with hJ
  set γ := J - r • A with hγ
  have hsplit : (ζ, J) = (ζin θ, (0 : Fin n → ℝ)) + (ζout θ, r • A) + ((0 : E), γ) := by
    simp [hζ, hγ]
  have hγeq : ∀ s, γ s = deriv σ (N.pre θ A s) * Dp s (0, γ) + Δ s := by
    intro s
    have h1 : J s = deriv σ (N.pre θ A s) * Dp s (ζ, J) + 0 := N.dAct_eq σ hσ θ 0 ζ 0 s
    have h2 : A s = σ (N.pre θ A s) + 0 := N.act_eq σ θ 0 s
    have h3 : Dp s (ζ, J) = p * N.pre θ A s + q + Dp s (0, γ) := by
      rw [hsplit, map_add, map_add, ha, hb, add_zero]
    have e : γ s = J s - r * A s := rfl
    rw [e, h1, h3, h2]
    simp only [hΔ, Drift.defect]
    ring
  -- the perturbations at single places
  set e : Fin n → Fin n → ℝ := fun t => Pi.single t (1 : ℝ) with he
  set K : Fin n → Fin n → ℝ := fun t => N.dAct σ θ 0 0 (e t) with hK
  have hKeq : ∀ t s, K t s = deriv σ (N.pre θ A s) * Dp s (0, K t) + e t s :=
    fun t s => N.dAct_eq σ hσ θ 0 0 (e t) s
  set S' : Fin n → ℝ := ∑ t, Δ t • K t with hSdef
  have hSeq : ∀ s, S' s = deriv σ (N.pre θ A s) * Dp s (0, S') + Δ s := by
    intro s
    have hlin : Dp s (0, S') = ∑ t, Δ t * Dp s (0, K t) := by
      have : ((0 : E), S') = ∑ t, Δ t • ((0 : E), K t) := by
        ext
        · simp [Prod.fst_sum]
        · simp [hSdef, Prod.snd_sum, Finset.sum_apply]
      rw [this, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hS's : S' s = ∑ t, Δ t * K t s := by simp [hSdef, Finset.sum_apply]
    have : Δ s = ∑ t, Δ t * e t s := by
      simp [he, Pi.single_apply]
    rw [hS's, hlin, this, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [hKeq t s]; ring
  have hγS : γ = S' := N.eq_of_linSys θ A _ Δ γ S' hγeq hSeq
  -- the derivative of `g(f)` along `ζ`
  have hY : DifferentiableAt ℝ (fun θ' : E => fun i => N.f σ θ' i) θ :=
    differentiableAt_pi.2 fun i => (N.out_diff i _).comp θ (differentiableAt_id.prodMk
      (differentiableAt_pi.2 fun s => N.differentiableAt_act σ hσ 0 n s θ))
  have hg' : DifferentiableAt ℝ g fun i => N.out θ A i := hg
  have hG : ∀ ξ : E, ∀ η : Fin n → ℝ, HasFDerivAt g (fderiv ℝ g fun i => N.out θ A i)
      (fun i => N.out (θ + (0 : ℝ) • ξ) (N.act σ (θ + (0 : ℝ) • ξ) ((0 : ℝ) • η)) i) := by
    intro ξ η
    simpa using hg'.hasFDerivAt
  have hline := (hG ζ 0).comp_hasDerivAt (0 : ℝ) (N.hasDerivAt_out_line σ hσ θ ζ 0)
  have e0 : (fun τ : ℝ => g fun i => N.f σ (θ + τ • ζ) i) = g ∘ (fun τ : ℝ => fun i =>
      N.out (θ + τ • ζ) (N.act σ (θ + τ • ζ) (τ • (0 : Fin n → ℝ))) i) := by
    funext τ; simp [f]
  have hline' : HasDerivAt (fun τ : ℝ => g fun i => N.f σ (θ + τ • ζ) i)
      (fderiv ℝ g (fun i => N.out θ A i) fun i => Do i (ζ, J)) 0 := by
    rw [e0]; exact hline
  refine (inner_gradient_eq_of_hasDerivAt_line (hg.comp θ hY) hline').trans ?_
  have hDo : (fun i => Do i (ζ, J)) = ∑ t, Δ t • fun i => Do i (0, K t) := by
    funext i
    rw [hsplit, map_add, map_add, hc, hd, zero_add, zero_add, hγS, hSdef]
    have : ((0 : E), ∑ t, Δ t • K t) = ∑ t, Δ t • ((0 : E), K t) := by
      ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply]
    rw [this, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  have hP : ∀ t, N.unitPartial σ θ t g
      = fderiv ℝ g (fun i => N.out θ A i) fun i => Do i (0, K t) := by
    intro t
    have h := (hG 0 (e t)).comp_hasDerivAt (0 : ℝ) (N.hasDerivAt_out_line σ hσ θ 0 (e t))
    have e1 : (fun ε : ℝ => g fun i => N.out θ (N.act σ θ (ε • Pi.single t 1)) i)
        = g ∘ (fun τ : ℝ => fun i => N.out (θ + τ • (0 : E)) (N.act σ (θ + τ • (0 : E))
          (τ • e t)) i) := by
      funext τ; simp [he]
    rw [unitPartial, e1]
    exact h.deriv
  rw [hDo, map_sum]
  simp only [map_smul, smul_eq_mul, hP]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

end UnitNet

end SharedUnit

end Appendix

end ConservationLaws
