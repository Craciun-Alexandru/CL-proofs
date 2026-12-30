/-
The defect for a hidden unit of a recurrent layer: a unit whose places are the times.
Paper: Lemma `arch-lem:shared` (the places of a hidden unit of a recurrent layer are the times).

For the recurrent network of `Recurrent/Basic.lean`, whose feedforward part has one hidden layer
(`HiddenOfInput`), a hidden unit `k`, the vector `ζ_k(θ) = ∇Λ_k(θ)` and the defect
`Δ(z) = (p z + q) σ'(z) - r σ(z)`,

  `⟨ζ_k(θ), ∇_θ y^o_{t+1}⟩ = ∑_{s ≤ t} (∂y^o_{t+1}/∂h_{s+1,k}) Δ(u_{s+1,k})`,

the sum over the times `1, …, t + 1` at which the unit is used before the output `y_{t+1}`.
Here `∂y^o_{t+1}/∂h_{s+1,k}` is the derivative at `ε = 0` of the output of the network in which
the state `h_{s+1,k} = σ(u_{s+1,k})` is replaced by `σ(u_{s+1,k}) + ε` wherever it is used,
i.e. in `u_{s+2}` and in `y_{s+1}` (`posPartial`). The same holds for a differentiable function
`g` of the outputs `y_1, …, y_T` (`inner_zeta_gradient_comp`).

The perturbed forward pass `hidAdd δ ε` adds `ε δ_s` to every state `h_{s+1}`, for a direction
`δ`; its derivative in `ε` is given by the linear recursion `dhid` and is linear in `δ`.
Along the line `τ ↦ θ + τ ζ_k(θ)` the states move by `r h_{s,k} e_k` plus the perturbed pass
in the direction `Δ(u_{s+1,k}) e_k`.
-/
import ConservationLaws.Recurrent.Slice
import ConservationLaws.Drift.Shared

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace SharedRec

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Recurrent Drift

variable {V : Type*} [Fintype V] {G : Graph V}

/-! ### The perturbed forward pass -/

variable (G) in
/-- **The perturbed states**: `h_0 = 0` and `h_{s+1} = σ(W h_s + U x_{s+1} + b) + ε δ_s`. -/
noncomputable def hidAdd (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (δ : ℕ → G.Hidden → ℝ) (ε : ℝ) : ℕ → G.Hidden → ℝ
  | 0 => fun _ => 0
  | s + 1 => fun v =>
      σ (∑ j, θ (Sum.inr (v, j)) * hidAdd σ θ xs δ ε s j + G.pre σ (eta θ) (xs s) v)
        + ε * δ s v

variable (G) in
/-- The output `y_{t+1} = V h_{t+1} + c` of the perturbed pass. -/
noncomputable def outAdd (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (δ : ℕ → G.Hidden → ℝ) (ε : ℝ) (t : ℕ) (o : G.Output) : ℝ :=
  ∑ v : G.Hidden, Graph.weight (eta θ) v o * hidAdd G σ θ xs δ ε (t + 1) v
    + Graph.bias (eta θ) o

theorem hidAdd_zero (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (δ : ℕ → G.Hidden → ℝ) (n : ℕ) : hidAdd G σ θ xs δ 0 n = hid G σ θ xs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [hidAdd, ih, zero_mul, add_zero]
    rfl

theorem outAdd_zero (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (δ : ℕ → G.Hidden → ℝ) (t : ℕ) (o : G.Output) :
    outAdd G σ θ xs δ 0 t o = out G σ θ xs t o := by
  rw [outAdd, hidAdd_zero]; rfl

variable (G) in
/-- **The derivative of the perturbed states** in `ε` at `ε = 0`, by the linear recursion
`ḣ_0 = 0`, `ḣ_{s+1} = σ'(u_{s+1}) (W ḣ_s) + δ_s`. -/
noncomputable def dhid (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (δ : ℕ → G.Hidden → ℝ) : ℕ → G.Hidden → ℝ
  | 0 => fun _ => 0
  | s + 1 => fun v =>
      deriv σ (preR G σ θ xs s v) * ∑ j, θ (Sum.inr (v, j)) * dhid σ θ xs δ s j + δ s v

theorem hasDerivAt_hidAdd {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (δ : ℕ → G.Hidden → ℝ) (n : ℕ) (v : G.Hidden) :
    HasDerivAt (fun ε => hidAdd G σ θ xs δ ε n v) (dhid G σ θ xs δ n v) 0 := by
  induction n generalizing v with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    have hin : HasDerivAt (fun ε => ∑ j, θ (Sum.inr (v, j)) * hidAdd G σ θ xs δ ε n j
        + G.pre σ (eta θ) (xs n) v) (∑ j, θ (Sum.inr (v, j)) * dhid G σ θ xs δ n j) 0 := by
      exact (HasDerivAt.fun_sum (u := univ) fun j _ =>
        (ih j).const_mul (θ (Sum.inr (v, j)))).add_const _
    have hc := (hd (preR G σ θ xs n v)).hasDerivAt.comp_of_eq (0 : ℝ) hin
      (by simp [hidAdd_zero, preR])
    have hlin : HasDerivAt (fun ε : ℝ => ε * δ n v) (δ n v) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (δ n v)
    exact hc.add hlin

theorem hasDerivAt_outAdd {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (δ : ℕ → G.Hidden → ℝ) (t : ℕ) (o : G.Output) :
    HasDerivAt (fun ε => outAdd G σ θ xs δ ε t o)
      (∑ v : G.Hidden, Graph.weight (eta θ) v o * dhid G σ θ xs δ (t + 1) v) 0 := by
  exact (HasDerivAt.fun_sum (u := univ) fun v _ =>
    (hasDerivAt_hidAdd hd θ xs δ (t + 1) v).const_mul (Graph.weight (eta θ) v o)).add_const _

/-- The derivative of the perturbed pass is linear in the direction. -/
theorem dhid_lincomb {ι : Type*} (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (u : Finset ι) (w : ι → ℝ) (δs : ι → ℕ → G.Hidden → ℝ) (n : ℕ) :
    dhid G σ θ xs (fun s v => ∑ i ∈ u, w i * δs i s v) n
      = fun v => ∑ i ∈ u, w i * dhid G σ θ xs (δs i) n v := by
  induction n with
  | zero => funext v; simp [dhid]
  | succ n ih =>
    funext v
    simp only [dhid, ih, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `ḣ_n` depends only on the directions at the times before `n`. -/
theorem dhid_congr (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    {δ δ' : ℕ → G.Hidden → ℝ} {n : ℕ} (h : ∀ s < n, δ s = δ' s) :
    dhid G σ θ xs δ n = dhid G σ θ xs δ' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [dhid, ih fun s hs => h s (by omega), h n (by omega)]


/-! ### Unit perturbations -/

/-- The unit perturbation of the state `h_{s₀+1,k}`. -/
noncomputable def unitDir (s₀ : ℕ) (k : G.Hidden) : ℕ → G.Hidden → ℝ :=
  fun s v => if s = s₀ ∧ v = k then 1 else 0

theorem dhid_unitDir_of_le (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) {s₀ : ℕ}
    (k : G.Hidden) {n : ℕ} (hn : n ≤ s₀) : dhid G σ θ xs (unitDir s₀ k) n = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    have hne : ¬ (n = s₀ ∧ v = k) := fun h => by omega
    simp [dhid, ih (by omega), unitDir, hne]

variable (G) in
/-- **The total derivative of the output `y^o_{t+1}` with respect to the state `h_{s₀+1,k}`**:
the derivative at `ε = 0` of the output of the network in which this one state is replaced by
`σ(u_{s₀+1,k}) + ε` wherever it is used. -/
noncomputable def posPartial (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (k : G.Hidden)
    (s₀ t : ℕ) (o : G.Output) : ℝ :=
  deriv (fun ε => outAdd G σ θ xs (unitDir s₀ k) ε t o) 0

theorem posPartial_eq {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (k : G.Hidden) (s₀ t : ℕ) (o : G.Output) :
    posPartial G σ θ xs k s₀ t o
      = ∑ v : G.Hidden, Graph.weight (eta θ) v o * dhid G σ θ xs (unitDir s₀ k) (t + 1) v :=
  (hasDerivAt_outAdd hd θ xs _ t o).deriv

/-- A state after the output time does not influence the output. -/
theorem posPartial_eq_zero_of_lt {σ : ℝ → ℝ} (hd : Differentiable ℝ σ) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (k : G.Hidden) {s₀ t : ℕ} (h : t < s₀) (o : G.Output) :
    posPartial G σ θ xs k s₀ t o = 0 := by
  rw [posPartial_eq hd, dhid_unitDir_of_le σ θ xs k (by omega)]
  simp

/-! ### The derivative along `ζ_k` -/

/-- The direction `Δ(u_{s+1,k}) e_k`. -/
noncomputable def defectDir (σ : ℝ → ℝ) (p q r : ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (k : G.Hidden) : ℕ → G.Hidden → ℝ :=
  fun s v => if v = k then defect σ p q r (preR G σ θ xs s k) else 0

theorem defectDir_eq_sum (σ : ℝ → ℝ) (p q r : ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ)
    (k : G.Hidden) (n : ℕ) {s : ℕ} (hs : s < n) :
    defectDir σ p q r θ xs k s = fun v =>
      ∑ s₀ ∈ range n, defect σ p q r (preR G σ θ xs s₀ k) * unitDir s₀ k s v := by
  funext v
  simp only [defectDir, unitDir, mul_ite, mul_one, mul_zero]
  by_cases hv : v = k
  · simp [hv, hs]
  · simp [hv]

/-- With one hidden layer, the feedforward pre-activation `U x + b` of a hidden neuron moves
along `ζ_k` by `[v = k] (p u_k + q)`, for any activation. -/
theorem hasDerivAt_gpre_line {σ : ℝ → ℝ} (p q r : ℝ) (hd : Differentiable ℝ σ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (x : G.Input → ℝ) (v : G.Hidden) :
    HasDerivAt (fun τ : ℝ => G.pre σ (eta (θ + τ • zeta p q r k θ)) x v)
      (if v = k then p * G.pre σ (eta θ) x k + q else 0) 0 := by
  have hx : x ∈ G.admissible σ ∅ (eta θ) := by simp [Graph.admissible]
  have h := Drift.hasDerivAt_pre_line_defect p q r (fun z _ => hd z) k.2.1 hbias hx (v : V)
  have h0 : actPartial G σ (eta θ) x k.1 v = 0 := by
    rw [actPartial_eq (fun z _ => hd z) hx]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hav : G.adj a v
    · have hin := hG a v v.2 hav
      have hak : a ≠ k.1 := fun h => not_isInput_of_isHidden k.2 (h ▸ hin)
      simp [hav, hin, hak]
    · simp [hav]
  rw [h0, mul_zero, add_zero] at h
  simp only [eta_line]
  convert h using 2
  simp [Subtype.ext_iff]

/-- **The states along the line `τ ↦ θ + τ ζ_k(θ)`, for any activation**: `h_s` has the
derivative `[v = k] r h_{s,k} + ḣ_s` at `τ = 0`, where `ḣ` is the derivative of the forward pass
perturbed in the direction `Δ(u_{s+1,k}) e_k`. Under property (H) this is
`Recurrent.hasDerivAt_hid_line`. -/
theorem hasDerivAt_hid_line_defect {σ : ℝ → ℝ} (p q r : ℝ) (hd : Differentiable ℝ σ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (n : ℕ) (v : G.Hidden) :
    HasDerivAt (fun τ : ℝ => hid G σ (θ + τ • zeta p q r k θ) xs n v)
      ((if v = k then r * hid G σ θ xs n k else 0)
        + dhid G σ θ xs (defectDir σ p q r θ xs k) n v) 0 := by
  induction n generalizing v with
  | zero =>
    simp only [hid_zero, mul_zero, ite_self, zero_add]
    exact hasDerivAt_const _ _
  | succ n ih =>
    set D := defectDir σ p q r θ xs k
    have hW : ∀ j, HasDerivAt (fun τ : ℝ => (θ + τ • zeta p q r k θ) (Sum.inr (v, j)))
        (zetaW p r k θ (v, j)) 0 := by
      intro j
      simp only [inr_line]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (zetaW p r k θ (v, j))).const_add
        (θ (Sum.inr (v, j)))
    have hsum := (HasDerivAt.fun_sum (u := univ) fun j _ => (hW j).mul (ih j)).add
      (hasDerivAt_gpre_line p q r hd hG hbias θ (xs n) v)
    have hu : HasDerivAt (fun τ : ℝ => preR G σ (θ + τ • zeta p q r k θ) xs n v)
        ((if v = k then p * preR G σ θ xs n k + q else 0)
          + ∑ j, θ (Sum.inr (v, j)) * dhid G σ θ xs D n j) 0 := by
      refine hsum.congr_deriv ?_
      have hz : ∀ j, zetaW p r k θ (v, j) = (if v = k then p * θ (Sum.inr (v, j)) else 0)
          + (if j = k then -(r * θ (Sum.inr (v, j))) else 0) := fun j => rfl
      simp only [hz, add_mul, mul_add, sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte, zero_smul, add_zero]
      by_cases hvk : v = k
      · subst hvk
        simp only [↓reduceIte, preR]
        have : ∑ i : G.Hidden, p * θ (Sum.inr (v, i)) * hid G σ θ xs n i
            = p * ∑ i : G.Hidden, θ (Sum.inr (v, i)) * hid G σ θ xs n i := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [this]; ring
      · simp only [hvk, ↓reduceIte, sum_const_zero]
        ring
    have h2 := (hd (preR G σ θ xs n v)).hasDerivAt.comp_of_eq (0 : ℝ) hu (by simp)
    refine h2.congr_deriv ?_
    simp only [dhid, D, defectDir, hid_succ]
    by_cases hvk : v = k
    · subst hvk
      simp only [↓reduceIte, defect]
      ring
    · simp [hvk]

/-- The output `y_{t+1}` along the line `τ ↦ θ + τ ζ_k(θ)`. -/
theorem hasDerivAt_out_line_defect {σ : ℝ → ℝ} (p q r : ℝ) (hd : Differentiable ℝ σ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) (t : ℕ) (o : G.Output) :
    HasDerivAt (fun τ : ℝ => out G σ (θ + τ • zeta p q r k θ) xs t o)
      (∑ v : G.Hidden, Graph.weight (eta θ) v o
        * dhid G σ θ xs (defectDir σ p q r θ xs k) (t + 1) v) 0 := by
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
    (hw v).mul (hasDerivAt_hid_line_defect p q r hd hG hbias θ xs (t + 1) v)).add hb
  refine hsum.congr_deriv ?_
  have hbz : Graph.bias gz o = 0 := by
    simp only [gz, Graph.bias_zeta, output_ne_hidden o k, ↓reduceIte]
  have hwz : ∀ v : G.Hidden, Graph.weight gz v o
      = if v = k then -(r * Graph.weight (eta θ) v o) else 0 := by
    intro v
    simp only [gz, Graph.weight_zeta, output_ne_hidden o k, ↓reduceIte, zero_add,
      Subtype.ext_iff]
  simp only [hbz, hwz, ite_mul, zero_mul, mul_add, mul_ite, mul_zero, sum_add_distrib,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte, add_zero, zero_smul]
  ring

/-- The derivative of the output along `ζ_k` as a sum over the times `s < n`, for any `n` beyond
the output time. -/
theorem sum_weight_dhid_defectDir {σ : ℝ → ℝ} (p q r : ℝ) (hd : Differentiable ℝ σ)
    (θ : RParam G) (xs : ℕ → G.Input → ℝ) (k : G.Hidden) {t n : ℕ} (hn : t + 1 ≤ n)
    (o : G.Output) :
    ∑ v : G.Hidden, Graph.weight (eta θ) v o * dhid G σ θ xs (defectDir σ p q r θ xs k) (t + 1) v
      = ∑ s ∈ range n, posPartial G σ θ xs k s t o * defect σ p q r (preR G σ θ xs s k) := by
  rw [dhid_congr σ θ xs fun s hs => defectDir_eq_sum σ p q r θ xs k n (by omega), dhid_lincomb]
  simp only [posPartial_eq hd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Lemma `arch-lem:shared` for a hidden unit of a recurrent layer.** Let the feedforward part
have one hidden layer, let `σ` be differentiable, and let the hidden unit `k` be biased or
`q = 0`. Then for every time `t`, every input sequence and every output `o`,
`⟨ζ_k(θ), ∇_θ y^o_{t+1}⟩ = ∑_{s ≤ t} (∂y^o_{t+1}/∂h_{s+1,k}) Δ(u_{s+1,k})`, the sum over the
times at which the unit is used before `y_{t+1}`, with `Δ(z) = (p z + q) σ'(z) - r σ(z)`. -/
theorem inner_zeta_field_eq {σ : ℝ → ℝ} (p q r : ℝ) (hd : Differentiable ℝ σ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (t : ℕ) (xs : ℕ → G.Input → ℝ) (o : G.Output) :
    ⟪zeta p q r k θ, (family G σ).field θ (t, xs) o⟫
      = ∑ s ∈ range (t + 1),
          posPartial G σ θ xs k s t o * defect σ p q r (preR G σ θ xs s k) :=
  (inner_gradient_eq_of_hasDerivAt_line (differentiable_out hd xs t o θ)
    (hasDerivAt_out_line_defect p q r hd hG hbias θ xs t o)).trans
    (sum_weight_dhid_defectDir p q r hd θ xs k le_rfl o)

/-! ### A function of the outputs -/

variable (G) in
/-- **The total derivative of a function `g` of the outputs `y_1, …, y_T` with respect to the
state `h_{s₀+1,k}`**: the derivative at `ε = 0` of `g` at the outputs of the network in which this
one state is replaced by `σ(u_{s₀+1,k}) + ε` wherever it is used. -/
noncomputable def gPartial (σ : ℝ → ℝ) (θ : RParam G) (xs : ℕ → G.Input → ℝ) (k : G.Hidden)
    (s₀ : ℕ) {T : ℕ} (g : (Fin T → G.Output → ℝ) → ℝ) : ℝ :=
  deriv (fun ε => g fun t o => outAdd G σ θ xs (unitDir s₀ k) ε t o) 0

/-- **Lemma `arch-lem:shared` for a hidden unit of a recurrent layer, for a function of the
outputs.** Let the feedforward part have one hidden layer, let `σ` be differentiable, let the
hidden unit `k` be biased or `q = 0`, and let `g` be a function of the outputs `y_1, …, y_T`,
differentiable at the outputs of the network. Then
`⟨ζ_k(θ), ∇_θ g(y_1, …, y_T)⟩ = ∑_{s < T} (∂g/∂h_{s+1,k}) Δ(u_{s+1,k})`, the sum over the times
at which the unit is used, where `∂g/∂h_{s+1,k}` is the total derivative of `g` with respect to
the state of the unit at the time `s + 1` (`gPartial`). -/
theorem inner_zeta_gradient_comp {σ : ℝ → ℝ} (p q r : ℝ) (hd : Differentiable ℝ σ)
    (hG : HiddenOfInput G) {k : G.Hidden} (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G)
    (xs : ℕ → G.Input → ℝ) {T : ℕ} {g : (Fin T → G.Output → ℝ) → ℝ}
    (hg : DifferentiableAt ℝ g fun t o => out G σ θ xs t o) :
    ⟪zeta p q r k θ, ∇ (fun θ' : RParam G => g fun t o => out G σ θ' xs t o) θ⟫
      = ∑ s ∈ range T, gPartial G σ θ xs k s g * defect σ p q r (preR G σ θ xs s k) := by
  set Y : Fin T → G.Output → ℝ := fun t o => out G σ θ xs t o
  set P : ℕ → Fin T → G.Output → ℝ := fun s t o => posPartial G σ θ xs k s t o
  have hY : ∀ θ' : RParam G, DifferentiableAt ℝ (fun θ'' : RParam G =>
      (fun t o => out G σ θ'' xs t o : Fin T → G.Output → ℝ)) θ' := fun θ' =>
    differentiableAt_pi.mpr fun t => differentiableAt_pi.mpr fun o =>
      differentiable_out hd xs t o θ'
  have hpi : HasDerivAt (fun τ : ℝ =>
      (fun t o => out G σ (θ + τ • zeta p q r k θ) xs t o : Fin T → G.Output → ℝ))
      (∑ s ∈ range T, defect σ p q r (preR G σ θ xs s k) • P s) 0 := by
    refine hasDerivAt_pi.mpr fun t => hasDerivAt_pi.mpr fun o => ?_
    have h := hasDerivAt_out_line_defect p q r hd hG hbias θ xs t o
    rw [sum_weight_dhid_defectDir p q r hd θ xs k (Nat.succ_le_of_lt t.2) o] at h
    convert h using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hg' : HasFDerivAt g (fderiv ℝ g Y)
      (fun t o => out G σ (θ + (0 : ℝ) • zeta p q r k θ) xs t o) := by
    simpa using hg.hasFDerivAt
  have hline := hg'.comp_hasDerivAt (0 : ℝ) hpi
  refine (inner_gradient_eq_of_hasDerivAt_line ((hg.comp θ (hY θ))) hline).trans ?_
  have hgP : ∀ s, gPartial G σ θ xs k s g = fderiv ℝ g Y (P s) := by
    intro s
    have hpi' : HasDerivAt (fun ε : ℝ =>
        (fun t o => outAdd G σ θ xs (unitDir s k) ε t o : Fin T → G.Output → ℝ)) (P s) 0 :=
      hasDerivAt_pi.mpr fun t => hasDerivAt_pi.mpr fun o => by
        have := hasDerivAt_outAdd hd θ xs (unitDir s k) t o
        rw [← posPartial_eq hd] at this
        exact this
    have hg'' : HasFDerivAt g (fderiv ℝ g Y)
        (fun t o => outAdd G σ θ xs (unitDir s k) 0 t o : Fin T → G.Output → ℝ) := by
      simpa [outAdd_zero] using hg.hasFDerivAt
    exact (hg''.comp_hasDerivAt (0 : ℝ) hpi').deriv
  simp only [map_sum, map_smul, smul_eq_mul, hgP]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- Under property (H), `inner_zeta_field_eq` gives back `Recurrent.inner_zeta_field`. -/
theorem inner_zeta_field_eq_zero {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    (hd : Differentiable ℝ σ) (hG : HiddenOfInput G) {k : G.Hidden}
    (hbias : G.biased k.1 ∨ q = 0) (θ : RParam G) (t : ℕ) (xs : ℕ → G.Input → ℝ)
    (o : G.Output) : ⟪zeta p q r k θ, (family G σ).field θ (t, xs) o⟫ = 0 := by
  rw [inner_zeta_field_eq p q r hd hG hbias θ t xs o]
  exact Finset.sum_eq_zero fun s _ => by rw [defect_eq_zero hσ (hd _), mul_zero]

end SharedRec

end Appendix

end ConservationLaws
