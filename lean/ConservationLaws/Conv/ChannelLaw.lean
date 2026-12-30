/-
One conservation law per hidden channel of a convolutional network.
Paper: Proposition `prop:shared`.

For the channel `c` of the hidden level `m + 1` (`m < L`) the vector `ζ_{m,c}(θ)` has the entries
`p K_m[c, d', τ]` at the incoming kernel, `p b^{m+1}_c + q` at the bias of the channel and
`-r K_{m+1}[d'', c, τ]` at the outgoing kernel, and
`Λ_{m,c}(θ) = p/2 (|K_m[c,:,:]|² + (b^{m+1}_c)²) + q b^{m+1}_c - r/2 |K_{m+1}[:,c,:]|²`,
with `∇Λ_{m,c} = ζ_{m,c}`. If `σ` has property (H), and the network has biases or `q = 0`, then
`Λ_{m,c}` is a conservation law on the whole parameter space.

The proof follows the argument of the paper with derivatives along the line `t ↦ θ + t ζ`:
since the kernel and the bias are shared over the positions, every pre-activation of the
channel `c` changes at the rate `p u + q`, so every activation of the channel changes at the
rate `r a` by (H); the per-channel linear maps carry this into the rate `r (A a)`, which the
rate `-r K` of the outgoing kernel cancels; all other pre-activations have rate `0`
(`hasDerivAt_pre_line`, by induction over the levels).

Only the linearity of the per-channel maps is used. They cannot be affine: if a channel is
padded with a nonzero constant, the outgoing kernel entries which meet the constant change at
the rate `-r K` while the constant does not, and `Λ_{m,c}` is in general not conserved.
-/
import ConservationLaws.Conv.Model
import ConservationLaws.PropertyH
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

namespace Arch

variable {N : Arch} {wb : Prop}

/-! ### The vector field `ζ_{m,c}` and the function `Λ_{m,c}` -/

/-- The coefficients of the quadratic part of `Λ_{m,c}`: `p` at the incoming kernel and the
bias of the channel `c` of level `m + 1`, `-r` at its outgoing kernel. -/
noncomputable def wcoef (p r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) : N.Index wb → ℝ
  | Sum.inl ⟨n, d, d', _⟩ => (if n.1 = m ∧ d.1 = c.1 then p else 0)
      + (if n.1 = m + 1 ∧ d'.1 = c.1 then -r else 0)
  | Sum.inr ⟨⟨n, d⟩, _⟩ => if n.1 = m ∧ d.1 = c.1 then p else 0

/-- The coefficients of the linear part of `Λ_{m,c}`: `q` at the bias of the channel. -/
noncomputable def bcoef (q : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) : N.Index wb → ℝ
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨n, d⟩, _⟩ => if n.1 = m ∧ d.1 = c.1 then q else 0

/-- **The vector `ζ_{m,c}(θ)`** for the channel `c` of the hidden level `m + 1`:
`p K_m[c, d', τ]` at the incoming kernel, `p b^{m+1}_c + q` at the bias of the channel (if the
network has biases), `-r K_{m+1}[d'', c, τ]` at the outgoing kernel, and zero elsewhere. -/
noncomputable def zeta (p q r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) (θ : N.Param wb) :
    N.Param wb :=
  WithLp.toLp 2 fun i => wcoef p r m c i * θ i + bcoef q m c i

/-- **The function `Λ_{m,c}`** (Proposition `prop:shared`):
`Λ_{m,c}(θ) = p/2 (∑_{d',τ} K_m[c,d',τ]² + (b^{m+1}_c)²) + q b^{m+1}_c - r/2 ∑_{d'',τ} K_{m+1}[d'',c,τ]²`.
Without biases the terms in `b^{m+1}_c` are absent (`bias θ m c = 0`). -/
noncomputable def Lambda (p q r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) (θ : N.Param wb) : ℝ :=
  p / 2 * (∑ d', ∑ τ, kern θ m c d' τ ^ 2 + bias θ m c ^ 2) + q * bias θ m c
    - r / 2 * ∑ d'', ∑ τ, kern θ (m + 1) d'' c τ ^ 2

theorem kern_zeta (p q r : ℝ) (m : ℕ) (c : Fin (N.C (m + 1))) (θ : N.Param wb) (n : ℕ)
    (d : Fin (N.C (n + 1))) (d' : Fin (N.C n)) (τ : N.T n) :
    kern (zeta p q r m c θ) n d d' τ
      = (if n = m ∧ d.1 = c.1 then p * kern θ n d d' τ else 0)
        + (if n = m + 1 ∧ d'.1 = c.1 then -(r * kern θ n d d' τ) else 0) := by
  by_cases h : n < N.L + 1
  · simp only [kern, h, ↓reduceDIte, zeta, WithLp.ofLp_toLp, wcoef, bcoef]
    split_ifs <;> ring
  · simp [kern, h]

theorem bias_zeta (p q r : ℝ) {m : ℕ} (hm : m < N.L + 1) (c : Fin (N.C (m + 1)))
    (θ : N.Param wb) (n : ℕ) (d : Fin (N.C (n + 1))) :
    bias (zeta p q r m c θ) n d
      = if n = m ∧ d.1 = c.1 then (if wb then p * bias θ n d + q else 0) else 0 := by
  by_cases hwb : wb
  · by_cases hn : n < N.L + 1
    · simp only [bias, hn, hwb, and_self, ↓reduceDIte, ↓reduceIte, zeta, WithLp.ofLp_toLp,
        wcoef, bcoef]
      split_ifs <;> ring
    · have : ¬ (n = m ∧ d.1 = c.1) := fun h => hn (h.1 ▸ hm)
      simp [bias, hn, this]
  · simp [bias, hwb]

/-- Summing over the incoming kernel of the channel `c` of level `m + 1`. -/
theorem sum_wIdx_in {m : ℕ} (hm : m < N.L + 1) (c : Fin (N.C (m + 1))) (F : N.WIdx → ℝ) :
    ∑ i : N.WIdx, (if i.1.1 = m ∧ i.2.1.1 = c.1 then F i else 0)
      = ∑ d', ∑ τ, F ⟨⟨m, hm⟩, c, d', τ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨m, hm⟩ : Fin (N.L + 1))]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · rw [Fintype.sum_prod_type]
      simp
    · intro d _ hd
      refine sum_eq_zero fun _ _ => ?_
      simp [Fin.val_inj, hd]
    · simp
  · intro n _ hn
    refine sum_eq_zero fun _ _ => ?_
    have : n.1 ≠ m := fun h => hn (Fin.ext h)
    simp [this]
  · simp

/-- Summing over the outgoing kernel of the channel `c` of level `m + 1`. -/
theorem sum_wIdx_out {m : ℕ} (hm : m + 1 < N.L + 1) (c : Fin (N.C (m + 1)))
    (F : N.WIdx → ℝ) :
    ∑ i : N.WIdx, (if i.1.1 = m + 1 ∧ i.2.2.1.1 = c.1 then F i else 0)
      = ∑ d'', ∑ τ, F ⟨⟨m + 1, hm⟩, d'', c, τ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨m + 1, hm⟩ : Fin (N.L + 1))]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun d'' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
    · simp
    · intro d' _ hd'
      refine sum_eq_zero fun _ _ => ?_
      have : d'.1 ≠ c.1 := fun h => hd' (Fin.ext h)
      simp [this]
    · simp
  · intro n _ hn
    refine sum_eq_zero fun _ _ => ?_
    have : n.1 ≠ m + 1 := fun h => hn (Fin.ext h)
    simp [this]
  · simp

/-- `Λ_{m,c}` is the separable quadratic function with the coefficients `wcoef`, `bcoef`. -/
theorem Lambda_eq_sum (p q r : ℝ) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1)))
    (θ : N.Param wb) :
    Lambda p q r m c θ = ∑ i, (wcoef p r m c i / 2 * θ i ^ 2 + bcoef q m c i * θ i) := by
  have hm1 : m < N.L + 1 := by omega
  have hm2 : m + 1 < N.L + 1 := by omega
  rw [Fintype.sum_sum_type]
  have hW : ∑ i : N.WIdx, (wcoef (wb := wb) p r m c (Sum.inl i) / 2 * θ (Sum.inl i) ^ 2
      + bcoef (wb := wb) q m c (Sum.inl i) * θ (Sum.inl i))
      = p / 2 * ∑ d', ∑ τ, kern θ m c d' τ ^ 2
        - r / 2 * ∑ d'', ∑ τ, kern θ (m + 1) d'' c τ ^ 2 := by
    have hterm : ∀ i : N.WIdx, wcoef (wb := wb) p r m c (Sum.inl i) / 2 * θ (Sum.inl i) ^ 2
        + bcoef (wb := wb) q m c (Sum.inl i) * θ (Sum.inl i)
        = (if i.1.1 = m ∧ i.2.1.1 = c.1 then p / 2 * θ (Sum.inl i) ^ 2 else 0)
          + (if i.1.1 = m + 1 ∧ i.2.2.1.1 = c.1 then -(r / 2 * θ (Sum.inl i) ^ 2) else 0) := by
      rintro ⟨n, d, d', τ⟩
      simp only [wcoef, bcoef]
      split_ifs <;> ring
    simp only [hterm, sum_add_distrib, sum_wIdx_in hm1, sum_wIdx_out hm2, sum_neg_distrib,
      mul_sum, kern, hm1, hm2, ↓reduceDIte]
    ring
  rw [hW]
  by_cases hwb : wb
  · have hB : ∑ i : N.BIdx wb, (wcoef (wb := wb) p r m c (Sum.inr i) / 2 * θ (Sum.inr i) ^ 2
        + bcoef (wb := wb) q m c (Sum.inr i) * θ (Sum.inr i))
        = p / 2 * bias θ m c ^ 2 + q * bias θ m c := by
      rw [Finset.sum_eq_single (⟨⟨⟨m, hm1⟩, c⟩, hwb⟩ : N.BIdx wb)]
      · simp [wcoef, bcoef, bias, hm1, hwb]
      · rintro ⟨⟨n, d⟩, h⟩ _ hne
        have hP : ¬ (n.1 = m ∧ d.1 = c.1) := by
          rintro ⟨h1, h2⟩
          apply hne
          have e1 : n = ⟨m, hm1⟩ := Fin.ext h1
          subst e1
          have e2 : d = c := Fin.ext h2
          subst e2
          rfl
        simp [wcoef, bcoef, hP]
      · simp
    rw [hB, Lambda]
    ring
  · have : IsEmpty (N.BIdx wb) := ⟨fun i => hwb i.2⟩
    simp [Lambda, bias_of_not θ hwb]

/-- **`∇Λ_{m,c} = ζ_{m,c}`**. -/
theorem hasGradientAt_Lambda (p q r : ℝ) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1)))
    (θ : N.Param wb) : HasGradientAt (Lambda p q r m c) (zeta p q r m c θ) θ := by
  have h : Lambda (wb := wb) p q r m c = fun θ =>
      ∑ i, (wcoef p r m c i / 2 * θ i ^ 2 + bcoef q m c i * θ i) :=
    funext fun θ => Lambda_eq_sum p q r hm c θ
  rw [h]
  exact EuclideanSpace.hasGradientAt_separableQuadratic _ _ θ

theorem gradient_Lambda (p q r : ℝ) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1)))
    (θ : N.Param wb) : ∇ (Lambda p q r m c) θ = zeta p q r m c θ :=
  (hasGradientAt_Lambda p q r hm c θ).gradient

/-- `Λ_{m,c}` is a polynomial in the parameters, in particular smooth. -/
theorem contDiff_Lambda (p q r : ℝ) {m : ℕ} (hm : m < N.L) (c : Fin (N.C (m + 1)))
    {k : WithTop ℕ∞} : ContDiff ℝ k (Lambda (wb := wb) p q r m c) := by
  have h : Lambda (wb := wb) p q r m c = fun θ =>
      ∑ i, (wcoef p r m c i / 2 * θ i ^ 2 + bcoef q m c i * θ i) :=
    funext fun θ => Lambda_eq_sum p q r hm c θ
  rw [h]
  refine ContDiff.sum fun i _ => ?_
  have hc : ContDiff ℝ k (fun θ : N.Param wb => θ i) :=
    (EuclideanSpace.proj i : N.Param wb →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (hc.pow 2)).add (contDiff_const.mul hc)

/-! ### The infinitesimal symmetry -/

/-- **One layer along the line `t ↦ θ + t ζ_{m,c}(θ)`.** If the activations of level `n` change
at the rate `r a` in the channel `c` of level `m + 1 = n` and at the rate `0` in the other
channels, then the pre-activations of level `n + 1` change at the rate `p u + q` in the channel
`c` if `n = m`, and at the rate `0` otherwise. Only the linearity of the maps `A n d'` is used. -/
theorem hasDerivAt_layer_line (p q r : ℝ) {m : ℕ} (hm : m < N.L + 1) (c : Fin (N.C (m + 1)))
    (hbias : wb ∨ q = 0) (θ : N.Param wb) (n : ℕ) {F : ℝ → Fin (N.C n) → N.S n → ℝ}
    {a : Fin (N.C n) → N.S n → ℝ} (hF0 : F 0 = a)
    (hF : ∀ d' s', HasDerivAt (fun t : ℝ => F t d' s')
      (if n = m + 1 ∧ d'.1 = c.1 then r * a d' s' else 0) 0)
    (d : Fin (N.C (n + 1))) (s : N.S (n + 1)) :
    HasDerivAt (fun t : ℝ => layer (θ + t • zeta p q r m c θ) n (F t) d s)
      (if n = m ∧ d.1 = c.1 then p * layer θ n a d s + q else 0) 0 := by
  set ζ := zeta (wb := wb) p q r m c θ with hζ
  have hterm : ∀ d' τ, HasDerivAt
      (fun t : ℝ => kern (θ + t • ζ) n d d' τ * N.A n d' (F t d') (s, τ))
      (kern ζ n d d' τ * N.A n d' (a d') (s, τ)
        + kern θ n d d' τ * (if n = m + 1 ∧ d'.1 = c.1 then r * N.A n d' (a d') (s, τ) else 0))
      0 := by
    intro d' τ
    have hk : HasDerivAt (fun t : ℝ => kern (θ + t • ζ) n d d' τ) (kern ζ n d d' τ) 0 := by
      simp only [kern_add_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (kern ζ n d d' τ)).const_add
        (kern θ n d d' τ)
    have hA := LinearMap.hasDerivAt_comp_apply (N.A n d') (fun s' => hF d' s') (s, τ)
    have hA' : N.A n d' (fun s' => if n = m + 1 ∧ d'.1 = c.1 then r * a d' s' else 0) (s, τ)
        = if n = m + 1 ∧ d'.1 = c.1 then r * N.A n d' (a d') (s, τ) else 0 := by
      by_cases h : n = m + 1 ∧ d'.1 = c.1
      · have : (fun s' => if n = m + 1 ∧ d'.1 = c.1 then r * a d' s' else 0) = r • a d' := by
          funext s'; simp [h]
        rw [this, map_smul]
        simp [h]
      · have : (fun s' => if n = m + 1 ∧ d'.1 = c.1 then r * a d' s' else 0) = 0 := by
          funext s'; simp [h]
        rw [this, map_zero]
        simp [h]
    rw [hA'] at hA
    have := hk.fun_mul hA
    simpa [hF0] using this
  have hb : HasDerivAt (fun t : ℝ => bias (θ + t • ζ) n d) (bias ζ n d) 0 := by
    simp only [bias_add_smul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (bias ζ n d)).const_add (bias θ n d)
  have hsum := (HasDerivAt.fun_sum fun d' (_ : d' ∈ (univ : Finset _)) =>
    HasDerivAt.fun_sum fun τ (_ : τ ∈ (univ : Finset _)) => hterm d' τ).add hb
  refine hsum.congr_deriv ?_
  have hcancel : ∀ d' τ, kern ζ n d d' τ * N.A n d' (a d') (s, τ)
      + kern θ n d d' τ * (if n = m + 1 ∧ d'.1 = c.1 then r * N.A n d' (a d') (s, τ) else 0)
      = if n = m ∧ d.1 = c.1 then p * (kern θ n d d' τ * N.A n d' (a d') (s, τ)) else 0 := by
    intro d' τ
    rw [hζ, kern_zeta]
    split_ifs <;> ring
  simp only [hcancel]
  by_cases hP : n = m ∧ d.1 = c.1
  · simp only [hP, and_self, ↓reduceIte, ← mul_sum]
    have hbz : bias ζ n d = p * bias θ n d + q := by
      rw [hζ, bias_zeta p q r hm c θ n d]
      simp only [hP, and_self, ↓reduceIte]
      rcases hbias with h | h
      · simp [h]
      · by_cases hwb : wb
        · simp [hwb]
        · simp [hwb, bias_of_not θ hwb, h]
    rw [hbz, layer]
    ring
  · have hbz : bias ζ n d = 0 := by
      rw [hζ, bias_zeta p q r hm c θ n d]
      simp [hP]
    simp [hP, hbz]

/-- **The pre-activations along the line `t ↦ θ + t ζ_{m,c}(θ)`.** Let `σ` have property (H), let
`c` be a channel of the hidden level `m + 1`, and let the network have biases or `q = 0`. At an
admissible input, every pre-activation of the channel `c` of level `m + 1` (at every position)
has the derivative `p u + q` at `t = 0`, and every other pre-activation of the levels
`1, …, L + 1` has the derivative `0`. -/
theorem hasDerivAt_pre_line {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) {θ : N.Param wb} {x : N.Input}
    (hx : x ∈ admissible N wb σ K θ) (n : ℕ) (hn : n ≤ N.L) (d : Fin (N.C (n + 1)))
    (s : N.S (n + 1)) :
    HasDerivAt (fun t : ℝ => pre σ (θ + t • zeta p q r m c θ) x n d s)
      (if n = m ∧ d.1 = c.1 then p * pre σ θ x n d s + q else 0) 0 := by
  have hm1 : m < N.L + 1 := by omega
  induction n with
  | zero =>
    refine hasDerivAt_layer_line p q r hm1 c hbias θ 0 (F := fun t => act σ _ x 0) (a := x)
      rfl (fun d' s' => ?_) d s
    simp only [act_zero, Nat.zero_ne_add_one, false_and, ↓reduceIte]
    exact hasDerivAt_const _ _
  | succ k ih =>
    refine hasDerivAt_layer_line p q r hm1 c hbias θ (k + 1)
      (F := fun t => act σ (θ + t • zeta p q r m c θ) x (k + 1)) (a := act σ θ x (k + 1))
      (by simp) (fun d' s' => ?_) d s
    simp only [act_succ]
    have hd := hK _ (hx k (by omega) d' s')
    have h := hd.hasDerivAt.comp_of_eq 0 (ih (by omega) d' s') (by simp)
    refine h.congr_deriv ?_
    by_cases hP : k = m ∧ d'.1 = c.1
    · simp only [hP, and_self, ↓reduceIte]
      have e := hσ.eqn _ hd
      linear_combination e
    · simp [hP]

/-- **The infinitesimal symmetry is orthogonal to the gradients of the outputs**: for a hidden
channel, an admissible input `x` and an output coordinate `o` (a channel and a position of the
last level), `⟨ζ_{m,c}(θ), ∇_θ f^o_θ(x)⟩ = 0`. -/
theorem inner_zeta_field {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) {θ : N.Param wb} {x : N.Input}
    (hx : x ∈ admissible N wb σ K θ) (o : N.Output) :
    ⟪zeta p q r m c θ, (family N wb σ K).field θ x o⟫ = 0 := by
  have h := hasDerivAt_pre_line hσ hK hm c hbias hx N.L le_rfl o.1 o.2
  have hne : ¬ (N.L = m ∧ o.1.1 = c.1) := fun h => by omega
  simp only [hne, ↓reduceIte] at h
  exact inner_gradient_eq_of_hasDerivAt_line (differentiableAt_pre hK hx N.L le_rfl o.1 o.2) h

/-- `ζ_{m,c}(θ) ∈ N(θ)` for every hidden channel, if the network has biases or `q = 0`. -/
theorem zeta_mem_kernel {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) (θ : N.Param wb) :
    zeta p q r m c θ ∈ (family N wb σ K).kernel θ :=
  fun _ hx o => inner_zeta_field hσ hK hm c hbias hx o

/-- **One law per hidden channel** (Proposition `prop:shared`). Let `σ` have property (H) with
`(p, q, r)`, and let the network have biases, or let `q = 0`. Then for every channel `c` of
every hidden level `m + 1` (`m < L`), `Λ_{m,c}` is a conservation law of the convolutional
network on the whole parameter space. -/
theorem isLaw_Lambda {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) (hbias : wb ∨ q = 0) :
    (family N wb σ K).IsLaw Set.univ (Lambda p q r m c) where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_Lambda p q r hm c).contDiffOn
  orth := fun θ _ x hx o => by
    rw [gradient_Lambda p q r hm c]
    exact inner_zeta_field hσ hK hm c hbias hx o

/-- Proposition `prop:shared`, case *with biases*. -/
theorem isLaw_Lambda_withBiases {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) :
    (family N True σ K).IsLaw Set.univ (Lambda p q r m c) :=
  isLaw_Lambda hσ hK hm c (Or.inl trivial)

/-- Proposition `prop:shared`, case *without biases*: if `σ` has property (H₀), every hidden
channel of a network without biases carries the law
`Λ_{m,c} = p/2 |K_m[c,:,:]|² - r/2 |K_{m+1}[:,c,:]|²`. -/
theorem isLaw_Lambda_withoutBiases {σ : ℝ → ℝ} {p r : ℝ} (hσ : PropertyH₀ σ p r) {K : Set ℝ}
    (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) {m : ℕ} (hm : m < N.L)
    (c : Fin (N.C (m + 1))) :
    (family N False σ K).IsLaw Set.univ (Lambda p 0 r m c) :=
  isLaw_Lambda hσ hK hm c (Or.inr rfl)

/-! ### Independence -/

theorem hidden_eq {h : N.Hidden} {m : ℕ} (hm : m < N.L) {c : Fin (N.C (m + 1))}
    (h1 : h.1.1 = m) (h2 : h.2.1 = c.1) : h = ⟨⟨m, hm⟩, c⟩ := by
  obtain ⟨⟨m', hm'⟩, c'⟩ := h
  simp only at h1
  subst h1
  have : c' = c := Fin.ext h2
  subst this
  rfl

/-- **Independence** (Proposition `prop:shared`). At every `θ` at which, for every hidden channel
`c` of a level `m + 1`, the numbers `p K_m[c, d', τ]` and (if the network has biases)
`p b^{m+1}_c + q` do not all vanish, the vectors `ζ_{m,c}(θ)` are linearly independent. -/
theorem linearIndependent_zeta (p q r : ℝ) (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, (∃ d' τ, p * kern θ h.1.1 h.2 d' τ ≠ 0)
      ∨ (wb ∧ p * bias θ h.1.1 h.2 + q ≠ 0)) :
    LinearIndependent ℝ fun h : N.Hidden => zeta p q r h.1.1 h.2 θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hi : ∀ i, ∑ h : N.Hidden, g h * (wcoef p r h.1.1 h.2 i * θ i + bcoef q h.1.1 h.2 i) = 0 := by
    intro i
    have := congrArg (fun ξ : N.Param wb => ξ i) hg
    simpa [zeta] using this
  suffices H : ∀ m (hm : m < N.L) (c : Fin (N.C (m + 1))), g ⟨⟨m, hm⟩, c⟩ = 0 by
    rintro ⟨⟨m, hm⟩, c⟩
    exact H m hm c
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm c
    have hm1 : m < N.L + 1 := by omega
    rcases hnd ⟨⟨m, hm⟩, c⟩ with ⟨d', τ, hne⟩ | ⟨hwb, hne⟩
    · have h1 := hi (Sum.inl ⟨⟨m, hm1⟩, c, d', τ⟩)
      rw [Finset.sum_eq_single (⟨⟨m, hm⟩, c⟩ : N.Hidden)] at h1
      · simp only [wcoef, bcoef] at h1
        simp only [and_self, ↓reduceIte, add_zero] at h1
        have h3 : (m = m + 1 ∧ d'.1 = c.1) = False := by simp
        simp only [h3, ite_false, add_zero] at h1
        have hk : kern θ m c d' τ = θ (Sum.inl ⟨⟨m, hm1⟩, c, d', τ⟩) := by simp [kern, hm1]
        rw [← hk] at h1
        exact (mul_eq_zero.mp h1).resolve_right hne
      · intro h _ hh
        by_cases hlow : m = h.1.1 + 1
        · rw [ih h.1.1 (by omega) h.1.2 h.2, zero_mul]
        · have hP : ¬ (m = h.1.1 ∧ c.1 = h.2.1) := fun hP =>
            hh (hidden_eq hm hP.1.symm hP.2.symm)
          simp [wcoef, bcoef, hP, hlow]
      · simp
    · have h1 := hi (Sum.inr ⟨⟨⟨m, hm1⟩, c⟩, hwb⟩)
      rw [Finset.sum_eq_single (⟨⟨m, hm⟩, c⟩ : N.Hidden)] at h1
      · simp only [wcoef, bcoef, and_self, ↓reduceIte] at h1
        have hb : bias θ m c = θ (Sum.inr ⟨⟨⟨m, hm1⟩, c⟩, hwb⟩) := by simp [bias, hm1, hwb]
        rw [← hb] at h1
        exact (mul_eq_zero.mp h1).resolve_right hne
      · intro h _ hh
        have hP : ¬ (m = h.1.1 ∧ c.1 = h.2.1) := fun hP =>
          hh (hidden_eq hm hP.1.symm hP.2.symm)
        simp [wcoef, bcoef, hP]
      · simp

/-- **Independence, by the outgoing kernels.** At every `θ` at which every hidden channel `c` of
a level `m + 1` has an outgoing kernel entry with `r K_{m+1}[d'', c, τ] ≠ 0`, the vectors
`ζ_{m,c}(θ)` are linearly independent. -/
theorem linearIndependent_zeta_of_out (p q r : ℝ) (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, ∃ d'' τ, r * kern θ (h.1.1 + 1) d'' h.2 τ ≠ 0) :
    LinearIndependent ℝ fun h : N.Hidden => zeta p q r h.1.1 h.2 θ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hi : ∀ i, ∑ h : N.Hidden, g h * (wcoef p r h.1.1 h.2 i * θ i + bcoef q h.1.1 h.2 i) = 0 := by
    intro i
    have := congrArg (fun ξ : N.Param wb => ξ i) hg
    simpa [zeta] using this
  suffices H : ∀ j m (hm : m < N.L) (c : Fin (N.C (m + 1))), N.L - m = j → g ⟨⟨m, hm⟩, c⟩ = 0 by
    rintro ⟨⟨m, hm⟩, c⟩
    exact H _ m hm c rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m hm c hj
    have hm2 : m + 1 < N.L + 1 := by omega
    obtain ⟨d'', τ, hne⟩ := hnd ⟨⟨m, hm⟩, c⟩
    have h1 := hi (Sum.inl ⟨⟨m + 1, hm2⟩, d'', c, τ⟩)
    rw [Finset.sum_eq_single (⟨⟨m, hm⟩, c⟩ : N.Hidden)] at h1
    · simp only [wcoef, bcoef] at h1
      have h3 : (m + 1 = m ∧ d''.1 = c.1) = False := by simp
      simp only [h3, zero_add, and_self, ↓reduceIte, add_zero] at h1
      have hk : kern θ (m + 1) d'' c τ = θ (Sum.inl ⟨⟨m + 1, hm2⟩, d'', c, τ⟩) := by
        simp [kern, hm2]
      rw [← hk] at h1
      have : g ⟨⟨m, hm⟩, c⟩ * (r * kern θ (m + 1) d'' c τ) = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_right hne
    · intro h _ hh
      by_cases hup : m + 1 = h.1.1
      · rw [ih (N.L - h.1.1) (by omega) h.1.1 h.1.2 h.2 rfl, zero_mul]
      · have hP : ¬ (m = h.1.1 ∧ c.1 = h.2.1) := fun hP =>
          hh (hidden_eq hm hP.1.symm hP.2.symm)
        simp [wcoef, bcoef, hup]
        intro h1 h2
        exact absurd ⟨h1, h2⟩ hP
    · simp

/-- **The laws `Λ_{m,c}` are independent** at the parameters of `linearIndependent_zeta`. -/
theorem linearIndependent_gradient_Lambda (p q r : ℝ) (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, (∃ d' τ, p * kern θ h.1.1 h.2 d' τ ≠ 0)
      ∨ (wb ∧ p * bias θ h.1.1 h.2 + q ≠ 0)) :
    LinearIndependent ℝ fun h : N.Hidden => ∇ (Lambda p q r h.1.1 h.2) θ := by
  have : (fun h : N.Hidden => ∇ (Lambda p q r h.1.1 h.2) θ)
      = fun h : N.Hidden => zeta p q r h.1.1 h.2 θ :=
    funext fun h => gradient_Lambda p q r h.1.2 h.2 θ
  rw [this]
  exact linearIndependent_zeta p q r θ hnd

/-- **`dim N(θ) ≥` the number of hidden channels**, at the parameters of
`linearIndependent_zeta`, if `σ` has property (H) and the network has biases or `q = 0`. -/
theorem card_hidden_le_finrank_kernel {σ : ℝ → ℝ} {p q r : ℝ} (hσ : PropertyH σ p q r)
    {K : Set ℝ} (hK : ∀ z, z ∉ K → DifferentiableAt ℝ σ z) (hbias : wb ∨ q = 0)
    (θ : N.Param wb)
    (hnd : ∀ h : N.Hidden, (∃ d' τ, p * kern θ h.1.1 h.2 d' τ ≠ 0)
      ∨ (wb ∧ p * bias θ h.1.1 h.2 + q ≠ 0)) :
    Fintype.card N.Hidden ≤ Module.finrank ℝ ((family N wb σ K).kernel θ) := by
  have hli := linearIndependent_zeta p q r θ hnd
  have hle : Submodule.span ℝ (Set.range fun h : N.Hidden => zeta p q r h.1.1 h.2 θ)
      ≤ (family N wb σ K).kernel θ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact zeta_mem_kernel hσ hK h.1.2 h.2 hbias θ
  have := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli] at this

end Arch

end Conv

end ConservationLaws
