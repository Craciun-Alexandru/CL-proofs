/-
**Proposition `prop:glue` (a), (b)** (Composition), sections/discussion.tex.

(a) The composition `f_θ = F_{L-1} ∘ ⋯ ∘ F_0` of `L` blocks (indexed from `0` here). The block
`F_k` maps the signals `ℝ^{n_k}` to `ℝ^{n_{k+1}}` and has its own parameter space `E_k`; the
parameter of `f` is `θ = (θ_0, …, θ_{L-1})` in the orthogonal sum of the `E_k`. A conservation
law of the block `F_k` is a conservation law of the family `(ϑ, y) ↦ F_k(ϑ, y)` with inputs
`y ∈ ℝ^{n_k}`.

(b) A family which depends on the matrices `A` and `B` only through the product `AB`.
-/
import ConservationLaws.Blocks.Linear
import ConservationLaws.Euclidean
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Glue

open scoped RealInnerProductSpace Gradient Topology
open Set

/-! ### (a) The laws of a block -/

section Chain

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
  [∀ k, CompleteSpace (E k)] {n : ℕ → ℕ} {L : ℕ}

/-- The signals between the blocks: `ℝ^{n_k}` before the block `F_k`. -/
abbrev Sig (n : ℕ → ℕ) (k : ℕ) : Type := EuclideanSpace ℝ (Fin (n k))

variable (E L) in
/-- The parameter space of the composition of `L` blocks: the orthogonal sum of the `E_k`. -/
abbrev ChainParam : Type _ := PiLp 2 fun k : Fin L => E k

/-- The signal after the first `k` blocks, `F_{k-1}(θ_{k-1}, ⋯ F_0(θ_0, x))`. -/
noncomputable def run (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1)) (θ : ChainParam E L)
    (x : Sig n 0) : (k : ℕ) → k ≤ L → Sig n k
  | 0, _ => x
  | k + 1, hk => F k (θ ⟨k, hk⟩) (run F θ x k (Nat.le_of_succ_le hk))

variable (L) in
/-- **The composition** `f_θ = F_{L-1} ∘ ⋯ ∘ F_0` of `L` blocks, a family with inputs
`x ∈ ℝ^{n_0}` and the `n_L` coordinates of the last signal as outputs. -/
noncomputable def chain (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1)) :
    Family (ChainParam E L) (Sig n 0) (Fin (n L)) where
  f θ x i := run F θ x L le_rfl i
  dom _ := univ

/-- **The block** `F_k` as a family: parameter `ϑ ∈ E_k`, inputs `y ∈ ℝ^{n_k}`, and the `n_{k+1}`
coordinates of `F_k(ϑ, y)` as outputs. -/
noncomputable def block (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1)) (k : ℕ) :
    Family (E k) (Sig n k) (Fin (n (k + 1))) where
  f ϑ y i := F k ϑ y i
  dom _ := univ

theorem inner_single_right (w : ChainParam E L) (ℓ : Fin L) (g : E ℓ) :
    ⟪w, PiLp.single 2 ℓ g⟫ = ⟪w ℓ, g⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single ℓ]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The gradient of `θ ↦ H(θ_ℓ)` is `∇H(θ_ℓ)` in the slot `ℓ`. -/
theorem gradient_comp_proj {ℓ : Fin L} {H : E ℓ → ℝ} {θ : ChainParam E L}
    (hH : DifferentiableAt ℝ H (θ ℓ)) :
    ∇ (fun θ' : ChainParam E L => H (θ' ℓ)) θ = PiLp.single 2 ℓ (∇ H (θ ℓ)) := by
  refine ext_inner_left ℝ fun w => ?_
  have h : fderiv ℝ (fun θ' : ChainParam E L => H (θ' ℓ)) θ
      = (fderiv ℝ H (θ ℓ)).comp (PiLp.proj (𝕜 := ℝ) 2 (fun k : Fin L => E k) ℓ) :=
    (hH.hasFDerivAt.comp θ (PiLp.proj (𝕜 := ℝ) 2 (fun k : Fin L => E k) ℓ).hasFDerivAt).fderiv
  rw [inner_gradient_eq_fderiv, h, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    ← inner_gradient_eq_fderiv, inner_single_right]

theorem single_apply_ne {ℓ : Fin L} (g : E ℓ) {k : ℕ} (hk : k < L) (hkℓ : k ≠ ℓ.val) :
    (PiLp.single 2 ℓ g : ChainParam E L) ⟨k, hk⟩ = 0 := by
  have : (⟨k, hk⟩ : Fin L) ≠ ℓ := fun e => hkℓ (congrArg Fin.val e)
  exact PiLp.single_eq_of_ne (β := fun k : Fin L => E k) 2 this g

/-- **Proposition `prop:glue` (a).** Let `f_θ = F_{L-1} ∘ ⋯ ∘ F_0`, where each block `F_k` is a
differentiable function of its own parameters `θ_k` and of its input. Every conservation law
`H` of a block `F_ℓ` on `U` gives the conservation law `θ ↦ H(θ_ℓ)` of `f` on
`{θ : θ_ℓ ∈ U}`. -/
theorem isLaw_chain (F : (k : ℕ) → E k → Sig n k → Sig n (k + 1))
    (hF : ∀ k, k < L → Differentiable ℝ fun p : E k × Sig n k => F k p.1 p.2)
    (ℓ : Fin L) {U : Set (E ℓ)} {H : E ℓ → ℝ} (hH : (block F ℓ).IsLaw U H) :
    (chain L F).IsLaw {θ | θ ℓ ∈ U} (fun θ => H (θ ℓ)) where
  isOpen := hH.isOpen.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun k : Fin L => E k) ℓ).continuous
  contDiffOn := hH.contDiffOn.comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun k : Fin L => E k) ℓ).contDiff.contDiffOn fun _ h => h
  orth := by
    intro θ hθ x _ i
    have hHd : DifferentiableAt ℝ H (θ ℓ) :=
      (hH.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hH.isOpen.mem_nhds hθ)
    rw [gradient_comp_proj hHd]
    set g := ∇ H (θ ℓ)
    set ζ : ChainParam E L := PiLp.single 2 ℓ g with hζ
    -- the blocks before `F_ℓ` do not move
    have hbefore : ∀ τ : ℝ, ∀ k (hk : k ≤ L), k ≤ ℓ.val → run F (θ + τ • ζ) x k hk = run F θ x k hk := by
      intro τ k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk hkℓ
        have hne := single_apply_ne (E := E) g (Nat.lt_of_succ_le hk) (by omega)
        show F k ((θ + τ • ζ) ⟨k, hk⟩) (run F (θ + τ • ζ) x k _)
          = F k (θ ⟨k, hk⟩) (run F θ x k _)
        rw [ih (Nat.le_of_succ_le hk) (by omega)]
        congr 1
        rw [PiLp.add_apply, PiLp.smul_apply, hζ, hne, smul_zero, add_zero]
    -- from `F_ℓ` on, the signal moves only to second order
    have hafter : ∀ k (hk : k ≤ L), ℓ.val + 1 ≤ k →
        HasDerivAt (fun τ : ℝ => run F (θ + τ • ζ) x k hk) 0 0 := by
      intro k
      induction k with
      | zero => intro _ h; omega
      | succ k ih =>
        intro hk hkℓ
        have hkL : k < L := Nat.lt_of_succ_le hk
        have hFd := hF k hkL
        by_cases hkeq : k = ℓ.val
        · -- the block `F_ℓ`
          subst hkeq
          set y := run F θ x ℓ.val (Nat.le_of_succ_le hk)
          have e : (fun τ : ℝ => run F (θ + τ • ζ) x (ℓ.val + 1) hk)
              = fun τ : ℝ => F ℓ.val (θ ℓ + τ • g) y := by
            funext τ
            show F ℓ.val ((θ + τ • ζ) ⟨ℓ.val, hk⟩) (run F (θ + τ • ζ) x ℓ.val _) = _
            rw [hbefore τ ℓ.val (Nat.le_of_succ_le hk) le_rfl]
            congr 1
            simp [hζ]
          rw [e]
          have hdϑ : DifferentiableAt ℝ (fun ϑ => F ℓ.val ϑ y) (θ ℓ) :=
            (hFd (θ ℓ, y)).comp (θ ℓ) (differentiableAt_id.prodMk (differentiableAt_const y))
          set D := fderiv ℝ (fun ϑ => F ℓ.val ϑ y) (θ ℓ)
          have hD : D g = 0 := by
            ext j
            have hj : DifferentiableAt ℝ (fun ϑ => F ℓ.val ϑ y j) (θ ℓ) :=
              (EuclideanSpace.proj j : Sig n (ℓ.val + 1) →L[ℝ] ℝ).differentiableAt.comp _ hdϑ
            have h1 : fderiv ℝ (fun ϑ => F ℓ.val ϑ y j) (θ ℓ) g = 0 := by
              rw [← inner_gradient_eq_fderiv]
              exact hH.orth (θ ℓ) hθ y (mem_univ _) j
            have h2 : fderiv ℝ (fun ϑ => F ℓ.val ϑ y j) (θ ℓ)
                = (EuclideanSpace.proj j : Sig n (ℓ.val + 1) →L[ℝ] ℝ).comp D :=
              ((EuclideanSpace.proj j : Sig n (ℓ.val + 1) →L[ℝ] ℝ).hasFDerivAt.comp _
                hdϑ.hasFDerivAt).fderiv
            rw [h2] at h1
            simpa using h1
          have hline : HasDerivAt (fun τ : ℝ => θ ℓ + τ • g) g 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add (θ ℓ)
          have h3 : HasFDerivAt (fun ϑ => F ℓ.val ϑ y) D (θ ℓ + (0 : ℝ) • g) := by
            simpa using hdϑ.hasFDerivAt
          have := h3.comp_hasDerivAt (0 : ℝ) hline
          rw [hD] at this
          exact this
        · -- a later block
          have hkℓ' : ℓ.val + 1 ≤ k := by omega
          have hne := single_apply_ne (E := E) g hkL hkeq
          have e : (fun τ : ℝ => run F (θ + τ • ζ) x (k + 1) hk)
              = fun τ : ℝ => F k (θ ⟨k, hkL⟩) (run F (θ + τ • ζ) x k (Nat.le_of_succ_le hk)) := by
            funext τ
            show F k ((θ + τ • ζ) ⟨k, hk⟩) _ = _
            congr 1
            rw [PiLp.add_apply, PiLp.smul_apply, hζ, hne, smul_zero, add_zero]
          rw [e]
          set z := run F θ x k (Nat.le_of_succ_le hk)
          have hdy : DifferentiableAt ℝ (fun y => F k (θ ⟨k, hkL⟩) y) z :=
            (hFd (θ ⟨k, hkL⟩, z)).comp z ((differentiableAt_const _).prodMk differentiableAt_id)
          have hz : run F (θ + (0 : ℝ) • ζ) x k (Nat.le_of_succ_le hk) = z := by simp [z]
          have h3 : HasFDerivAt (fun y => F k (θ ⟨k, hkL⟩) y)
              (fderiv ℝ (fun y => F k (θ ⟨k, hkL⟩) y) z)
              (run F (θ + (0 : ℝ) • ζ) x k (Nat.le_of_succ_le hk)) := by
            rw [hz]; exact hdy.hasFDerivAt
          have := h3.comp_hasDerivAt (0 : ℝ) (ih (Nat.le_of_succ_le hk) hkℓ')
          rw [map_zero] at this
          exact this
    by_cases hd : DifferentiableAt ℝ (fun θ' => (chain L F).f θ' x i) θ
    · refine inner_gradient_eq_of_hasDerivAt_line hd ?_
      have h1 := (EuclideanSpace.proj i : Sig n L →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hafter L le_rfl (Nat.succ_le_of_lt ℓ.2))
      rw [map_zero] at h1
      exact h1
    · have : ∇ (fun θ' => (chain L F).f θ' x i) θ = 0 := by
        rw [gradient, fderiv_zero_of_not_differentiableAt hd, map_zero]
      simp only [Family.field, this, inner_zero_right]

end Chain

/-! ### (b) Two consecutive linear maps -/

section Balance

variable {p q r : ℕ} {κ : Type*} [Fintype κ]

open Blocks
open scoped Matrix

/-- **Proposition `prop:glue` (b).** Suppose that a block ends with a linear map `y = uA` of
its signals `u` (`A` of size `p × q`) and that the next block uses `y` only through `yB` (`B` of
size `q × r`), so that the network depends on `(A, B)` only through `AB`. Then every entry of
`AᵀA - BBᵀ` is a conservation law. -/
theorem isLaw_balance {X ι : Type*} (F : Family (LinParam p q r κ) X ι)
    (hF : ∀ θ θ' x, matA θ * matB θ = matA θ' * matB θ' → rest θ = rest θ' →
      F.f θ x = F.f θ' x)
    (j l : Fin q) : F.IsLaw univ (balance j l) :=
  Blocks.isLaw_balance F hF j l

/-- **Proposition `prop:glue` (b), the network `x ↦ Φ(ϑ, x, u(ϑ, x) A B)`.** The signals
`u(ϑ, x)` (an `m × p` matrix, one row per token or sample) are mapped to `y = uA`, and the rest
of the network uses `y` only through `yB`; `Φ` and `u` are arbitrary functions of the further
parameters `ϑ` and the input. Every entry of `AᵀA - BBᵀ` is a conservation law. -/
theorem isLaw_balance_mul {X ι : Type*} {m : ℕ} (u : (κ → ℝ) → X → Matrix (Fin m) (Fin p) ℝ)
    (Φ : (κ → ℝ) → X → Matrix (Fin m) (Fin r) ℝ → ι → ℝ) (dom : LinParam p q r κ → Set X)
    (j l : Fin q) :
    (⟨fun θ x => Φ (rest θ) x (u (rest θ) x * matA θ * matB θ), dom⟩ :
      Family (LinParam p q r κ) X ι).IsLaw univ (balance j l) := by
  refine Blocks.isLaw_balance _ (fun θ θ' x hAB hrest => ?_) j l
  show Φ (rest θ) x (u (rest θ) x * matA θ * matB θ)
    = Φ (rest θ') x (u (rest θ') x * matA θ' * matB θ')
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hAB, hrest]

end Balance

end Glue

end MainText

end ConservationLaws
