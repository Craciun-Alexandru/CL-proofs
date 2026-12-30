/-
Two consecutive linear layers: the laws `AᵀA - BBᵀ`.
Paper: Proposition `prop:glue` (b).

The parameter consists of a `p × q` matrix `A`, a `q × r` matrix `B`, and further coordinates
`ϑ` (indexed by `κ`): `θ = (A, B, ϑ) ∈ ℝ^{p q} ⊕ ℝ^{q r} ⊕ ℝ^κ`. The family is only assumed to
depend on `(A, B)` through the product `AB`, as for two linear layers `u ↦ uA ↦ uAB` inside a
network. No regularity is assumed.
-/
import ConservationLaws.Abstract
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace ConservationLaws

namespace Blocks

open scoped RealInnerProductSpace Gradient Topology Matrix
open Set

set_option linter.unusedSectionVars false

variable {p q r : ℕ} {κ : Type*} [Fintype κ]

/-- The parameter space `ℝ^{p q} ⊕ ℝ^{q r} ⊕ ℝ^κ` of the pairs of matrices `(A, B)` and the
further coordinates. -/
abbrev LinParam (p q r : ℕ) (κ : Type*) : Type _ :=
  EuclideanSpace ℝ ((Fin p × Fin q) ⊕ ((Fin q × Fin r) ⊕ κ))

/-- The matrix `A` of a parameter. -/
def matA (θ : LinParam p q r κ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j => θ (Sum.inl (i, j))

/-- The matrix `B` of a parameter. -/
def matB (θ : LinParam p q r κ) : Matrix (Fin q) (Fin r) ℝ :=
  Matrix.of fun j k => θ (Sum.inr (Sum.inl (j, k)))

/-- The further coordinates `ϑ` of a parameter. -/
def rest (θ : LinParam p q r κ) : κ → ℝ := fun c => θ (Sum.inr (Sum.inr c))

/-- The parameter `(A, B, 0)`. -/
noncomputable def ofMat (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) :
    LinParam p q r κ :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl (i, j) => A i j
    | Sum.inr (Sum.inl (j, k)) => B j k
    | Sum.inr (Sum.inr _) => 0

theorem matA_add_smul (θ : LinParam p q r κ) (τ : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    matA (θ + τ • ofMat (κ := κ) A B) = matA θ + τ • A := by
  ext i j; simp [matA, ofMat]

theorem matB_add_smul (θ : LinParam p q r κ) (τ : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    matB (θ + τ • ofMat (κ := κ) A B) = matB θ + τ • B := by
  ext j k; simp [matB, ofMat]

theorem rest_add_smul (θ : LinParam p q r κ) (τ : ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    rest (θ + τ • ofMat (κ := κ) A B) = rest θ := by
  ext c; simp [rest, ofMat]

/-- The function `(AᵀA - BBᵀ)_{jl}`. -/
def balance (j l : Fin q) (θ : LinParam p q r κ) : ℝ :=
  ((matA θ)ᵀ * matA θ - matB θ * (matB θ)ᵀ) j l

/-- The symmetric matrix `S = E_{jl} + E_{lj}`. -/
def symUnit (j l : Fin q) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun m n => (if m = j ∧ n = l then 1 else 0) + (if m = l ∧ n = j then 1 else 0)

omit [Fintype κ] in
theorem inner_ofMat (w : LinParam p q r κ) (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) [Fintype κ] :
    ⟪w, ofMat (κ := κ) M N⟫ = (∑ i, ∑ m, w (Sum.inl (i, m)) * M i m)
      + ∑ k, ∑ m, w (Sum.inr (Sum.inl (m, k))) * N m k := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_comm (γ := Fin r)]
  simp [ofMat, Fintype.sum_prod_type, mul_comm]

theorem mul_symUnit_apply (A : Matrix (Fin p) (Fin q) ℝ) (j l : Fin q) (i : Fin p) (m : Fin q) :
    (A * symUnit j l) i m = (if m = l then A i j else 0) + (if m = j then A i l else 0) := by
  simp only [Matrix.mul_apply, symUnit, Matrix.of_apply, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · by_cases hm : m = l <;> simp [hm]
    · intro b _ hb; simp [hb]
    · simp
  · rw [Finset.sum_eq_single l]
    · by_cases hm : m = j <;> simp [hm]
    · intro b _ hb; simp [hb]
    · simp

theorem symUnit_mul_apply (B : Matrix (Fin q) (Fin r) ℝ) (j l : Fin q) (m : Fin q) (k : Fin r) :
    (symUnit j l * B) m k = (if m = j then B l k else 0) + (if m = l then B j k else 0) := by
  simp only [Matrix.mul_apply, symUnit, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single l]
    · by_cases hm : m = j <;> simp [hm]
    · intro b _ hb; simp [hb]
    · simp
  · rw [Finset.sum_eq_single j]
    · by_cases hm : m = l <;> simp [hm]
    · intro b _ hb; simp [hb]
    · simp

/-- **The gradient of `(AᵀA - BBᵀ)_{jl}`** is `(A S, -S B, 0)` with `S = E_{jl} + E_{lj}`. -/
theorem gradient_balance (j l : Fin q) (θ : LinParam p q r κ) :
    ∇ (balance j l) θ
      = ofMat (κ := κ) (matA θ * symUnit j l) (-(symUnit j l * matB θ)) := by
  refine ext_inner_left ℝ fun w => ?_
  set a : Fin p → Fin q → ℝ := fun i m => θ (Sum.inl (i, m))
  set b : Fin q → Fin r → ℝ := fun m k => θ (Sum.inr (Sum.inl (m, k)))
  set a' : Fin p → Fin q → ℝ := fun i m => w (Sum.inl (i, m))
  set b' : Fin q → Fin r → ℝ := fun m k => w (Sum.inr (Sum.inl (m, k)))
  have hline : (fun τ : ℝ => balance j l (θ + τ • w)) = fun τ =>
      (∑ i, (a i j + τ * a' i j) * (a i l + τ * a' i l))
        - ∑ k, (b j k + τ * b' j k) * (b l k + τ * b' l k) := by
    funext τ
    simp [balance, matA, matB, Matrix.mul_apply, a, b, a', b']
  have hlin : ∀ (u v : ℝ), HasDerivAt (fun τ : ℝ => u + τ * v) v 0 := fun u v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  have h1 : HasDerivAt (fun τ : ℝ => ∑ i, (a i j + τ * a' i j) * (a i l + τ * a' i l))
      (∑ i, (a' i j * a i l + a' i l * a i j)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
      have := (hlin (a i j) (a' i j)).fun_mul (hlin (a i l) (a' i l))
      simp only [zero_mul, add_zero] at this
      exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun τ : ℝ => ∑ k, (b j k + τ * b' j k) * (b l k + τ * b' l k))
      (∑ k, (b' j k * b l k + b' l k * b j k)) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
      have := (hlin (b j k) (b' j k)).fun_mul (hlin (b l k) (b' l k))
      simp only [zero_mul, add_zero] at this
      exact this.congr_deriv (by ring)
  have hd : HasDerivAt (fun τ : ℝ => balance j l (θ + τ • w))
      ((∑ i, (a' i j * a i l + a' i l * a i j)) - ∑ k, (b' j k * b l k + b' l k * b j k)) 0 := by
    rw [hline]; exact h1.sub h2
  have hdiff : DifferentiableAt ℝ (balance j l) θ := by
    have e : balance j l = fun θ : LinParam p q r κ =>
        (∑ i, θ (Sum.inl (i, j)) * θ (Sum.inl (i, l)))
          - ∑ k, θ (Sum.inr (Sum.inl (j, k))) * θ (Sum.inr (Sum.inl (l, k))) := by
      funext θ; simp [balance, matA, matB, Matrix.mul_apply]
    rw [e]
    refine DifferentiableAt.sub (DifferentiableAt.fun_sum fun i _ => ?_)
      (DifferentiableAt.fun_sum fun k _ => ?_) <;>
      exact (differentiableAt_coord _ _).mul (differentiableAt_coord _ _)
  rw [inner_gradient_eq_of_hasDerivAt_line hdiff hd, inner_ofMat]
  simp only [mul_symUnit_apply, Matrix.neg_apply, symUnit_mul_apply, mul_add, mul_ite, mul_zero,
    mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  simp only [matA, matB, Matrix.of_apply, a, b, a', b']
  ring

/-- `A(θ + τ v) B(θ + τ v) = AB - τ² A S² B` for `v = (A S, -S B, 0)`: the product is an even
function of `τ`. -/
theorem matA_mul_matB_line (θ : LinParam p q r κ) (S : Matrix (Fin q) (Fin q) ℝ) (τ : ℝ) :
    matA (θ + τ • ofMat (κ := κ) (matA θ * S) (-(S * matB θ)))
        * matB (θ + τ • ofMat (κ := κ) (matA θ * S) (-(S * matB θ)))
      = matA θ * matB θ - (τ * τ) • (matA θ * S * (S * matB θ)) := by
  rw [matA_add_smul, matB_add_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_neg,
    Matrix.mul_neg, smul_smul, Matrix.mul_assoc, smul_add]
  module

/-- **Proposition `prop:glue` (b).** Let a family depend on the matrices `A` (of size `p × q`)
and `B` (of size `q × r`) only through the product `AB`, as for two consecutive linear layers
`u ↦ uA ↦ uAB`. Then every entry of `AᵀA - BBᵀ` is a conservation law on the whole parameter
space. The gradient of `(AᵀA - BBᵀ)_{jl}` is `(A S, -S B, 0)` with the symmetric matrix
`S = E_{jl} + E_{lj}`, and along this vector `AB` changes only to second order. -/
theorem isLaw_balance {X ι : Type*} (F : Family (LinParam p q r κ) X ι)
    (hF : ∀ θ θ' x, matA θ * matB θ = matA θ' * matB θ' → rest θ = rest θ' →
      F.f θ x = F.f θ' x)
    (j l : Fin q) : F.IsLaw univ (balance j l) where
  isOpen := isOpen_univ
  contDiffOn := by
    have e : balance j l = fun θ : LinParam p q r κ =>
        (∑ i, θ (Sum.inl (i, j)) * θ (Sum.inl (i, l)))
          - ∑ k, θ (Sum.inr (Sum.inl (j, k))) * θ (Sum.inr (Sum.inl (l, k))) := by
      funext θ; simp [balance, matA, matB, Matrix.mul_apply]
    rw [e]
    refine ContDiff.contDiffOn (ContDiff.sub (ContDiff.sum fun i _ => ?_)
      (ContDiff.sum fun k _ => ?_)) <;>
      exact (ContinuousLinearMap.contDiff
        (EuclideanSpace.proj _ : LinParam p q r κ →L[ℝ] ℝ)).mul
        (ContinuousLinearMap.contDiff (EuclideanSpace.proj _ : LinParam p q r κ →L[ℝ] ℝ))
  orth := by
    intro θ _ x _ i
    rw [gradient_balance]
    set v := ofMat (κ := κ) (matA θ * symUnit j l) (-(symUnit j l * matB θ))
    by_cases hd : DifferentiableAt ℝ (fun θ' => F.f θ' x i) θ
    · refine inner_gradient_eq_of_hasDerivAt_line hd ?_
      set g : ℝ → ℝ := fun τ => F.f (θ + τ • v) x i with hg
      have heven : ∀ τ, g (-τ) = g τ := by
        intro τ
        simp only [hg]
        rw [hF (θ + (-τ) • v) (θ + τ • v) x ?_ ?_]
        · rw [matA_mul_matB_line, matA_mul_matB_line, neg_mul_neg]
        · rw [rest_add_smul, rest_add_smul]
      have h1 : HasDerivAt g (fderiv ℝ (fun θ' => F.f θ' x i) θ v) 0 :=
        hasDerivAt_line_of_differentiableAt hd |>.congr_deriv (by
          rw [← inner_gradient_eq_fderiv])
      have h1' : HasDerivAt g (fderiv ℝ (fun θ' => F.f θ' x i) θ v) (-0) := by
        simpa using h1
      have h2 := h1'.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      have e : g ∘ Neg.neg = g := funext heven
      rw [e] at h2
      have h0 := h1.unique h2
      rw [smul_eq_mul] at h0
      have : fderiv ℝ (fun θ' => F.f θ' x i) θ v = 0 := by linarith
      rw [this] at h1
      exact h1
    · have : ∇ (fun θ' => F.f θ' x i) θ = 0 := by
        rw [gradient, fderiv_zero_of_not_differentiableAt hd, map_zero]
      simp only [Family.field, this, inner_zero_right]

end Blocks

end ConservationLaws
