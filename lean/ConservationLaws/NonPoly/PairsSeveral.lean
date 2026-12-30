/-
The step "layer `j - 1` has several neurons" of the induction in the case "`R ∉ 𝒯` without
biases" of the proof of Theorem `app-thm:nonpoly` (sections/appendix/c-no-laws.tex, Subsection
`app-sec:laws`, last paragraph): every exact Laurent pair `(A, B)` at a neuron of the layer
`j = m + 2` is trivial, `A = A₁ z` and `B = B₁ z`.

The paper: "For `n ≥ 2` the left side of `na-eq:cn` is a polynomial in `ω`, and its coefficients
lie in `V_j`. The coefficient of `ω₁^{n-1} ω₂` is `Q(a₁) a₂` with
`Q = n A_n z^{n-1} + ((n-2)/2) B_{n-2} z^{n-3}`." With `u = ∑ ω_i a_i` and `t = ½ ‖ω‖²`, the
monomial `ω₁^{n-1} ω₂` of `A_n u^n + t B_{n-2} u^{n-2}` arises from `A_n u^n` with coefficient
`n A_n a₁^{n-1} a₂`, and from `t B_{n-2} u^{n-2}` only through the term `ω₁² / 2` of `t` times the
monomial `ω₁^{n-3} ω₂` of `u^{n-2}`, with coefficient `½ (n-2) B_{n-2} a₁^{n-3} a₂`; this is the
`Q` of the paper. Here the coefficient is extracted in two steps along a line of rows (only the
weights `ω₁, ω₂` move): `ω = ω⁰ + μ (e₁ + λ e₂)`. The coefficient of `μ^n` is the top homogeneous
part `A_n (a₁ + λ a₂)^n + ½ (1 + λ²) B_{n-2} (a₁ + λ a₂)^{n-2}`, and its coefficient of `λ` is
`Q(a₁) a₂`. Coefficients of a polynomial family in a finite-dimensional space of functions stay
in the space (`coeff_memOn`).

* `coeff_memOn`: the coefficients of a polynomial family of functions in a finite-dimensional
  space lie in the space.
* `ExactAt.laurent_high_eq_zero`: `A_n = 0` for `n ≥ 2` and `B_n = 0` for `n ≥ 2`.
* `ExactAt.laurent_trivial_several`: **every exact Laurent pair is trivial** at the layer `m + 2`
  if the layer `m + 1` has two neurons, the scalar networks ending at the layer `m + 1` have only
  constant laws and `R` is not exact there.
-/
import ConservationLaws.NonPoly.PairsExact
import ConservationLaws.NonPoly.SeveralNet

namespace ConservationLaws

namespace NonPoly

open scoped Topology Classical ContDiff
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

/-! ### Coefficients of polynomial families of functions -/

/-- A nonempty open set of reals is infinite. -/
theorem infinite_of_isOpen {I : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty) : I.Infinite := by
  obtain ⟨μ, hμ⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI μ hμ
  refine Set.Infinite.mono hball ?_
  rw [Real.ball_eq_Ioo]
  exact Set.Ioo_infinite (by linarith)

/-- The value at `x` of a polynomial with function coefficients, evaluated at a constant. -/
theorem eval_const_apply (P : (ℝ → ℝ)[X]) (μ x : ℝ) :
    P.eval (fun _ => μ) x = (P.map (Pi.evalRingHom (fun _ : ℝ => ℝ) x)).eval μ := by
  rw [eval_map]
  exact (eval₂_hom (Pi.evalRingHom (fun _ : ℝ => ℝ) x) (fun _ => μ)).symm

/-- **The coefficients of a polynomial family in a finite-dimensional space.** Let `P` be a
polynomial whose coefficients are functions of `x`, and let `P(μ)` agree on `J` with an element
of a finite-dimensional space `V` for infinitely many `μ`. Then every coefficient of `P` agrees on
`J` with an element of `V`. -/
theorem coeff_memOn {V : Submodule ℝ (ℝ → ℝ)} [Module.Finite ℝ V] {J : Set ℝ}
    (P : (ℝ → ℝ)[X]) {I : Set ℝ} (hI : I.Infinite)
    (hmem : ∀ μ ∈ I, MemOn V J (P.eval (fun _ => μ))) (k : ℕ) : MemOn V J (P.coeff k) := by
  obtain ⟨L, pts, ℓ, -, -, hiff⟩ := exists_lagrange V J
  refine (hiff _).mpr fun x hx => ?_
  set D : ℝ[X] := P.map (Pi.evalRingHom (fun _ : ℝ => ℝ) x)
    - ∑ l, C (ℓ l x) * P.map (Pi.evalRingHom (fun _ : ℝ => ℝ) (pts l)) with hD
  have hD0 : D = 0 := by
    refine eq_zero_of_infinite_isRoot D (hI.mono fun μ hμ => ?_)
    have h1 := (hiff _).mp (hmem μ hμ) x hx
    show D.eval μ = 0
    simp only [hD, eval_sub, eval_finsetSum, eval_mul, eval_C, ← eval_const_apply]
    rw [h1, sub_eq_zero]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h2 := congrArg (fun p : ℝ[X] => p.coeff k) hD0
  simp only [hD, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero,
    Pi.evalRingHom_apply] at h2
  rw [sub_eq_zero] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- A function analytic on `ℝ` which agrees on a nonempty open set with an element of a space of
analytic functions belongs to the space. -/
theorem mem_of_memOn {V : Submodule ℝ (ℝ → ℝ)} (hV : V ≤ An univ) {F : ℝ → ℝ}
    (hF : AnalyticOnNhd ℝ F univ) {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty)
    (h : MemOn V J F) : F ∈ V := by
  obtain ⟨w, hw, hwx⟩ := h
  have e : F = w := funext (eq_of_isOpen hF (fun y _ => hV hw y (mem_univ _)) hJ hJne hwx)
  rw [e]
  exact hw

/-! ### Two coefficients -/

section coeff

variable {R : Type*} [CommRing R]

/-- The top coefficient of `A (g μ + u₀)^{k+2} + (β μ² + α μ + t₀) B (g μ + u₀)^k`. -/
theorem coeff_top_family (u₀ g t₀ α β a b : R) (k : ℕ) :
    (C a * (C g * X + C u₀) ^ (k + 2)
      + (C β * X ^ 2 + C α * X + C t₀) * (C b * (C g * X + C u₀) ^ k)).coeff (k + 2)
      = a * g ^ (k + 2) + β * (b * g ^ k) := by
  have hU : (C g * X + C u₀).natDegree ≤ 1 := natDegree_linear_le
  have hT : (C β * X ^ 2 + C α * X + C t₀).natDegree ≤ 2 := natDegree_quadratic_le
  have hUk : (C b * (C g * X + C u₀) ^ k).natDegree ≤ k :=
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le k hU).trans (by rw [mul_one]))
  have e1 : ((C g * X + C u₀) ^ (k + 2)).coeff (k + 2) = g ^ (k + 2) := by
    have := coeff_pow_of_natDegree_le (m := k + 2) hU
    rw [mul_one] at this
    rw [this]
    simp
  have e2 : (C b * (C g * X + C u₀) ^ k).coeff k = b * g ^ k := by
    rw [coeff_C_mul]
    have := coeff_pow_of_natDegree_le (m := k) hU
    rw [mul_one] at this
    rw [this]
    simp
  have e3 : (C β * X ^ 2 + C α * X + C t₀).coeff 2 = β := by
    simp
  rw [coeff_add, coeff_C_mul, e1, show k + 2 = 2 + k from by ring,
    coeff_mul_add_eq_of_natDegree_le hT hUk, e3, e2]

/-- The coefficient of `λ` in `(a₂ λ + a₁)^{n+1}`. -/
theorem coeff_one_linear_pow (a₁ a₂ : R) (n : ℕ) :
    ((C a₂ * X + C a₁) ^ (n + 1)).coeff 1 = (n + 1) * a₁ ^ n * a₂ := by
  induction n with
  | zero => simp [coeff_C]
  | succ n ih =>
    have h0 : ((C a₂ * X + C a₁) ^ (n + 1)).coeff 0 = a₁ ^ (n + 1) := by
      rw [coeff_zero_eq_eval_zero]
      simp
    have hX : ((C a₂ * X + C a₁) ^ (n + 1) * (C a₂ * X)).coeff 1 = a₁ ^ (n + 1) * a₂ := by
      have := coeff_mul_X ((C a₂ * X + C a₁) ^ (n + 1) * C a₂) 0
      rw [zero_add] at this
      rw [← mul_assoc, this, coeff_mul_C, h0]
    rw [pow_succ, mul_add, coeff_add, hX, coeff_mul_C, ih]
    push_cast
    ring

/-- The coefficient of `λ` in `(a₂ λ + a₁)^n`. -/
theorem coeff_one_linear_pow' (a₁ a₂ : R) (n : ℕ) :
    ((C a₂ * X + C a₁) ^ n).coeff 1 = n * a₁ ^ (n - 1) * a₂ := by
  cases n with
  | zero => rw [pow_zero, coeff_one]; simp
  | succ n =>
    rw [coeff_one_linear_pow]
    simp

/-- The coefficient of `λ` in `A (a₂ λ + a₁)^{k+2} + (c λ² + c) B (a₂ λ + a₁)^k`. -/
theorem coeff_one_family (a₁ a₂ a b c : R) (k : ℕ) :
    (C a * (C a₂ * X + C a₁) ^ (k + 2)
      + (C c * X ^ 2 + C c) * (C b * (C a₂ * X + C a₁) ^ k)).coeff 1
      = a * ((k + 2) * a₁ ^ (k + 1) * a₂) + c * (b * (k * a₁ ^ (k - 1) * a₂)) := by
  have e1 : ((C a₂ * X + C a₁) ^ (k + 2)).coeff 1 = (k + 2) * a₁ ^ (k + 1) * a₂ := by
    rw [show k + 2 = (k + 1) + 1 from rfl, coeff_one_linear_pow]
    push_cast
    ring
  set H := C b * (C a₂ * X + C a₁) ^ k with hH
  have e2 : ((C c * X ^ 2 + C c) * H).coeff 1 = c * H.coeff 1 := by
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_C_mul]
    simp
  have e3 : H.coeff 1 = b * (k * a₁ ^ (k - 1) * a₂) := by
    rw [hH, coeff_C_mul, coeff_one_linear_pow']
  rw [coeff_add, coeff_C_mul, e1, e2, e3]

end coeff

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Moving two weights -/

section line

variable {m : ℕ} (hm : m + 1 + 1 < h + 1) (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩))

theorem add_two_low (θ : (layered d False).Param) (μ ν : ℝ) (i₁ i₂ : Fin (d ⟨m + 1, hm1⟩))
    (k : (layered d False).Index) (hk : Low (m + 1) k) :
    (θ + μ • EuclideanSpace.single (obsIdx hm hm1 j i₁) (1 : ℝ)
      + ν • EuclideanSpace.single (obsIdx hm hm1 j i₂) (1 : ℝ)) k = θ k := by
  have h1 : k ≠ obsIdx hm hm1 j i₁ := fun he => not_low_obsIdx hm hm1 j i₁ (he ▸ hk)
  have h2 : k ≠ obsIdx hm hm1 j i₂ := fun he => not_low_obsIdx hm hm1 j i₂ (he ▸ hk)
  simp [h1, h2]

/-- Moving the weights `ω₁, ω₂` by `μ, ν`: `u = u₀ + μ a₁ + ν a₂`. -/
theorem pa_add_two {σ : ℝ → ℝ} (hd : ∀ ℓ, 0 < d ℓ) (θ : (layered d False).Param) (μ ν : ℝ)
    (i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)) (x : ℝ) :
    pa σ (θ + μ • EuclideanSpace.single (obsIdx hm hm1 j i₁) (1 : ℝ)
        + ν • EuclideanSpace.single (obsIdx hm hm1 j i₂) (1 : ℝ)) x ⟨⟨m + 1 + 1, hm⟩, j⟩
      = pa σ θ x ⟨⟨m + 1 + 1, hm⟩, j⟩ + μ * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩)
        + ν * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩) := by
  rw [pa_add_single hm hm1 j hd _ ν i₂ x, pa_add_single hm hm1 j hd θ μ i₁ x]
  congr 3
  refine pa_congr σ x _ fun k hk => ?_
  have hl : Low (m + 1) k := low_of_inNet_le le_rfl hk
  have h1 : k ≠ obsIdx hm hm1 j i₁ := fun he => not_low_obsIdx hm hm1 j i₁ (he ▸ hl)
  simp [h1]

/-- Moving the weights `ω₁, ω₂` by `μ, ν`: `t = t₀ + μ ω₁ + μ²/2 + ν ω₂ + ν²/2`. -/
theorem tw_add_two (θ : (layered d False).Param) (μ ν : ℝ) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)}
    (hi : i₁ ≠ i₂) :
    tw (θ + μ • EuclideanSpace.single (obsIdx hm hm1 j i₁) (1 : ℝ)
        + ν • EuclideanSpace.single (obsIdx hm hm1 j i₂) (1 : ℝ)) ⟨⟨m + 1 + 1, hm⟩, j⟩
      = tw θ ⟨⟨m + 1 + 1, hm⟩, j⟩ + μ * θ (obsIdx hm hm1 j i₁) + μ ^ 2 / 2
        + ν * θ (obsIdx hm hm1 j i₂) + ν ^ 2 / 2 := by
  rw [tw_add_single hm hm1 j _ ν i₂, tw_add_single hm hm1 j θ μ i₁]
  have hne : obsIdx hm hm1 j i₂ ≠ obsIdx hm hm1 j i₁ := fun he =>
    hi (eIdx_injective hm hm1 j he).symm
  have e : (θ + μ • EuclideanSpace.single (obsIdx hm hm1 j i₁) (1 : ℝ)) (obsIdx hm hm1 j i₂)
      = θ (obsIdx hm hm1 j i₂) := by
    simp [hne]
  rw [e]

/-- **The coefficient `Q(a₁) a₂`.** Let `A_n u^n + t B_{n-2} u^{n-2}`, `n = k + 2`, agree on `J`
with a variation of `u` at every parameter of an open set `O`. Then at every `θ₀ ∈ O` the
function `Q(a₁) a₂`, `Q = n A_n z^{n-1} + ((n-2)/2) B_{n-2} z^{n-3}`, lies in the space
`V_{m+2}` of the rows below the layer `m + 2`. -/
theorem memOn_coeff_Q {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hd : ∀ ℓ, 0 < d ℓ)
    {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)} (hi : i₁ ≠ i₂) {O : Set (layered d False).Param}
    (hO : IsOpen O) {J : Set ℝ} (an bn : ℝ) (k : ℕ)
    (hmem : ∀ θ ∈ O, ∃ w ∈ varSp σ θ ⟨⟨m + 1 + 1, hm⟩, j⟩, ∀ x ∈ J,
      w x = an * pa σ θ x ⟨⟨m + 1 + 1, hm⟩, j⟩ ^ (k + 2)
        + tw θ ⟨⟨m + 1 + 1, hm⟩, j⟩ * (bn * pa σ θ x ⟨⟨m + 1 + 1, hm⟩, j⟩ ^ k))
    {θ₀ : (layered d False).Param} (hθ₀ : θ₀ ∈ O) :
    MemOn (lowSpace σ θ₀ (m + 1) hm1) J (fun x =>
      (C ((k + 2) * an) * X ^ (k + 1) + C (k / 2 * bn) * X ^ (k - 1)).eval
        (σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i₁⟩)) * σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i₂⟩)) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm⟩, j⟩ with hv
  set V := lowSpace σ θ₀ (m + 1) hm1 with hV
  set u₀ : ℝ → ℝ := fun x => pa σ θ₀ x v with hu₀
  set a₁ : ℝ → ℝ := fun x => σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i₁⟩) with ha₁
  set a₂ : ℝ → ℝ := fun x => σ (pa σ θ₀ x ⟨⟨m + 1, hm1⟩, i₂⟩) with ha₂
  set e₁ : (layered d False).Param := EuclideanSpace.single (obsIdx hm hm1 j i₁) (1 : ℝ)
  set e₂ : (layered d False).Param := EuclideanSpace.single (obsIdx hm hm1 j i₂) (1 : ℝ)
  -- the coefficient of `μ^{k+2}` along `ω⁰ + μ (e₁ + λ e₂)`
  have hA : ∀ lam : ℝ, MemOn V J (fun x => an * (a₁ x + lam * a₂ x) ^ (k + 2)
      + (1 + lam ^ 2) / 2 * (bn * (a₁ x + lam * a₂ x) ^ k)) := by
    intro lam
    set θμ : ℝ → (layered d False).Param := fun μ => θ₀ + μ • e₁ + (μ * lam) • e₂ with hθμ
    have hc : Continuous θμ := by
      simp only [hθμ]
      fun_prop
    have hIo : IsOpen (θμ ⁻¹' O) := hO.preimage hc
    have h0I : (0 : ℝ) ∈ θμ ⁻¹' O := by
      simp only [mem_preimage, hθμ, zero_smul, zero_mul, add_zero]
      exact hθ₀
    set P : (ℝ → ℝ)[X] := C (fun _ => an) * (C (fun x => a₁ x + lam * a₂ x) * X + C u₀) ^ (k + 2)
      + (C (fun _ => (1 + lam ^ 2) / 2) * X ^ 2
          + C (fun _ => θ₀ (obsIdx hm hm1 j i₁) + lam * θ₀ (obsIdx hm hm1 j i₂)) * X
          + C (fun _ => tw θ₀ v))
        * (C (fun _ => bn) * (C (fun x => a₁ x + lam * a₂ x) * X + C u₀) ^ k) with hP
    have hPm : ∀ μ ∈ θμ ⁻¹' O, MemOn V J (P.eval (fun _ => μ)) := by
      intro μ hμ
      obtain ⟨w, ⟨g, rfl⟩, hwx⟩ := hmem (θμ μ) hμ
      refine ⟨varMap σ (θμ μ) v g, fderiv_mem_lowSpace hσd hd hm j
        (fun i hi => add_two_low hm hm1 j θ₀ μ (μ * lam) i₁ i₂ i hi) g, fun x hx => ?_⟩
      rw [hwx x hx]
      simp only [hθμ]
      rw [pa_add_two hm hm1 j hd, tw_add_two hm hm1 j θ₀ μ (μ * lam) hi]
      simp only [hP, eval_add, eval_mul, eval_pow, eval_C, eval_X, Pi.add_apply, Pi.mul_apply,
        Pi.pow_apply, hu₀, ha₁, ha₂]
      ring
    obtain ⟨w, hw, hwx⟩ := coeff_memOn P (infinite_of_isOpen hIo ⟨0, h0I⟩) hPm (k + 2)
    rw [hP, coeff_top_family] at hwx
    refine ⟨w, hw, fun x hx => ?_⟩
    rw [← hwx x hx]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  -- the coefficient of `λ`
  set P' : (ℝ → ℝ)[X] := C (fun _ => an) * (C a₂ * X + C a₁) ^ (k + 2)
    + (C (fun _ => (1 / 2 : ℝ)) * X ^ 2 + C (fun _ => (1 / 2 : ℝ)))
      * (C (fun _ => bn) * (C a₂ * X + C a₁) ^ k) with hP'
  have hP'm : ∀ lam ∈ (univ : Set ℝ), MemOn V J (P'.eval (fun _ => lam)) := by
    intro lam _
    obtain ⟨w, hw, hwx⟩ := hA lam
    refine ⟨w, hw, fun x hx => ?_⟩
    rw [← hwx x hx]
    simp only [hP', eval_add, eval_mul, eval_pow, eval_C, eval_X, Pi.add_apply, Pi.mul_apply,
      Pi.pow_apply]
    ring
  obtain ⟨w, hw, hwx⟩ := coeff_memOn P' Set.infinite_univ hP'm 1
  rw [hP', coeff_one_family] at hwx
  refine ⟨w, hw, fun x hx => ?_⟩
  rw [← hwx x hx]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, Pi.add_apply, Pi.mul_apply,
    Pi.pow_apply, Pi.natCast_apply, Pi.ofNat_apply, ha₁, ha₂]
  ring

end line

/-! ### The several-neuron step -/

/-- **`A_n = 0` and `B_n = 0` for `n ≥ 2`** (case "`R ∉ 𝒯` without biases", the layer `m + 1`
with two neurons `i₁ ≠ i₂`), for `R = -P₂/P₁` a polynomial of degree at least two. Let `(A, B)` be
exact at a neuron of the layer `m + 2` of a network without biases, with
`A z = ∑_{e ∈ S} a_e z^e` and `B z = ∑_{e ∈ S} b_e z^e`. Then `a_{k+2} = 0` for all `k ≥ 0` and
`b_k = 0` for all `k ≥ 2`. -/
theorem ExactAt.laurent_high_eq_zero {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hpoly : ∃ R : ℝ[X], 2 ≤ R.natDegree ∧ A.P2 = -(R * A.P1))
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1)
    (hm1 : m + 1 < h + 1) (j : Fin (d ⟨m + 1 + 1, hm⟩)) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)}
    (hi : i₁ ≠ i₂) {Af Bf : ℝ → ℝ}
    (hex : ExactAt False σ ⟨⟨m + 1 + 1, hm⟩, j⟩ Af Bf) (S : Finset ℤ) (a b : ℤ → ℝ)
    (hA : ∀ z, Af z = ∑ e ∈ S, a e * z ^ e) (hB : ∀ z, Bf z = ∑ e ∈ S, b e * z ^ e)
    (ha : ∀ e ∉ S, a e = 0) (hb : ∀ e ∉ S, b e = 0) (k : ℕ) :
    a ((k : ℤ) + 2) = 0 ∧ (2 ≤ k → b k = 0) := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact A.not_isPoly ⟨C c, funext fun z => by simp [hc z]⟩
  set v : LayeredVertex d := ⟨⟨m + 1 + 1, hm⟩, j⟩ with hv
  obtain ⟨O, hO, hOne, J, hJ, hJne, hmem⟩ :=
    hex.coeff_mem_varSp hσs (not_biased_false v) S a b hA hB ha hb
  have hmem' : ∀ θ ∈ O, ∃ w ∈ varSp σ θ v, ∀ x ∈ J,
      w x = a ((k : ℤ) + 2) * pa σ θ x v ^ (k + 2) + tw θ v * (b k * pa σ θ x v ^ k) := by
    intro θ hθ
    obtain ⟨w, hw, hwx⟩ := hmem θ hθ ((k : ℤ) + 2)
    refine ⟨w, hw, fun x hx => ?_⟩
    rw [hwx x hx, show (k : ℤ) + 2 - 2 = (k : ℤ) by ring, zpow_natCast,
      show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  set Q : ℝ[X] := C ((k + 2) * a ((k : ℤ) + 2)) * X ^ (k + 1) + C (k / 2 * b k) * X ^ (k - 1)
    with hQ
  have hQmem : ∀ θ ∈ O, (fun x => Q.eval (σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩))
      * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩)) ∈ lowSpace σ θ (m + 1) hm1 := by
    intro θ hθ
    refine mem_of_memOn (lowSpace_le_An hσ θ (m + 1) hm1 univ) (fun x _ => ?_) hJ hJne
      (memOn_coeff_Q hm hm1 j hσ hd hi hO _ _ k hmem' hθ)
    exact ((AnalyticOnNhd.eval_polynomial Q _ (mem_univ _)).comp
      ((hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x))).mul
      ((hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x))
  obtain ⟨T, hT⟩ := several_net hσ hc A Q hd hd0 hm1 hi hO hOne hQmem
  obtain ⟨R, hR, hRP⟩ := hpoly
  have hdeg : Q.natDegree = 0 :=
    A.natDegree_eq_zero_of_eval_comp (fun z => (hσ z (mem_univ _)).differentiableAt) hR hRP hT
  have hco : ∀ n, 0 < n → Q.coeff n = 0 := fun n hn =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, fun hk2 => ?_⟩
  · have h1 := hco (k + 1) (by omega)
    have hne : k + 1 ≠ k - 1 := by omega
    simp only [hQ, coeff_add, coeff_C_mul_X_pow, hne, ↓reduceIte, add_zero] at h1
    have hk : (k : ℝ) + 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h1).resolve_left hk
  · have h1 := hco (k - 1) (by omega)
    have hne : k - 1 ≠ k + 1 := by omega
    simp only [hQ, coeff_add, coeff_C_mul_X_pow, hne, ↓reduceIte, zero_add] at h1
    have hk : (k : ℝ) / 2 ≠ 0 := by
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity
    exact (mul_eq_zero.mp h1).resolve_left hk

/-- **Every exact Laurent pair is trivial, several neurons** (last paragraph of the proof of
Theorem `app-thm:nonpoly`, the case that the layer `j - 1 = m + 1` has two neurons `i₁ ≠ i₂`).
Assume `na-eq:R` (`RelData`) with `R = -P₂/P₁` a polynomial of degree at least two, the induction
hypothesis at the neurons of the layer `m + 1`, and that `R` is not exact there in the cleared form
`ExactCl`. Let `(A, B)` be exact at a neuron of the layer `m + 2` of a network without biases,
with `A z = ∑_{e ∈ S} a_e z^e` and `B z = ∑_{e ∈ S} b_e z^e`. Then `a_e = b_e = 0` for all
`e ≠ 1`, that is, `A = a₁ z` and `B = b₁ z`. -/
theorem ExactAt.laurent_trivial_several {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (A : RelData σ) (hpoly : ∃ R : ℝ[X], 2 ≤ R.natDegree ∧ A.P2 = -(R * A.P1))
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 + 1 < h + 1) (hm1 : m + 1 < h + 1)
    (hlaw : ∀ i, NoLawAt False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d))
    (hR : ∀ i, ¬ ExactCl False σ (⟨⟨m + 1, hm1⟩, i⟩ : LayeredVertex d) A.P1 (-A.P2))
    (j : Fin (d ⟨m + 1 + 1, hm⟩)) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)} (hi : i₁ ≠ i₂) {Af Bf : ℝ → ℝ}
    (hex : ExactAt False σ ⟨⟨m + 1 + 1, hm⟩, j⟩ Af Bf) (S : Finset ℤ) (a b : ℤ → ℝ)
    (hA : ∀ z, Af z = ∑ e ∈ S, a e * z ^ e) (hB : ∀ z, Bf z = ∑ e ∈ S, b e * z ^ e)
    (ha : ∀ e ∉ S, a e = 0) (hb : ∀ e ∉ S, b e = 0) :
    ∀ e, e ≠ 1 → a e = 0 ∧ b e = 0 := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  obtain ⟨hna, hnb⟩ := hex.laurent_neg_eq_zero hσ A hd hd0 hm hm1 j hi S a b hA hB ha hb
  have hhi := hex.laurent_high_eq_zero hσ A hpoly hd hd0 hm hm1 j hi S a b hA hB ha hb
  have ha2 : ∀ e : ℤ, 2 ≤ e → a e = 0 := by
    intro e he
    have := (hhi (e - 2).toNat).1
    rwa [Int.toNat_of_nonneg (by omega), sub_add_cancel] at this
  have hb2 : ∀ e : ℤ, 2 ≤ e → b e = 0 := by
    intro e he
    have := (hhi e.toNat).2 (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  -- the Laurent polynomials are affine
  have haff : ∀ (c : ℤ → ℝ) (F : ℝ → ℝ), (∀ z, F z = ∑ e ∈ S, c e * z ^ e) →
      (∀ e ∉ S, c e = 0) → (∀ e : ℤ, e < 0 → c e = 0) → (∀ e : ℤ, 2 ≤ e → c e = 0) →
      ∀ z, F z = c 0 + c 1 * z := by
    intro c F hF hc hcn hc2 z
    rw [hF z]
    calc ∑ e ∈ S, c e * z ^ e = ∑ e ∈ S ∪ {0, 1}, c e * z ^ e :=
          Finset.sum_subset Finset.subset_union_left (fun e _ he => by simp [hc e he])
      _ = ∑ e ∈ ({0, 1} : Finset ℤ), c e * z ^ e := by
          refine (Finset.sum_subset Finset.subset_union_right fun e _ he => ?_).symm
          have h01 : e ≠ 0 ∧ e ≠ 1 := by simpa using he
          rcases lt_or_ge e 0 with hl | hl
          · simp [hcn e hl]
          · simp [hc2 e (by omega)]
      _ = c 0 + c 1 * z := by
          rw [Finset.sum_pair (by norm_num)]
          simp
  have hAf := haff a Af hA ha hna ha2
  have hBf := haff b Bf hB hb hnb hb2
  -- subtracting the trivial pair `(a₁ z, b₁ z)` leaves a pair of constants
  obtain ⟨ψ, hψ, hψid⟩ := exactAt_trivial_unbiased (σ := σ) hσd
    (not_biased_false (⟨⟨m + 1 + 1, hm⟩, j⟩ : LayeredVertex d)) (a 1) (b 1)
  have hc := hex.sub_global (A' := fun z => a 1 * z) (B' := fun z => b 1 * z) hψ hψid
  have e1 : (fun z => Af z - a 1 * z) = fun _ => a 0 := funext fun z => by rw [hAf]; ring
  have e2 : (fun z => Bf z - b 1 * z) = fun _ => b 0 := funext fun z => by rw [hBf]; ring
  rw [e1, e2] at hc
  obtain ⟨h0a, h0b⟩ := hc.const_eq_zero_of_layer_succ hσ A hd hd0 hm hm1 hlaw hR j
  intro e he
  rcases lt_or_ge e 0 with hl | hl
  · exact ⟨hna e hl, hnb e hl⟩
  rcases eq_or_ne e 0 with h0 | h0
  · subst h0
    exact ⟨h0a, h0b⟩
  exact ⟨ha2 e (by omega), hb2 e (by omega)⟩

end NonPoly

end ConservationLaws
