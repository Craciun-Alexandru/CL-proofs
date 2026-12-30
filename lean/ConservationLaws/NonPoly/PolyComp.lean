/-
The third observation in the proof of Theorem `app-thm:nonpoly`, case "`R ∉ 𝒯` without biases"
(Appendix `sec:appendix-nolaw`, sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`):

  *if `Q` is a polynomial and `Q(σ)` is a polynomial, then `Q` is constant*,

for `σ` which is not a polynomial and satisfies `(na-eq:R)` `R σ' = σ - q` with a polynomial `R`
of degree at least two (`natDegree_eq_zero_of_eval_comp`).

The paper argues with two branches of the algebraic function `σ` and the residues of their
logarithmic derivative. Here the argument is algebraic and elementary. Write `q = -P₀/P₁`. Let `M`
be a polynomial in `Y` over `ℝ[z]` of least degree `m ≥ 1` with `M(z, σ(z)) = 0`. Since `σ` is a
root of `Q(Y) - T(z)`, whose leading coefficient is constant, Gauss' lemma allows `M` monic
(`exists_monic_min`). The derivation `D = P₁ R ∂_z + (P₁ Y + P₀) ∂_Y` maps polynomials vanishing at
`σ` to polynomials vanishing at `σ`, so `D M = m P₁ M` by minimality (`coeff_identity`). The
coefficient of `Y^{m-1}` gives a polynomial `μ` with `R μ' = μ - q`; then `δ = σ - μ` satisfies
`R δ' = δ`, and the coefficients `d_j` of its minimal polynomial `M(Y + μ)` satisfy
`R d_j' = (m - j) d_j`, which for `deg R ≥ 2` forces `d_j = 0` for `j < m`
(`eq_zero_of_mul_derivative`). Hence `δ^m = 0` and `σ = μ` is a polynomial.

This is the "discriminant" route of the remark on the paper's proof: no branches, residues or
Puiseux expansions are needed, and the hypothesis "`σ` not rational" is weakened to "`σ` not a
polynomial".
-/
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import ConservationLaws.AnalyticCases

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace NonPoly

open Polynomial

/-- The value `G(z, s)` of a polynomial `G` in `Y` with coefficients in `ℝ[z]`. -/
noncomputable def ev2 (G : ℝ[X][X]) (z s : ℝ) : ℝ := G.eval₂ (evalRingHom z) s

@[simp] theorem ev2_add (G H : ℝ[X][X]) (z s : ℝ) : ev2 (G + H) z s = ev2 G z s + ev2 H z s := by
  simp [ev2]

@[simp] theorem ev2_sub (G H : ℝ[X][X]) (z s : ℝ) : ev2 (G - H) z s = ev2 G z s - ev2 H z s := by
  simp [ev2]

@[simp] theorem ev2_mul (G H : ℝ[X][X]) (z s : ℝ) : ev2 (G * H) z s = ev2 G z s * ev2 H z s := by
  simp [ev2]

@[simp] theorem ev2_C (a : ℝ[X]) (z s : ℝ) : ev2 (C a) z s = a.eval z := by
  simp [ev2]

@[simp] theorem ev2_X (z s : ℝ) : ev2 X z s = s := by
  simp [ev2]

@[simp] theorem ev2_monomial (n : ℕ) (a : ℝ[X]) (z s : ℝ) :
    ev2 (monomial n a) z s = a.eval z * s ^ n := by
  simp [ev2]

theorem ev2_comp (G H : ℝ[X][X]) (z s : ℝ) : ev2 (G.comp H) z s = ev2 G z (ev2 H z s) := by
  simp [ev2, eval₂_comp]

/-- The derivative `∂_z G` of the coefficients. -/
noncomputable def dX (G : ℝ[X][X]) : ℝ[X][X] := G.sum fun n a => monomial n (derivative a)

theorem coeff_dX (G : ℝ[X][X]) (j : ℕ) : (dX G).coeff j = derivative (G.coeff j) := by
  simp only [dX, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem dX_add (G H : ℝ[X][X]) : dX (G + H) = dX G + dX H := by
  ext j
  simp [coeff_dX]

theorem dX_monomial (n : ℕ) (a : ℝ[X]) : dX (monomial n a) = monomial n (derivative a) := by
  ext j
  rw [coeff_dX]
  simp only [coeff_monomial, Finsupp.single_apply]
  split_ifs <;> simp

/-- The derivative of `z ↦ G(z, σ(z))`. -/
theorem hasDerivAt_ev2 (G : ℝ[X][X]) {σ : ℝ → ℝ} {σ' z : ℝ} (hσ : HasDerivAt σ σ' z) :
    HasDerivAt (fun z => ev2 G z (σ z))
      (ev2 (dX G) z (σ z) + ev2 (derivative G) z (σ z) * σ') z := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext w; simp
    · rw [dX_add, derivative_add]; simp only [ev2_add]; ring
  | monomial n a =>
    have h := ((a.hasDerivAt z).mul (hσ.pow n))
    convert h using 1
    · funext w; simp
    · rw [dX_monomial, derivative_monomial]
      simp only [ev2_monomial, eval_mul, eval_natCast, Pi.pow_apply]
      ring

/-- `(Y G')_j = j G_j`. -/
theorem coeff_X_mul_derivative (G : ℝ[X][X]) (j : ℕ) :
    (X * derivative G).coeff j = G.coeff j * j := by
  cases j with
  | zero => simp
  | succ i => simp [coeff_derivative]

section identity

variable {σ : ℝ → ℝ} {R P₀ P₁ : ℝ[X]}

/-- The polynomials of least degree vanishing at `σ`: a nonzero polynomial of smaller degree
than `m` does not vanish at `σ`. -/
def MinAt (σ : ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ G : ℝ[X][X], (∀ z, ev2 G z (σ z) = 0) → G.degree < m → G = 0

/-- **The derivation identity `D M = m P₁ M`**, coefficientwise: for a monic polynomial `M` of
least degree `m` vanishing at `σ`, where `P₁ (R σ' - σ) = P₀`,
`P₁ R M_j' + j P₁ M_j + (j + 1) P₀ M_{j+1} = m P₁ M_j` for all `j`. -/
theorem coeff_identity (hσ : Differentiable ℝ σ)
    (hrel : ∀ z, P₁.eval z * (R.eval z * deriv σ z - σ z) = P₀.eval z) {M : ℝ[X][X]}
    (hM : M.Monic) (hev : ∀ z, ev2 M z (σ z) = 0) (hmin : MinAt σ M.natDegree) (j : ℕ) :
    P₁ * R * derivative (M.coeff j) + P₁ * (M.coeff j * j) + P₀ * (M.coeff (j + 1) * (j + 1))
      = (M.natDegree : ℝ[X]) * P₁ * M.coeff j := by
  set m := M.natDegree with hm
  set N : ℝ[X][X] := C (P₁ * R) * dX M + C P₁ * (X * derivative M) + C P₀ * derivative M
    - C ((m : ℝ[X]) * P₁) * M with hN
  have hcoeff : ∀ j, N.coeff j = P₁ * R * derivative (M.coeff j) + P₁ * (M.coeff j * j)
      + P₀ * (M.coeff (j + 1) * (j + 1)) - (m : ℝ[X]) * P₁ * M.coeff j := by
    intro j
    simp only [hN, coeff_add, coeff_sub, coeff_C_mul, coeff_dX, coeff_X_mul_derivative,
      coeff_derivative]
  -- `N` vanishes at `σ`
  have hevN : ∀ z, ev2 N z (σ z) = 0 := by
    intro z
    have hd := hasDerivAt_ev2 M (hσ z).hasDerivAt
    have h0 : HasDerivAt (fun z => ev2 M z (σ z)) 0 z := by
      have : (fun z => ev2 M z (σ z)) = fun _ => (0 : ℝ) := funext hev
      rw [this]
      exact hasDerivAt_const z 0
    have hD := hd.unique h0
    have hr := hrel z
    simp only [hN, ev2_sub, ev2_add, ev2_mul, ev2_C, ev2_X, hev z, eval_mul, eval_natCast]
    linear_combination (P₁.eval z * R.eval z) * hD - ev2 (derivative M) z (σ z) * hr
  -- `N` has degree `< m`
  have hdeg : N.degree < m := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [hcoeff k]
    rcases hk.lt_or_eq with hk | hk
    · rw [coeff_eq_zero_of_natDegree_lt hk,
        coeff_eq_zero_of_natDegree_lt (by omega : m < k + 1)]
      simp
    · subst hk
      rw [show M.coeff M.natDegree = 1 from hM.coeff_natDegree,
        coeff_eq_zero_of_natDegree_lt (by omega : M.natDegree < M.natDegree + 1)]
      simp only [derivative_one, mul_zero, zero_add, zero_mul, add_zero, mul_one]
      ring
  have h := congrArg (fun G => G.coeff j) (hmin N hevN hdeg)
  simp only [hcoeff, coeff_zero] at h
  exact sub_eq_zero.mp h

end identity

/-- If `R p' = k p` with `k ≠ 0` and `deg R ≥ 2`, then `p = 0`. -/
theorem eq_zero_of_mul_derivative {R p : ℝ[X]} (hR : 2 ≤ R.natDegree) {k : ℝ} (hk : k ≠ 0)
    (h : R * derivative p = C k * p) : p = 0 := by
  by_contra hp
  have hR0 : R ≠ 0 := by rintro rfl; simp at hR
  by_cases hp0 : p.natDegree = 0
  · rw [derivative_eq_zero.mpr hp0, mul_zero] at h
    exact hp ((mul_eq_zero.mp h.symm).resolve_left (by simpa using hk))
  · have hd0 : derivative p ≠ 0 := fun h0 =>
      hp0 (derivative_eq_zero.mp h0)
    have h1 := congrArg natDegree h
    rw [natDegree_mul hR0 hd0, natDegree_C_mul hk, natDegree_derivative p] at h1
    omega

/-- A polynomial `G` with `G(z, s) = 0` for all `z` outside the zeros of a polynomial `c ≠ 0`
vanishes at all `z`, if `s = σ(z)` with continuous `σ`. -/
theorem ev2_eq_zero_of_mul {σ : ℝ → ℝ} (hσ : Continuous σ) {G : ℝ[X][X]} {c : ℝ[X]}
    (hc : c ≠ 0) (h : ∀ z, c.eval z * ev2 G z (σ z) = 0) (z : ℝ) : ev2 G z (σ z) = 0 := by
  by_contra hne
  have hcont : Continuous fun z => ev2 G z (σ z) := by
    have : (fun z => ev2 G z (σ z)) = fun z => ∑ i ∈ Finset.range (G.natDegree + 1),
        (G.coeff i).eval z * σ z ^ i := by
      funext w; simp [ev2, eval₂_eq_sum_range]
    rw [this]
    exact continuous_finsetSum _ fun i _ => (G.coeff i).continuous.mul (hσ.pow i)
  have hopen : IsOpen {w | ev2 G w (σ w) ≠ 0} := isOpen_ne_fun hcont continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hne
  apply hc
  refine eq_zero_of_infinite_isRoot c (Set.Infinite.mono ?_ (Set.Ioo_infinite (by linarith :
    z - ε < z + ε)))
  intro w hw
  have hw' : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2]
  have := hball hw'
  exact (mul_eq_zero.mp (h w)).resolve_right this

/-- **A monic polynomial of least degree vanishing at `σ`.** If `σ` is continuous and a root of
`Q(Y) - T(z)` with `deg Q ≥ 1`, there is a monic `M` vanishing at `σ` such that no nonzero
polynomial of smaller degree vanishes at `σ`; its degree is at least one. -/
theorem exists_monic_min {σ : ℝ → ℝ} (hσ : Continuous σ) {Q T : ℝ[X]} (hQ : Q.natDegree ≠ 0)
    (hQT : ∀ z, Q.eval (σ z) = T.eval z) :
    ∃ M : ℝ[X][X], M.Monic ∧ 1 ≤ M.natDegree ∧ (∀ z, ev2 M z (σ z) = 0) ∧
      MinAt σ M.natDegree := by
  classical
  set G₀ : ℝ[X][X] := Q.map C - C T with hG₀
  have hG₀ev : ∀ z, ev2 G₀ z (σ z) = 0 := by
    intro z
    simp only [hG₀, ev2_sub, ev2_C]
    rw [ev2, eval₂_map]
    have : ((evalRingHom z).comp C : ℝ →+* ℝ) = RingHom.id ℝ := by ext; simp
    rw [this, eval₂_id, hQT z, sub_self]
  have hdegG₀ : (C T : ℝ[X][X]).degree < (Q.map C).degree := by
    rw [degree_map_eq_of_injective C_injective]
    refine (degree_C_le).trans_lt ?_
    rw [degree_eq_natDegree (by rintro rfl; simp at hQ)]
    exact_mod_cast Nat.pos_of_ne_zero hQ
  have hlcG₀ : G₀.leadingCoeff = C Q.leadingCoeff := by
    rw [hG₀, leadingCoeff_sub_of_degree_lt hdegG₀, leadingCoeff_map_of_injective C_injective]
  have hG₀ne : G₀ ≠ 0 := by
    intro h
    have := congrArg leadingCoeff h
    rw [hlcG₀, leadingCoeff_zero, C_eq_zero, leadingCoeff_eq_zero] at this
    rw [this] at hQ
    simp at hQ
  have hex : ∃ n, ∃ G : ℝ[X][X], G ≠ 0 ∧ (∀ z, ev2 G z (σ z) = 0) ∧ G.natDegree = n :=
    ⟨_, G₀, hG₀ne, hG₀ev, rfl⟩
  set m := Nat.find hex with hmdef
  obtain ⟨P, hP0, hPev, hPm⟩ := Nat.find_spec hex
  have hmin : MinAt σ m := by
    intro G hG hdeg
    by_contra hG0
    have h1 : G.natDegree < m := (natDegree_lt_iff_degree_lt hG0).mpr hdeg
    exact Nat.find_min hex h1 ⟨G, hG0, hG, rfl⟩
  -- the primitive part
  set P' := P.primPart with hP'
  have hP'ev : ∀ z, ev2 P' z (σ z) = 0 := by
    refine ev2_eq_zero_of_mul hσ (c := P.content) (content_eq_zero_iff.not.mpr hP0) fun z => ?_
    have e := congrArg (fun G => ev2 G z (σ z)) (eq_C_content_mul_primPart P)
    simp only [ev2_mul, ev2_C] at e
    rw [← hPev z, e]
  have hP'deg : P'.natDegree = m := by rw [hP', natDegree_primPart, hPm]
  have hP'prim : P'.IsPrimitive := isPrimitive_primPart P
  have hP'0 : P' ≠ 0 := hP'prim.ne_zero
  -- pseudo-division of `G₀` by `P'`
  have hpseudo : ∀ n, ∀ G : ℝ[X][X], G.natDegree = n → ∃ k : ℕ, ∃ A B : ℝ[X][X],
      C (P'.leadingCoeff ^ k) * G = A * P' + B ∧ B.degree < P'.degree := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro G hGn
    by_cases hlt : G.degree < P'.degree
    · exact ⟨0, 0, G, by simp, hlt⟩
    push Not at hlt
    have hG0 : G ≠ 0 := by
      rintro rfl
      rw [degree_zero, le_bot_iff, degree_eq_bot] at hlt
      exact hP'0 hlt
    have hle : P'.natDegree ≤ G.natDegree := natDegree_le_natDegree hlt
    set G' := C P'.leadingCoeff * G - C G.leadingCoeff * X ^ (G.natDegree - P'.natDegree) * P'
      with hG'
    have hlcP : P'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP'0
    have hlcG : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG0
    have hdeg1 : (C P'.leadingCoeff * G).degree = G.degree := degree_C_mul hlcP
    have hdeg2 : (C G.leadingCoeff * X ^ (G.natDegree - P'.natDegree) * P').degree
        = G.degree := by
      rw [degree_mul, degree_C_mul_X_pow _ hlcG, degree_eq_natDegree hP'0,
        degree_eq_natDegree hG0]
      norm_cast
      omega
    have hlc1 : (C P'.leadingCoeff * G).leadingCoeff = P'.leadingCoeff * G.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]
    have hlc2 : (C G.leadingCoeff * X ^ (G.natDegree - P'.natDegree) * P').leadingCoeff
        = P'.leadingCoeff * G.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow]
      ring
    have hG'deg : G'.degree < G.degree := by
      rw [← hdeg1]
      exact degree_sub_lt_left (hdeg1.trans hdeg2.symm) (by
        rw [Ne, ← leadingCoeff_eq_zero, hlc1]; exact mul_ne_zero hlcP hlcG)
        (hlc1.trans hlc2.symm)
    by_cases hG'0 : G' = 0
    · refine ⟨1, C G.leadingCoeff * X ^ (G.natDegree - P'.natDegree), 0, ?_, ?_⟩
      · rw [pow_one, add_zero]
        exact sub_eq_zero.mp hG'0
      · rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (by
          rw [Ne, degree_eq_bot]; exact hP'0)
    have hG'n : G'.natDegree < n := by
      rw [← hGn]
      exact (natDegree_lt_iff_degree_lt hG'0).mpr
        (hG'deg.trans_le (degree_le_natDegree))
    obtain ⟨k, A, B, hAB, hB⟩ := ih _ hG'n G' rfl
    refine ⟨k + 1, A + C (P'.leadingCoeff ^ k * G.leadingCoeff)
      * X ^ (G.natDegree - P'.natDegree), B, ?_, hB⟩
    have e : C (P'.leadingCoeff ^ (k + 1)) * G = C (P'.leadingCoeff ^ k) * G'
        + C (P'.leadingCoeff ^ k) * (C G.leadingCoeff * X ^ (G.natDegree - P'.natDegree) * P') := by
      rw [hG', pow_succ, C_mul]; ring
    rw [e, hAB, C_mul]
    ring
  obtain ⟨k, A, B, hAB, hB⟩ := hpseudo _ G₀ rfl
  have hBev : ∀ z, ev2 B z (σ z) = 0 := by
    intro z
    have h := congrArg (fun G => ev2 G z (σ z)) hAB
    simp only [ev2_mul, ev2_add, hG₀ev z, hP'ev z, mul_zero, zero_add] at h
    exact h.symm
  have hB0 : B = 0 := hmin B hBev (by
    rw [degree_eq_natDegree hP'0, hP'deg] at hB; exact hB)
  rw [hB0, add_zero] at hAB
  -- Gauss' lemma: `P'` divides `G₀`
  have hdvd : P' ∣ G₀ := by
    refine hP'prim.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing ℝ[X]) ?_
    have h1 : P'.map (algebraMap ℝ[X] (FractionRing ℝ[X]))
        ∣ (C (P'.leadingCoeff ^ k) * G₀).map (algebraMap ℝ[X] (FractionRing ℝ[X])) :=
      Polynomial.map_dvd _ ⟨A, by rw [hAB, mul_comm]⟩
    rw [Polynomial.map_mul, map_C] at h1
    have hu : IsUnit (C ((algebraMap ℝ[X] (FractionRing ℝ[X])) (P'.leadingCoeff ^ k))) := by
      refine isUnit_C.mpr (Ne.isUnit ?_)
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective ℝ[X] (FractionRing ℝ[X]))]
      exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hP'0)
    exact hu.dvd_mul_left.mp h1
  obtain ⟨A', hA'⟩ := hdvd
  have hunit : IsUnit P'.leadingCoeff := by
    have h := congrArg leadingCoeff hA'
    rw [leadingCoeff_mul, hlcG₀] at h
    have hQu : IsUnit (C Q.leadingCoeff : ℝ[X]) := isUnit_C.mpr (Ne.isUnit (by
      rw [Ne, leadingCoeff_eq_zero]; rintro rfl; simp at hQ))
    exact isUnit_of_mul_isUnit_left (h ▸ hQu)
  obtain ⟨u, hu⟩ := hunit
  set M := C (↑u⁻¹ : ℝ[X]) * P' with hM
  have hMmon : M.Monic := by
    refine monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [← hu]; simp
  have hMdeg : M.natDegree = m := by
    rw [hM, natDegree_C_mul (Units.ne_zero _), hP'deg]
  refine ⟨M, hMmon, ?_, fun z => by simp [hM, hP'ev z], hMdeg ▸ hmin⟩
  rw [hMdeg]
  by_contra h0
  push Not at h0
  have hm0 : m = 0 := by omega
  rw [← hP'deg] at hm0
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hm0
  have hc0 : c ≠ 0 := by rintro rfl; rw [← hc] at hP'0; simp at hP'0
  apply hc0
  refine eq_zero_of_infinite_isRoot c ?_
  refine Set.infinite_univ.mono fun z _ => ?_
  simp only [Set.mem_ofPred_eq, IsRoot.def]
  have := hP'ev z
  rw [← hc, ev2_C] at this
  exact this

/-- **The third observation in the proof of Theorem `app-thm:nonpoly`** (case `R ∉ 𝒯` without
biases): let `σ` be differentiable and not a polynomial, with `(na-eq:R)` in the form
`P₁ (R σ' - σ) = P₀` (that is `R σ' = σ - q`, `q = -P₀/P₁`), `P₁ ≠ 0`, where `R` is a polynomial
of degree at least two. If `Q(σ(z)) = T(z)` for polynomials `Q, T`, then `Q` is constant. -/
theorem natDegree_eq_zero_of_eval_comp {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hP : ¬ AnalyticStatement.IsPoly σ) {R P₀ P₁ : ℝ[X]} (hP₁ : P₁ ≠ 0) (hR : 2 ≤ R.natDegree)
    (hrel : ∀ z, P₁.eval z * (R.eval z * deriv σ z - σ z) = P₀.eval z) {Q T : ℝ[X]}
    (hQT : ∀ z, Q.eval (σ z) = T.eval z) : Q.natDegree = 0 := by
  by_contra hQ
  obtain ⟨M, hMmon, hm1, hMev, hMmin⟩ := exists_monic_min hσ.continuous hQ hQT
  set m := M.natDegree with hm
  -- the coefficient of `Y^{m-1}` gives the polynomial `μ` with `R μ' = μ - q`
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hid := coeff_identity hσ hrel hMmon hMev hMmin m'
  rw [show M.coeff (m' + 1) = 1 by rw [← hm']; exact hMmon.coeff_natDegree] at hid
  rw [← hm] at hid
  set μ : ℝ[X] := -(C ((m : ℝ)⁻¹) * M.coeff m') with hμ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hμrel : P₁ * (R * derivative μ - μ) = P₀ := by
    have hmC : (C (m : ℝ) : ℝ[X]) * C ((m : ℝ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hmR, C_1]
    have hcast : ((m' : ℝ[X]) + 1) = C (m : ℝ) := by rw [hm']; simp
    have hcast' : ((m : ℕ) : ℝ[X]) = C (m : ℝ) := by simp
    rw [hcast'] at hid
    simp only [hμ, derivative_mul, derivative_neg, derivative_C, zero_mul, zero_add]
    linear_combination (-C ((m : ℝ)⁻¹)) * hid
      + (C ((m : ℝ)⁻¹) * P₁ * M.coeff m') * hcast + P₀ * hmC + (C ((m : ℝ)⁻¹) * P₀) * hcast
  -- `δ = σ - μ` satisfies `R δ' = δ`
  set δ : ℝ → ℝ := fun z => σ z - μ.eval z with hδ
  have hδd : Differentiable ℝ δ := hσ.sub (Polynomial.differentiable μ)
  have hδrel : ∀ z, P₁.eval z * (R.eval z * deriv δ z - δ z) = (0 : ℝ[X]).eval z := by
    intro z
    have hd : deriv δ z = deriv σ z - (derivative μ).eval z := by
      exact ((hσ z).hasDerivAt.sub (μ.hasDerivAt z)).deriv
    have h1 := congrArg (fun p => p.eval z) hμrel
    simp only [eval_mul, eval_sub] at h1
    rw [hd, eval_zero]
    simp only [hδ]
    linear_combination hrel z - h1
  -- the shifted minimal polynomial
  set M' := M.comp (X + C μ) with hM'
  have hXμ : (X + C μ : ℝ[X][X]).natDegree = 1 := natDegree_X_add_C μ
  have hM'mon : M'.Monic := hMmon.comp (monic_X_add_C μ) (by rw [hXμ]; norm_num)
  have hM'deg : M'.natDegree = m := by rw [hM', natDegree_comp, hXμ, mul_one]
  have hM'ev : ∀ z, ev2 M' z (δ z) = 0 := by
    intro z
    rw [hM', ev2_comp]
    simp [hδ, hMev z]
  have hM'min : MinAt δ M'.natDegree := by
    intro G hG hdeg
    have hev' : ∀ z, ev2 (G.comp (X - C μ)) z (σ z) = 0 := by
      intro z
      rw [ev2_comp]
      have := hG z
      simpa [hδ] using this
    have hdeg' : (G.comp (X - C μ)).degree < M.natDegree := by
      rw [hM'deg] at hdeg
      by_cases hG0 : G = 0
      · rw [hG0, zero_comp, degree_zero]; exact WithBot.bot_lt_coe _
      have hc : (G.comp (X - C μ)).natDegree = G.natDegree := by
        rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      calc (G.comp (X - C μ)).degree ≤ (G.comp (X - C μ)).natDegree := degree_le_natDegree
        _ = G.natDegree := by rw [hc]
        _ < M.natDegree := by
          rw [← hm]; exact_mod_cast (natDegree_lt_iff_degree_lt hG0).mpr hdeg
    have h0 := hMmin _ hev' hdeg'
    have := congrArg (fun H => H.comp (X + C μ)) h0
    simpa [comp_assoc] using this
  -- the coefficients `d_j`, `j < m`, vanish
  have hcoef : ∀ j < m, M'.coeff j = 0 := by
    intro j hj
    have h := coeff_identity hδd hδrel hM'mon hM'ev hM'min j
    rw [hM'deg] at h
    simp only [zero_mul, add_zero] at h
    have h2 : P₁ * (R * derivative (M'.coeff j) - C ((m : ℝ) - j) * M'.coeff j) = 0 := by
      have hcast : ((m : ℕ) : ℝ[X]) = C (m : ℝ) := by simp
      have hcast2 : ((j : ℕ) : ℝ[X]) = C (j : ℝ) := by simp
      rw [hcast, hcast2] at h
      rw [C_sub]
      linear_combination h
    have h3 := (mul_eq_zero.mp h2).resolve_left hP₁
    refine eq_zero_of_mul_derivative hR (k := (m : ℝ) - j) ?_ (sub_eq_zero.mp h3)
    have : (j : ℝ) < m := by exact_mod_cast hj
    linarith
  have hM'X : M' = X ^ m := by
    apply AddMonoidAlgebra.coeff_inj.mp
    refine Finsupp.ext fun j => ?_
    rw [coeff_X_pow]
    rcases lt_trichotomy j m with hj | hj | hj
    · rw [hcoef j hj]; simp [show j ≠ m by omega]
    · rw [hj, ← hM'deg, hM'mon.coeff_natDegree]; simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [show j ≠ m by omega]
  apply hP
  refine ⟨μ, funext fun z => ?_⟩
  have h := hM'ev z
  rw [hM'X] at h
  simp only [ev2, eval₂_X_pow] at h
  have := pow_eq_zero_iff (n := m) (by omega) |>.mp h
  simp only [hδ] at this
  linarith

end NonPoly

end ConservationLaws
