/-
The case "`R ∉ 𝒯` without biases" of the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`): `R` is not exact at any layer
below a layer where the induction hypothesis holds.

* `ExactCl.laurent`: **"the components of an exact pair are Laurent polynomials"** for `R`
  exact in the cleared form `P₁(u) F^x φ = P₂(u)`: `z^N P₂ = P₁ T` with a polynomial `T`
  (the remark of the subsection, `laurent_of_scale`, with the scale of the row of the neuron).
* `rInT_of_eval`: if `R = c z` away from `0` and the zeros of `P₁`, then `R ∈ 𝒯`.
* `notExactBelow_unbiased`: **`NotExactBelow False A` for `R ∉ 𝒯`**. Let `k` be the least
  layer at which `R` is exact. Then `R` is a Laurent polynomial; it is a polynomial of degree at
  least two ("second observation": by `ExactAt.laurent_two_le_deg` if the layer `k - 1` has
  several neurons, by the first assertion of Lemma `na-lem:single` (b) if it has one neuron); the
  induction `laurentTrivialAt_of_le` makes `(R, 0)` trivial at the layer `k`, so `R ∈ 𝒯`.
* `noLaw_withoutBiases_nonPoly_unified`: Theorem `app-thm:nonpoly` without biases.

The observations of the case use the relation `na-eq:R` only through the independence of `1, σ`
over the polynomials (`RelData`); the third observation is the paper's argument for a polynomial
`R` of degree at least two (`RelData.natDegree_eq_zero_of_eval_comp`), which uses only that `σ`
is not a polynomial.
-/
import ConservationLaws.NonPoly.PairsInduction
import ConservationLaws.NonPoly.StepT

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology Classical ContDiff
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation AnalyticStatement

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### The Laurent form of an exact rational function -/

/-- **The components of an exact pair are Laurent polynomials**, for `R = P₂ / P₁` exact in the
cleared form at a neuron of a layer `m + 1 ≥ 1` of a network without biases: `z^N P₂ = P₁ T` for
some `N` and some polynomial `T`. -/
theorem ExactCl.laurent {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ} (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩))
    {P₁ P₂ : ℝ[X]} (hP₁ : P₁ ≠ 0) (hex : ExactCl False σ ⟨⟨m + 1, hm⟩, j⟩ P₁ P₂) :
    ∃ (N : ℕ) (T : ℝ[X]), X ^ N * P₂ = P₁ * T := by
  have hσc : ContDiff ℝ ∞ σ := hσ.contDiff
  set v : LayeredVertex d := ⟨⟨m + 1, hm⟩, j⟩ with hv
  have hnb : ¬ (layered d False).biased v := not_biased_false v
  obtain ⟨O, hO, hOne, φ, -, hid⟩ := hex
  obtain ⟨θ₁, hθ₁O, hθ₁n⟩ := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm j
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  set u : ℝ → ℝ := fun x => pa σ θ₁ x v with hu
  have hucont : Continuous u :=
    continuous_iff_continuousAt.mpr fun x => (analyticAt_pa_input hσ θ₁ v x).continuousAt
  -- `u` takes infinitely many nonzero values
  have hinf : (u '' {x | u x ≠ 0}).Infinite := by
    obtain ⟨x, x', hxx⟩ := hθ₁n
    have hxx' : u x ≠ u x' := hxx
    have hsub : Icc (min (u x) (u x')) (max (u x) (u x')) \ {0} ⊆ u '' {x | u x ≠ 0} := by
      rintro z ⟨hz, hz0⟩
      obtain ⟨y, hy⟩ : z ∈ range u := by
        rcases le_total (u x) (u x') with hl | hl
        · exact intermediate_value_univ x x' hucont (by simpa [hl] using hz)
        · exact intermediate_value_univ x' x hucont (by simpa [hl] using hz)
      exact ⟨y, by rw [mem_ofPred_eq, hy]; exact hz0, hy⟩
    have hlt : min (u x) (u x') < max (u x) (u x') := by
      rcases lt_or_gt_of_ne hxx' with hl | hl
      · simp [hl, hl.le]
      · simp [hl, hl.le]
    exact ((Icc_infinite hlt).sdiff (finite_singleton 0)).mono hsub
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℝ), ∃ w ∈ varSp σ θ₁ v, ∀ x ∈ {x | u x ≠ 0},
      P₁.eval (s * u x) * w x = P₂.eval (s * u x) + s ^ 2 * (fun _ => (0 : ℝ)) (s * u x) := by
    have hI : ∀ᶠ s in 𝓝 (1 : ℝ), scaleRow v s θ₁ ∈ O ∧ s ≠ 0 := by
      refine ((continuous_scaleRow v θ₁).continuousAt.eventually_mem ?_).and
        (eventually_ne_nhds one_ne_zero)
      show O ∈ 𝓝 (scaleRow v 1 θ₁)
      rw [scaleRow_one]
      exact hO.mem_nhds hθ₁O
    refine (hI.filter_mono nhdsWithin_le_nhds).frequently.mono fun s hs => ?_
    obtain ⟨hsO, hs0⟩ := hs
    refine ⟨_, varSp_scaleRow_le hσc hnb hs0 θ₁
      (fderiv_gradient_mem_varSp σ φ (scaleRow v s θ₁) v), fun x _ => ?_⟩
    have h1 := hid _ hsO x
    rw [pa_scaleRow σ hnb] at h1
    rw [h1, mul_zero, add_zero]
  have hD0 : ∃ z, P₁.eval z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP₁ (Polynomial.funext fun z => by simpa using hall z)
  obtain ⟨N, T₁, _T₂, hT⟩ := laurent_of_scale (W := varSp σ θ₁ v) (S := {x | u x ≠ 0})
    (u := u) (D := fun z => P₁.eval z) (Ψ₁ := fun z => P₂.eval z) (Ψ₂ := fun _ => 0)
    (AnalyticOnNhd.eval_polynomial P₁) hD0 (AnalyticOnNhd.eval_polynomial P₂)
    analyticOnNhd_const (fun x hx => hx) hinf hfreq
  exact ⟨N, T₁, Polynomial.funext fun z => by simpa using (hT z).1⟩

/-! ### `R ∈ 𝒯` -/

/-- The points `z ≠ 0` with `P(z) ≠ 0` form an infinite set, for `P ≠ 0`. -/
theorem infinite_ne_zero_eval {P : ℝ[X]} (hP : P ≠ 0) :
    {z : ℝ | z ≠ 0 ∧ P.eval z ≠ 0}.Infinite := by
  have hf := Polynomial.finite_setOfPred_isRoot (mul_ne_zero X_ne_zero hP)
  refine hf.infinite_compl.mono fun z hz => ?_
  simp only [mem_compl_iff, mem_ofPred_eq, IsRoot, eval_mul, eval_X] at hz
  exact ⟨left_ne_zero_of_mul hz, right_ne_zero_of_mul hz⟩

/-- **`R ∈ 𝒯` without biases**: if `P₁(z) · c z = -P₂(z)` away from `0` and the zeros of `P₁`,
then `R = -P₂/P₁ = c z`. -/
theorem rInT_of_eval {σ : ℝ → ℝ} (A : RelData σ) (c : ℝ)
    (hc : ∀ z, z ≠ 0 → A.P1.eval z ≠ 0 → A.P1.eval z * (c * z) = (-A.P2).eval z) :
    RInT False A := by
  refine ⟨-c, 0, fun _ => rfl, ?_⟩
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((infinite_ne_zero_eval A.hP1).mono fun z hz => ?_)
  have := hc z hz.1 hz.2
  simp only [mem_ofPred_eq, eval_mul, eval_add, eval_C, eval_X, eval_neg] at this ⊢
  linear_combination this

/-! ### `R` is not exact -/

/-- **`R ∉ 𝒯` is not exact below the induction hypothesis**, without biases (case "`R ∉ 𝒯`
without biases" of the proof of Theorem `app-thm:nonpoly`). -/
theorem notExactBelow_unbiased {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hP : ¬ IsPoly σ)
    (A : RelData σ) (hT : ¬ RInT False A) : NotExactBelow False A := by
  intro h d hd hd0 m hm1 hlaw l hex
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact hP ⟨C c, funext fun z => by simp [hc z]⟩
  -- the least layer `k₀ + 1` at which `R` is exact
  set P : ℕ → Prop := fun k => ∃ (hk : k + 1 < h + 1) (i : Fin (d ⟨k + 1, hk⟩)),
    ExactCl False σ ⟨⟨k + 1, hk⟩, i⟩ A.P1 (-A.P2) with hPdef
  have hPk : ∃ k, P k := ⟨m, hm1, l, hex⟩
  obtain ⟨k₀, ⟨hk₀, j₀, hex₀⟩, hmin, hle⟩ : ∃ k₀, P k₀ ∧ (∀ k < k₀, ¬ P k) ∧ k₀ ≤ m :=
    ⟨Nat.find hPk, Nat.find_spec hPk, fun k hk => Nat.find_min hPk hk,
      Nat.find_min' hPk ⟨hm1, l, hex⟩⟩
  have hlaw' : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ k₀ + 1 → NoLawAt False σ v :=
    fun v h0 hv => hlaw v h0 (by omega)
  have hnex' : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < k₀ + 1 →
      ¬ ExactCl False σ v A.P1 (-A.P2) := by
    rintro ⟨⟨l', hl'⟩, i⟩ h0 hlt hexv
    simp only at h0 hlt
    obtain ⟨l'', rfl⟩ : ∃ l'', l' = l'' + 1 := ⟨l' - 1, by omega⟩
    exact hmin l'' (by omega) ⟨hl', i, hexv⟩
  -- the Laurent polynomial `R = T / z^N`
  obtain ⟨N, T, hNT⟩ := ExactCl.laurent hσ hc hd hd0 hk₀ j₀ A.hP1 hex₀
  set r : ℤ → ℝ := lcoeff T N with hr
  set S : Finset ℤ := lexps N T.natDegree with hS
  set Af : ℝ → ℝ := fun z => ∑ e ∈ S, r e * z ^ e with hAf
  have hAfT : ∀ z, z ≠ 0 → Af z = T.eval z / z ^ N := fun z hz =>
    (eval_div_pow_eq_sum le_rfl hz).symm
  have hcl : ∀ z, z ≠ 0 → A.P1.eval z ≠ 0 → A.P1.eval z * Af z = (-A.P2).eval z := by
    intro z hz _
    have h1 := congrArg (eval z) hNT
    simp only [eval_mul, eval_pow, eval_X] at h1
    rw [hAfT z hz]
    field_simp
    linear_combination -h1
  have hrS : ∀ e ∉ S, r e = 0 := fun e he => lcoeff_eq_zero_of_notMem le_rfl he
  have hexA : ExactAt False σ ⟨⟨k₀ + 1, hk₀⟩, j₀⟩ Af (fun _ => 0) :=
    ExactCl.exactAt hσ hc hd hd0 hk₀ j₀ A.hP1 hex₀ hcl
  have hRT : ¬ ∃ c : ℝ, ∀ z, Af z = c * z := fun ⟨c, hc'⟩ =>
    hT (rInT_of_eval A c fun z hz hP1 => by rw [← hc' z]; exact hcl z hz hP1)
  -- a trivial `R` lies in `𝒯`
  have htriv : (∀ e ∈ S, e ≠ 1 → r e = 0) → False := by
    intro h1
    refine hT (rInT_of_eval A (r 1) fun z hz hP1 => ?_)
    have e1 : Af z = r 1 * z := by
      simp only [hAf]
      rw [Finset.sum_eq_single 1 (fun e he hne => by rw [h1 e he hne, zero_mul])
        (fun h1S => by rw [hrS 1 h1S, zero_mul]), zpow_one]
    rw [← e1]
    exact hcl z hz hP1
  -- `R` is a polynomial of degree at least two if `k₀ + 1 ≥ 2`
  have hpoly : 2 ≤ k₀ + 1 → ∃ R : ℝ[X], 2 ≤ R.natDegree ∧ A.P2 = -(R * A.P1) := by
    intro hk2
    obtain ⟨k', rfl⟩ : ∃ k', k₀ = k' + 1 := ⟨k₀ - 1, by omega⟩
    have hm1' : k' + 1 < h + 1 := by omega
    have key : (∀ e : ℤ, e < 0 → r e = 0) ∧ ∃ e : ℤ, 2 ≤ e ∧ r e ≠ 0 := by
      by_cases hd1 : d ⟨k' + 1, hm1'⟩ = 1
      · have hodd := exactAt_laurent_odd hd (m := k') hk₀ hd1 j₀ hσ hc hd0 hexA S r
          (fun _ => 0) (fun z _ => rfl) (fun z _ => by simp) rfl
        refine ⟨fun e he => ?_, ?_⟩
        · by_cases heS : e ∈ S
          · by_contra hne
            have := ((hodd e heS).1 hne).1
            omega
          · exact hrS e heS
        · by_contra hall
          push Not at hall
          refine htriv fun e he he1 => ?_
          by_contra hne
          have hpos := ((hodd e he).1 hne).1
          exact hne (hall e (by omega))
      · have h2 : 1 < d ⟨k' + 1, hm1'⟩ := by
          have := hd ⟨k' + 1, hm1'⟩
          omega
        have hi : (⟨0, by omega⟩ : Fin (d ⟨k' + 1, hm1'⟩)) ≠ ⟨1, h2⟩ := by
          simp [Fin.ext_iff]
        exact hexA.laurent_two_le_deg hσ A hd hd0 hk₀ hm1'
          (fun i => hlaw _ (by simp) (by simp; omega))
          (fun i => hnex' _ (by simp) (by simp)) j₀ hi S r (fun _ => rfl) hrS hRT
    obtain ⟨hneg, e₀, he₀, hr₀⟩ := key
    have hdvd : X ^ N ∣ T := by
      rw [X_pow_dvd_iff]
      intro i hi
      have := hneg ((i : ℤ) - N) (by omega)
      simp only [hr, lcoeff] at this
      rwa [ite_eq_left (by omega), show ((i : ℤ) - N + N).toNat = i by omega] at this
    obtain ⟨T', rfl⟩ := hdvd
    have h2 : -A.P2 = A.P1 * T' :=
      mul_left_cancel₀ (pow_ne_zero N (X_ne_zero (R := ℝ))) (by rw [hNT]; ring)
    refine ⟨T', ?_, ?_⟩
    · have hco : T'.coeff e₀.toNat ≠ 0 := by
        simp only [hr, lcoeff] at hr₀
        rwa [ite_eq_left (by omega), show (e₀ + N).toNat = e₀.toNat + N by omega,
          coeff_X_pow_mul] at hr₀
      have := le_natDegree_of_ne_zero hco
      omega
    · show A.P2 = -(T' * A.P1)
      rw [← neg_neg A.P2, h2]
      ring
  -- the induction makes `(R, 0)` trivial at the layer `k₀ + 1`
  have hLT := laurentTrivialAt_of_le hσ A hd hd0 (k₀ + 1) hpoly hlaw' hnex'
    ⟨⟨k₀ + 1, hk₀⟩, j₀⟩ (by simp) le_rfl
  exact htriv fun e he he1 => (hLT Af (fun _ => 0) S r (fun _ => 0) hexA (fun z _ => rfl)
    (fun z _ => by simp) rfl e he he1).1

/-! ### The theorem -/

/-- **Theorem `app-thm:nonpoly` without biases, in the form about `C¹` laws**: for `σ` analytic
and not a polynomial, every `C¹` conservation law of a layered network without biases of depth at
least two, on a connected open set, is constant. -/
theorem noLaw_withoutBiases_nonPoly_unified {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hP : ¬ IsPoly σ)
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) {U : Set (layered d False).Param}
    (hU : IsOpen U) (hconn : IsPreconnected U) {H : (layered d False).Param → ℝ}
    (hH1 : ContDiffOn ℝ 1 H U)
    (horth : ∀ θ ∈ U, ∀ x o, ⟪∇ H θ, ((layered d False).family σ ∅).field θ x o⟫ = 0)
    {θ θ' : (layered d False).Param} (hθ : θ ∈ U) (hθ' : θ' ∈ U) : H θ = H θ' :=
  noLaw_withoutBiases_nonPoly_of_notExact hσ hP
    (fun A hA => notExactBelow_unbiased hσ hP A hA) d hh hd hU hconn hH1 horth hθ hθ'

end NonPoly

end ConservationLaws
