/-
The induction "every exact pair `(A, B)` at depth `j` with `B_{-1} = 0` is trivial" of the case
"`R ∉ 𝒯` without biases" in the proof of Theorem `app-thm:nonpoly`
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`, last paragraph), for Laurent pairs
`A z = ∑_{e ∈ S} a_e z^e`, `B z = ∑_{e ∈ S} b_e z^e`.

* `ExactAt.congr_ne_zero`: at a neuron of a layer `ℓ ≥ 1`, an exact pair may be changed at
  `z = 0`; this bridges the forms `∀ z` and `∀ z ≠ 0` of the Laurent hypothesis.
* `ExactAt.laurent_trivial_one`: **depth one** ("For `j = 1` we have `V_1 = span{x}` and
  `u = ω x` …"). No hypothesis on `R` or on laws is needed, and neither is `b_{-1} = 0`.
* `laurentTrivialAt_of_le`: **the induction** up to a layer `k` such that the scalar networks
  ending at the layers `1, …, k` have only constant laws and `R` is not exact below `k`, in the
  form `LaurentTrivialAt` (`DescentLaurent.lean`) at every neuron of the layers `1, …, k`. The
  step through a layer with several neurons is `ExactAt.laurent_trivial_several`, the step
  through a layer with one neuron is Lemma `na-lem:single` (b) (`exactAt_laurent_trivial`).
-/
import ConservationLaws.NonPoly.PairsSeveral
import ConservationLaws.NonPoly.LawSpace
import ConservationLaws.NonPoly.DescentStep

namespace ConservationLaws

namespace NonPoly

open scoped Topology Classical ContDiff
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### Depth one -/

/-- Three powers `y^p, y^q, y^r` with distinct exponents are linearly independent on a nonempty
open set of reals of one sign. -/
theorem zpow_indep3 {p q r : ℤ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hs : U ⊆ Ioi 0 ∨ U ⊆ Iio 0) {c₁ c₂ c₃ : ℝ}
    (h : ∀ y ∈ U, c₁ * y ^ p + c₂ * y ^ q + c₃ * y ^ r = 0) : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hinj : Function.Injective ![p, q, r] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have := eq_zero_of_sum_mul_zpow_eq_zero hinj ![c₁, c₂, c₃] hU hne hs
    (fun y hy => by simpa [Fin.sum_univ_three] using h y hy)
  exact ⟨by simpa using congrFun this 0, by simpa using congrFun this 1,
    by simpa using congrFun this 2⟩

/-- A nonempty open set of reals contains a nonempty open set of one sign. -/
theorem exists_open_one_sign {J : Set ℝ} (hJ : IsOpen J) (hJne : J.Nonempty) :
    ∃ U ⊆ J, IsOpen U ∧ U.Nonempty ∧ (U ⊆ Ioi 0 ∨ U ⊆ Iio 0) := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : J ⊆ {0} := fun x hx => hall x hx
    exact (infinite_of_isOpen hJ hJne) ((finite_singleton 0).subset hsub)
  rcases lt_or_gt_of_ne hx0 with hl | hl
  · exact ⟨J ∩ Iio 0, inter_subset_left, hJ.inter isOpen_Iio, ⟨x, hx, hl⟩,
      Or.inr inter_subset_right⟩
  · exact ⟨J ∩ Ioi 0, inter_subset_left, hJ.inter isOpen_Ioi, ⟨x, hx, hl⟩,
      Or.inl inter_subset_right⟩

/-- **Every exact Laurent pair at depth one is trivial** (last paragraph of the proof of Theorem
`app-thm:nonpoly`, `j = 1`): `V_1 = span{x}` and `u = ω x`, so `A_n u^n + t B_{n-2} u^{n-2}`
(equation `na-eq:cn`) is a multiple of `x` only if `a_n = 0` for `n ≠ 1` and `b_{n-2} = 0` for
`n ≠ 3`. -/
theorem ExactAt.laurent_trivial_one {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hd : ∀ ℓ, 0 < d ℓ) (hk : 1 < h + 1) (j : Fin (d ⟨1, hk⟩)) {Af Bf : ℝ → ℝ}
    (hex : ExactAt False σ ⟨⟨1, hk⟩, j⟩ Af Bf) (S : Finset ℤ) (a b : ℤ → ℝ)
    (hA : ∀ z, Af z = ∑ e ∈ S, a e * z ^ e) (hB : ∀ z, Bf z = ∑ e ∈ S, b e * z ^ e)
    (ha : ∀ e ∉ S, a e = 0) (hb : ∀ e ∉ S, b e = 0) :
    ∀ e, e ≠ 1 → a e = 0 ∧ b e = 0 := by
  have hσs : ContDiff ℝ ∞ σ := hσ.contDiff
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set v : LayeredVertex d := ⟨⟨1, hk⟩, j⟩ with hv
  have hnb : ¬ (layered d False).biased v := not_biased_false v
  obtain ⟨O, hO, hOne, J, hJ, hJne, hmem⟩ := hex.coeff_mem_varSp hσs hnb S a b hA hB ha hb
  -- a parameter with `ω ≠ 0`
  set W : (layered d False).Param → ℝ := fun θ => ∑ i : Fin (d 0), Graph.weight θ ⟨0, i⟩ v
    with hW
  have hS : Dense {θ : (layered d False).Param | W θ ≠ 0} := by
    have han : AnalyticOnNhd ℝ W univ := by
      intro θ _
      have e : W = ⇑(∑ i : Fin (d 0), (Graph.weightL (G := layered d False) ⟨0, i⟩ v :
          (layered d False).Param →L[ℝ] ℝ)) := by
        funext θ
        simp [hW]
      rw [e]
      exact ContinuousLinearMap.analyticAt _ _
    refine dense_ne_zero han (e₀ := onesParam) ?_
    have h1 : ∀ i : Fin (d 0), Graph.weight (onesParam (d := d) (wb := False)) ⟨0, i⟩ v = 1 :=
      fun i => by
        rw [weight_onesParam, ite_eq_left (show (layered d False).adj ⟨0, i⟩ v from rfl)]
    simp only [hW, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact Nat.cast_ne_zero.mpr (hd 0).ne'
  obtain ⟨θ₀, hθ₀O, hθ₀W⟩ := hS.inter_open_nonempty O hO hOne
  have hW0 : W θ₀ ≠ 0 := hθ₀W
  have htw : tw θ₀ v ≠ 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW0
    have h1 : Graph.weight θ₀ ⟨0, i⟩ v ^ 2 ≤ ∑ a, Graph.weight θ₀ a v ^ 2 :=
      Finset.single_le_sum (f := fun a => Graph.weight θ₀ a v ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ _)
    have h2 : 0 < Graph.weight θ₀ ⟨0, i⟩ v ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
    unfold tw
    have : 0 < (1 / 2 : ℝ) * ∑ a, Graph.weight θ₀ a v ^ 2 :=
      mul_pos (by norm_num) (lt_of_lt_of_le h2 h1)
    exact this.ne'
  obtain ⟨U, hUJ, hU, hUne, hUs⟩ := exists_open_one_sign hJ hJne
  -- the relation for each `n`
  have hrel : ∀ n : ℤ, ∃ c : ℝ, ∀ y ∈ U, -c * y ^ (1 : ℤ) + a n * W θ₀ ^ n * y ^ n
      + tw θ₀ v * b (n - 2) * W θ₀ ^ (n - 2) * y ^ (n - 2) = 0 := by
    intro n
    obtain ⟨w, ⟨g, rfl⟩, hwx⟩ := hmem θ₀ hθ₀O n
    refine ⟨∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ v, fun y hy => ?_⟩
    have h1 := hwx y (hUJ hy)
    have h2 : varMap σ θ₀ v g y = (∑ i : Fin (d 0), Graph.weight g ⟨0, i⟩ v) * y := by
      show fderiv ℝ (fun θ' => pa σ θ' y v) θ₀ g = _
      rw [fderiv_pa_one hσd hd θ₀ g y hk j, Graph.bias_of_not_biased _ hnb, add_zero]
    rw [h2, pa_one σ hd θ₀ y hk j, Graph.bias_of_not_biased _ hnb, add_zero] at h1
    rw [zpow_one]
    simp only [hW] at h1 ⊢
    rw [mul_zpow, mul_zpow] at h1
    linear_combination -h1
  have hgen : ∀ n : ℤ, n ≠ 1 → n ≠ 3 → a n = 0 ∧ b (n - 2) = 0 := by
    intro n h1 h3
    obtain ⟨c, hc⟩ := hrel n
    obtain ⟨-, k2, k3⟩ := zpow_indep3 (p := 1) (q := n) (r := n - 2) (Ne.symm h1)
      (by omega) (by omega) hU hUne hUs (c₁ := -c) (c₂ := a n * W θ₀ ^ n)
      (c₃ := tw θ₀ v * b (n - 2) * W θ₀ ^ (n - 2)) hc
    refine ⟨(mul_eq_zero.mp k2).resolve_right (zpow_ne_zero _ hW0), ?_⟩
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k3).resolve_right (zpow_ne_zero _ hW0))).resolve_left
      htw
  have hone : b (-1) = 0 := by
    obtain ⟨c, hc⟩ := hrel 1
    obtain ⟨-, k2, -⟩ := zpow_indep3 (p := 1) (q := -1) (r := 2) (by norm_num) (by norm_num)
      (by norm_num) hU hUne hUs (c₁ := -c + a 1 * W θ₀ ^ (1 : ℤ))
      (c₂ := tw θ₀ v * b (-1) * W θ₀ ^ (-1 : ℤ)) (c₃ := 0) (fun y hy => by
        have := hc y hy
        norm_num at this ⊢
        linear_combination this)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp k2).resolve_right (zpow_ne_zero _ hW0))).resolve_left
      htw
  have hthree : a 3 = 0 := by
    obtain ⟨c, hc⟩ := hrel 3
    obtain ⟨-, k2, -⟩ := zpow_indep3 (p := 1) (q := 3) (r := 2) (by norm_num) (by norm_num)
      (by norm_num) hU hUne hUs (c₁ := -c + tw θ₀ v * b 1 * W θ₀ ^ (1 : ℤ))
      (c₂ := a 3 * W θ₀ ^ (3 : ℤ)) (c₃ := 0) (fun y hy => by
        have := hc y hy
        norm_num at this ⊢
        linear_combination this)
    exact (mul_eq_zero.mp k2).resolve_right (zpow_ne_zero _ hW0)
  intro e he
  constructor
  · by_cases h3 : e = 3
    · rw [h3]; exact hthree
    · exact (hgen e he h3).1
  · by_cases h1 : e = -1
    · rw [h1]; exact hone
    · have := (hgen (e + 2) (by omega) (by omega)).2
      simpa using this

/-! ### Changing an exact pair at `z = 0` -/

/-- **An exact pair may be changed at `z = 0`** at a neuron of a layer `m + 1 ≥ 1`, for `σ`
analytic and not constant: near a parameter and an input with `u ≠ 0` only the values of the
pair away from `0` enter. -/
theorem ExactAt.congr_ne_zero {wb : Prop} {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ}
    (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩)) {A B A' B' : ℝ → ℝ}
    (hex : ExactAt wb σ ⟨⟨m + 1, hm⟩, j⟩ A B) (hA : ∀ z, z ≠ 0 → A' z = A z)
    (hB : ∀ z, z ≠ 0 → B' z = B z) : ExactAt wb σ ⟨⟨m + 1, hm⟩, j⟩ A' B' := by
  set v : LayeredVertex d := ⟨⟨m + 1, hm⟩, j⟩ with hv
  obtain ⟨O, hO, hOne, J, hJ, hJne, φ, hφ, hid⟩ := hex
  obtain ⟨θ₀, hθ₀O, hθ₀n⟩ := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm j
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  have hu₀ : ∃ x, pa σ θ₀ x v ≠ 0 := by
    obtain ⟨x, x', hxx⟩ := hθ₀n
    by_contra hall
    push Not at hall
    exact hxx (by show pa σ θ₀ x v = pa σ θ₀ x' v; rw [hall x, hall x'])
  obtain ⟨x₀, hx₀J, hx₀⟩ := (dense_ne_zero (fun x _ => analyticAt_pa_input hσ θ₀ v x)
    hu₀.choose_spec).inter_open_nonempty J hJ hJne
  have hcont : Continuous (fun q : (layered d wb).Param × ℝ => pa σ q.1 q.2 v) :=
    (contDiff_pa_prod (n := 0) hσ v).continuous
  set W := (O ×ˢ J) ∩ {q : (layered d wb).Param × ℝ | pa σ q.1 q.2 v ≠ 0} with hW
  have hWo : IsOpen W := (hO.prod hJ).inter (isOpen_ne_fun hcont continuous_const)
  obtain ⟨U, J', hU, hJ', hθU, hxJ', hUJ⟩ :=
    isOpen_prod_iff.mp hWo θ₀ x₀ ⟨⟨hθ₀O, hx₀J⟩, hx₀⟩
  refine ⟨U ∩ O, hU.inter hO, ⟨θ₀, hθU, hθ₀O⟩, J', hJ', ⟨x₀, hxJ'⟩, φ,
    hφ.mono inter_subset_right, fun θ hθ x hx => ?_⟩
  have hq : (θ, x) ∈ W := hUJ ⟨hθ.1, hx⟩
  rw [hid θ hθ.2 x hq.1.2, hA _ hq.2, hB _ hq.2]

/-! ### The induction -/

/-- The Laurent form `∀ z` with vanishing coefficients outside `S`, from the form `∀ z ≠ 0`. -/
theorem exactAt_laurent_extend {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ}
    (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩)) {Af Bf : ℝ → ℝ}
    (hex : ExactAt False σ ⟨⟨m + 1, hm⟩, j⟩ Af Bf) (S : Finset ℤ) (a b : ℤ → ℝ)
    (hA : ∀ z ≠ 0, Af z = ∑ e ∈ S, a e * z ^ e) (hB : ∀ z ≠ 0, Bf z = ∑ e ∈ S, b e * z ^ e) :
    ExactAt False σ ⟨⟨m + 1, hm⟩, j⟩
      (fun z => ∑ e ∈ S, (if e ∈ S then a e else 0) * z ^ e)
      (fun z => ∑ e ∈ S, (if e ∈ S then b e else 0) * z ^ e) := by
  refine hex.congr_ne_zero hσ hc hd hd0 hm j (fun z hz => ?_) (fun z hz => ?_)
  · rw [hA z hz]
    exact Finset.sum_congr rfl fun e he => by simp only [he, ↓reduceIte]
  · rw [hB z hz]
    exact Finset.sum_congr rfl fun e he => by simp only [he, ↓reduceIte]

/-- **The induction "every exact pair at depth `j ≤ k` with `B_{-1} = 0` is trivial"**, for Laurent
pairs (last paragraph of the proof of Theorem `app-thm:nonpoly`). Assume `na-eq:R` (`RelData`),
let the scalar networks ending at the layers `1, …, k` have only constant laws, and let `R` not
be exact (cleared form) at any neuron of a layer below `k`. If `k ≥ 2`, let `R` be a polynomial of
degree at least two. Then `LaurentTrivialAt` holds at every neuron of the layers
`1, …, k`. -/
theorem laurentTrivialAt_of_le {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ)
    (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (k : ℕ)
    (hpoly : 2 ≤ k → ∃ R : ℝ[X], 2 ≤ R.natDegree ∧ A.P2 = -(R * A.P1))
    (hlaw : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ k → NoLawAt False σ v)
    (hnex : ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val < k →
      ¬ ExactCl False σ v A.P1 (-A.P2)) :
    ∀ v : LayeredVertex d, 0 < v.1.val → v.1.val ≤ k → LaurentTrivialAt σ v := by
  have hc : ¬ ∃ c, ∀ z, σ z = c := by
    rintro ⟨c, hc⟩
    exact A.not_isPoly ⟨C c, funext fun z => by simp [hc z]⟩
  suffices H : ∀ n, ∀ v : LayeredVertex d, v.1.val = n → 0 < n → n ≤ k →
      LaurentTrivialAt σ v from fun v hv hvk => H _ v rfl hv hvk
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn hnk
    obtain ⟨⟨l, hl⟩, jv⟩ := v
    simp only at hv
    subst hv
    match l, hl, jv, ih with
    | 0, _, _, _ => exact absurd hn (lt_irrefl 0)
    | 1, hl, jv, _ =>
      intro Af Bf S a b hex hA hB _ e _ he
      have h1 := (exactAt_laurent_extend (m := 0) hσ hc hd hd0 hl jv hex S a b hA hB
        ).laurent_trivial_one hσ hd hl jv S _ _ (fun _ => rfl) (fun _ => rfl)
        (fun e he => by simp only [he, ↓reduceIte]) (fun e he => by simp only [he, ↓reduceIte]) e
      simpa [*] using h1
    | m + 1 + 1, hl, jv, ih =>
      have hm1 : m + 1 < h + 1 := by omega
      by_cases hd1 : d ⟨m + 1, hm1⟩ = 1
      · obtain ⟨R, hR2, hRP⟩ := hpoly (by omega)
        exact exactAt_laurent_trivial hd (m := m) hl hd1 jv hσ hc hd0
          (hlaw _ (by simp [topV]) (by simp [topV]; omega))
          (hlaw _ (by simp [lowV]) (by simp [lowV]; omega))
          (ih (m + 1) (by omega) (lowV hd hl) rfl (by omega) (by omega)) A hRP (by omega)
      · have h2 : 1 < d ⟨m + 1, hm1⟩ := by
          have := hd ⟨m + 1, hm1⟩
          omega
        have hi : (⟨0, by omega⟩ : Fin (d ⟨m + 1, hm1⟩)) ≠ ⟨1, h2⟩ := by
          simp [Fin.ext_iff]
        intro Af Bf S a b hex hA hB _ e he he1
        have h1 := (exactAt_laurent_extend (m := m + 1) hσ hc hd hd0 hl jv hex S a b hA hB
          ).laurent_trivial_several hσ A (hpoly (by omega)) hd hd0 hl hm1
          (fun i => hlaw _ (by simp) (by simp; omega))
          (fun i => hnex _ (by simp) (by simp; omega)) jv hi S _ _ (fun _ => rfl)
          (fun _ => rfl) (fun e he => by simp only [he, ↓reduceIte])
          (fun e he => by simp only [he, ↓reduceIte]) e he1
        simpa [he] using h1

end NonPoly

end ConservationLaws
