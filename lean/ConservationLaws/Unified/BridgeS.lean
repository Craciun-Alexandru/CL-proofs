/-
The leading part of a polynomial network without biases, and the networks of case (S).
Paper: Appendix E, Subsection `pt-sec`, equation `pt-top`; Appendix D
(sections/appendix/d-monomial.tex), `app-sec:cases`, equation `app-m-eq:first-layer`,
Proposition `app-m-prop:main`.

Let `σ(z) = ∑_{i ≤ r} σ_i z^i` have degree `r ≥ 2`, let `p < r` be the second largest exponent with
`σ_p ≠ 0` and `e = r - p`. Consider the network with one input, one linear output, no biases and
the activation `σ` in all hidden layers. Put `δ = 1/x`. With `R_ℓ = r^ℓ`, the activations `a^ℓ` of
the hidden layer `ℓ` are, up to the factor `δ^{-R_ℓ}`, polynomials `Â^ℓ` in `δ` (`homAct`):
`Â^1 = ∑_i σ_i δ^{r-i} W_1^i`, and `Â^{ℓ+1} = ∑_i σ_i δ^{(r-i) R_ℓ} (W_{ℓ+1} Â^ℓ)^i`.

* `homAct_eval`: at a real value `t ≠ 0` of `δ`, `Â^ℓ(t) = t^{R_ℓ} a^ℓ(1/t)`.
* `homAct_sub_dvd`, `coeff_homReadout`: **equation `pt-top`**. Modulo `δ^{r e}`, `Â^ℓ` is
  `c_ℓ` times the activation of the network of case (S) (`towerS`), with the constant
  `c_1 = 1`, `c_{ℓ+1} = σ_r c_ℓ^r`. Indeed in the layers `ℓ ≥ 2` the terms `i < r` with
  `σ_i ≠ 0` carry the factor `δ^{(r-i) R_{ℓ-1}}` and `(r - i) R_{ℓ-1} ≥ e r`.
* `field_paramEquivS`, `coeffFam_towerS_eq_sum`: every coefficient field of case (S) with index
  `j < r e` is a fixed linear combination of the fields of the real network at finitely many real
  inputs.
* `lieDim_coeffFam_towerS_le_lieRank`: hence the Lie algebra of the coefficient fields has a value
  of dimension at most `K(θ)`.
* `finrank_param_towerGraphS`, `card_κ_add_card_τ_towerS_eq_sub`: the two networks have the same
  number of parameters, and the balances of case (S) are the hidden neurons above the first
  hidden layer.
* `exists_le_lieRank_add_of_poly`: with Proposition `app-m-prop:main` in case (S), the lower bound
  `K(θ) ≥ D - S'` for the real network, `S'` the number of hidden neurons above the first hidden
  layer.

The widths are given by `E : ℕ → ℕ` with `E 0 = 1` (one input) and `E (L + 2) = 1` (one output);
the hidden layers are `1, …, L + 1`, and the widths of the network of case (S) are
`i ↦ E (i + 1)`. For an architecture `d : Fin (h + 1) → ℕ`, `h ≥ 2`, the same statements are
`layered.exists_paramEquiv_lieDim_le`, `layered.card_κ_add_card_τ_towerS` and
`layered.exists_le_lieRank_add_of_poly`.
-/
import ConservationLaws.Unified.Bridge
import ConservationLaws.Unified.MainS

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical

namespace Unified

open MvPolynomial Module
open scoped Classical RealInnerProductSpace Gradient ContDiff

/-! ### The homogenized activations -/

section hom

variable (s : Polynomial ℝ) (d : ℕ → ℕ)

/-- **The homogenized activations** of the hidden layer `ℓ + 1` of the network with the activation
`σ = s` in all hidden layers: `Â^{ℓ+1}(δ) = δ^{r^{ℓ+1}} a^{ℓ+1}(1/δ)`, as a polynomial in `δ`.
The first hidden layer is `seedSys` (equation `app-m-eq:first-layer`); a further layer is
`∑_{m ≤ r} σ_m δ^{(r - m) r^{ℓ+1}} (W Â)^m`. -/
noncomputable def homAct : ∀ ℓ, Fin (d ℓ) → PS (towerIdxS d ℓ)
  | 0 => (seedSys s (d 0)).a ()
  | ℓ + 1 => fun i =>
      (∑ m ∈ Finset.range (s.natDegree + 1),
        Polynomial.monomial ((s.natDegree - m) * s.natDegree ^ (ℓ + 1)) (C (s.coeff m)) *
          (∑ k, PS.var (Sum.inr (i, k)) * PS.lift Sum.inl (homAct ℓ k)) ^ m :
        PS (towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))

/-- The homogenized output `δ^{r^{ℓ+1}} f(1/δ)` of the network with one linear output on top of the
hidden layer `ℓ + 1`. -/
noncomputable def homReadout (ℓ : ℕ) : PS (towerIdxS d ℓ ⊕ Fin (d ℓ)) :=
  ∑ k, PS.var (Sum.inr k) * PS.lift Sum.inl (homAct s d ℓ k)

/-- The constant of equation `pt-top`: `c_0 = 1`, `c_{ℓ+1} = σ_r c_ℓ^r`. -/
noncomputable def leadConst : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 => s.coeff s.natDegree * leadConst ℓ ^ s.natDegree

theorem homAct_succ (ℓ : ℕ) (i : Fin (d (ℓ + 1))) :
    (homAct s d (ℓ + 1) i : PS (towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))
      = ∑ m ∈ Finset.range (s.natDegree + 1),
        Polynomial.monomial ((s.natDegree - m) * s.natDegree ^ (ℓ + 1)) (C (s.coeff m)) *
          (∑ k, PS.var (Sum.inr (i, k)) * PS.lift Sum.inl (homAct s d ℓ k)) ^ m := rfl

theorem towerS_a_succ (ℓ : ℕ) (i : Fin (d (ℓ + 1))) :
    ((towerS s d (ℓ + 1)).a () i : PS (towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))
      = (towerS s d ℓ).pre (d (ℓ + 1)) () i ^ s.natDegree := rfl

variable {s}

theorem leadConst_ne_zero (hs : s.coeff s.natDegree ≠ 0) : ∀ ℓ, leadConst s ℓ ≠ 0
  | 0 => one_ne_zero
  | ℓ + 1 => mul_ne_zero hs (pow_ne_zero _ (leadConst_ne_zero hs ℓ))

end hom

/-! ### Equation `pt-top` -/

section congr

variable {ι ι' : Type*}

theorem PS.X_pow_dvd_lift (e : ι → ι') {n : ℕ} {g : PS ι} (h : (Polynomial.X ^ n : PS ι) ∣ g) :
    (Polynomial.X ^ n : PS ι') ∣ PS.lift e g := by
  have := Polynomial.map_dvd (rename e : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι' ℝ).toRingHom h
  simpa [PS.lift, Polynomial.map_pow, Polynomial.map_X] using this

theorem PS.lift_sub (e : ι → ι') (g g' : PS ι) :
    PS.lift e (g - g') = PS.lift e g - PS.lift e g' := by
  unfold PS.lift
  exact Polynomial.map_sub _

theorem PS.X_pow_dvd_sub_C_one_mul {n : ℕ} (g : PS ι) :
    (Polynomial.X ^ n : PS ι) ∣ g - Polynomial.C (C 1) * g := by
  simp

theorem PS.lift_C_C_mul (e : ι → ι') (c : ℝ) (g : PS ι) :
    PS.lift e (Polynomial.C (C c) * g) = Polynomial.C (C c) * PS.lift e g := by
  simp [PS.lift, Polynomial.map_mul, Polynomial.map_C]

/-- Congruence modulo `δ^n` passes through one linear layer. -/
theorem X_pow_dvd_sum_var_mul_lift {m n : ℕ} {κ : Type*} (j : Fin m → κ)
    (A B : Fin m → PS ι) (c : ℝ)
    (h : ∀ k, (Polynomial.X ^ n : PS ι) ∣ A k - Polynomial.C (C c) * B k) :
    (Polynomial.X ^ n : PS (ι ⊕ κ)) ∣
      (∑ k, PS.var (Sum.inr (j k)) * PS.lift Sum.inl (A k))
        - Polynomial.C (C c) * ∑ k, PS.var (Sum.inr (j k)) * PS.lift Sum.inl (B k) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  have e : PS.var (Sum.inr (j k)) * PS.lift Sum.inl (A k)
      - Polynomial.C (C c) * (PS.var (Sum.inr (j k)) * PS.lift Sum.inl (B k))
      = PS.var (Sum.inr (j k)) * PS.lift Sum.inl (A k - Polynomial.C (C c) * B k) := by
    rw [PS.lift_sub, PS.lift_C_C_mul]
    ring
  rw [e]
  exact Dvd.dvd.mul_left (PS.X_pow_dvd_lift _ (h k)) _

/-- **One layer of equation `pt-top`**: if `P ≡ c T` modulo `δ^n`, then
`∑_{m ≤ r} σ_m δ^{(r - m) Q} P^m ≡ σ_r c^r T^r` modulo `δ^n`, as soon as `Q ≥ r` and
`n ≤ (r - m) r` for every `m < r` with `σ_m ≠ 0`. -/
theorem X_pow_dvd_layer_step {s : Polynomial ℝ} {n Q : ℕ}
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree)
    (hQ : s.natDegree ≤ Q) {P T : PS ι} {c : ℝ}
    (hPT : (Polynomial.X ^ n : PS ι) ∣ P - Polynomial.C (C c) * T) :
    (Polynomial.X ^ n : PS ι) ∣
      (∑ m ∈ Finset.range (s.natDegree + 1),
        Polynomial.monomial ((s.natDegree - m) * Q) (C (s.coeff m)) * P ^ m)
        - Polynomial.C (C (s.coeff s.natDegree * c ^ s.natDegree)) * T ^ s.natDegree := by
  set r := s.natDegree with hr
  have hlow : (Polynomial.X ^ n : PS ι) ∣
      ∑ m ∈ Finset.range r, Polynomial.monomial ((r - m) * Q) (C (s.coeff m)) * P ^ m := by
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_range] at hm
    by_cases h0 : s.coeff m = 0
    · simp [h0]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial]
      refine Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _) _
      exact (hn m hm h0).trans (Nat.mul_le_mul_left _ hQ)
  have hhigh := Dvd.dvd.mul_left (hPT.trans (sub_dvd_pow_sub_pow P
    (Polynomial.C (C c) * T) r)) (Polynomial.C (C (s.coeff r)))
  have e : (∑ m ∈ Finset.range (r + 1),
        Polynomial.monomial ((r - m) * Q) (C (s.coeff m)) * P ^ m)
      - Polynomial.C (C (s.coeff r * c ^ r)) * T ^ r
      = ∑ m ∈ Finset.range r, Polynomial.monomial ((r - m) * Q) (C (s.coeff m)) * P ^ m
        + Polynomial.C (C (s.coeff r)) * (P ^ r - (Polynomial.C (C c) * T) ^ r) := by
    rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, Polynomial.monomial_zero_left]
    simp only [map_mul, map_pow]
    ring
  rw [e]
  exact dvd_add hlow hhigh

variable {s : Polynomial ℝ} {d : ℕ → ℕ} {n : ℕ}

/-- **Equation `pt-top` for the activations**: modulo `δ^n`, the homogenized activations of the
hidden layer `ℓ + 1` are `c_ℓ` times the activations of the network of case (S), as soon as
`n ≤ (r - m) r` for every exponent `m < r` with `σ_m ≠ 0` (for example `n = r e`). -/
theorem homAct_sub_dvd
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree) :
    ∀ ℓ (k : Fin (d ℓ)), (Polynomial.X ^ n : PS (towerIdxS d ℓ)) ∣
      homAct s d ℓ k - Polynomial.C (C (leadConst s ℓ)) * (towerS s d ℓ).a () k
  | 0, k => PS.X_pow_dvd_sub_C_one_mul ((seedSys s (d 0)).a () k)
  | ℓ + 1, i =>
    X_pow_dvd_layer_step hn (Nat.le_self_pow (Nat.succ_ne_zero ℓ) _)
      (X_pow_dvd_sum_var_mul_lift (fun k => (i, k)) _ _ _ (homAct_sub_dvd hn ℓ))

/-- **Equation `pt-top`**: modulo `δ^n`, the homogenized output of the network is `c_ℓ` times the
output of the network of case (S). -/
theorem homReadout_sub_dvd
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree) (ℓ : ℕ) :
    (Polynomial.X ^ n : PS (towerIdxS d ℓ ⊕ Fin (d ℓ))) ∣
      homReadout s d ℓ - Polynomial.C (C (leadConst s ℓ)) * (towerS s d ℓ).readout () :=
  X_pow_dvd_sum_var_mul_lift id _ _ _ (homAct_sub_dvd hn ℓ)

/-- **Equation `pt-top`, coefficientwise**: for `j < n`, the coefficient `j` of the homogenized
output is `c_ℓ` times the coefficient `j` of the output of the network of case (S). -/
theorem coeff_homReadout
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree) (ℓ : ℕ)
    {j : ℕ} (hj : j < n) :
    (homReadout s d ℓ).coeff j = C (leadConst s ℓ) * ((towerS s d ℓ).readout ()).coeff j := by
  have := Polynomial.X_pow_dvd_iff.1 (homReadout_sub_dvd (d := d) hn ℓ) j hj
  rwa [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero] at this

/-- The modulus `r e` satisfies the hypothesis of `homAct_sub_dvd`. -/
theorem le_of_gap {p : ℕ} (hp : p < s.natDegree)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    ∀ m < s.natDegree, s.coeff m ≠ 0 →
      s.natDegree * (s.natDegree - p) ≤ (s.natDegree - m) * s.natDegree := by
  intro m hm h0
  have : m ≤ p := by
    by_contra hmp
    exact h0 (hgap m (by omega) hm)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

end congr


/-! ### The graph -/

/-- The widths of the hidden layers `1, 2, …` of the architecture `E`: the widths of the network
of case (S). -/
abbrev hiddenWidths (E : ℕ → ℕ) : ℕ → ℕ := fun i => E (i + 1)

variable {E : ℕ → ℕ} {L : ℕ}

/-- The edge of the graph `(E 0, …, E (L + 2))` carrying the weight with the index `s` of the
network of case (S): the weight `w_k` of the first layer is on the edge from the input to the
neuron `k` of the layer `1`, and the entry `(i, k)` of `W_{ℓ+2}` on the edge from the neuron `k`
of the layer `ℓ + 1` to the neuron `i` of the layer `ℓ + 2`. -/
def towerEdgeS (h0 : E 0 = 1) : ∀ ℓ, ℓ < L + 1 → towerIdxS (hiddenWidths E) ℓ →
    LayeredVertex (layerWidths E (L + 1)) × LayeredVertex (layerWidths E (L + 1))
  | 0, _ => fun k => (⟨⟨0, by omega⟩, ⟨0, by show 0 < E 0; omega⟩⟩, ⟨⟨1, by omega⟩, k⟩)
  | ℓ + 1, hℓ => Sum.elim (towerEdgeS h0 ℓ (by omega)) fun q =>
      (⟨⟨ℓ + 1, by omega⟩, q.2⟩, ⟨⟨ℓ + 2, by omega⟩, q.1⟩)

theorem towerEdgeS_adj (h0 : E 0 = 1) : ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1)
    (s : towerIdxS (hiddenWidths E) ℓ),
    ((towerEdgeS h0 ℓ hℓ s).1.1 : ℕ) + 1 = (towerEdgeS h0 ℓ hℓ s).2.1
  | 0, _, _ => rfl
  | ℓ + 1, hℓ, s => by
    rcases s with s | q
    · exact towerEdgeS_adj h0 ℓ _ s
    · rfl

theorem towerEdgeS_snd_le (h0 : E 0 = 1) : ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1)
    (s : towerIdxS (hiddenWidths E) ℓ), ((towerEdgeS h0 ℓ hℓ s).2.1 : ℕ) ≤ ℓ + 1
  | 0, _, _ => le_rfl
  | ℓ + 1, hℓ, s => by
    rcases s with s | q
    · exact (towerEdgeS_snd_le h0 ℓ _ s).trans (Nat.le_succ _)
    · exact le_rfl

theorem towerEdgeS_injective (h0 : E 0 = 1) : ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1),
    Function.Injective (towerEdgeS h0 ℓ hℓ)
  | 0, _, k, k', e => by
    simp only [towerEdgeS, Prod.mk.injEq, true_and] at e
    exact eq_of_heq (Sigma.mk.inj e).2
  | ℓ + 1, hℓ, s, s', e => by
    rcases s with s | ⟨i, k⟩ <;> rcases s' with s' | ⟨i', k'⟩
    · exact congrArg Sum.inl (towerEdgeS_injective h0 ℓ _ e)
    · have h1 := towerEdgeS_snd_le (L := L) h0 ℓ (by omega) s
      have h2 := congrArg (fun p => (p.2.1 : ℕ)) e
      simp only [towerEdgeS, Sum.elim_inl, Sum.elim_inr] at h2
      omega
    · have h1 := towerEdgeS_snd_le (L := L) h0 ℓ (by omega) s'
      have h2 := congrArg (fun p => (p.2.1 : ℕ)) e
      simp only [towerEdgeS, Sum.elim_inl, Sum.elim_inr] at h2
      omega
    · simp only [towerEdgeS, Sum.elim_inr, Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq,
        true_and] at e
      rw [e.1, e.2]

/-- The index of the parameters of the readout of `towerS s (hiddenWidths E) L` as an index of the
parameters of the graph network: the weights of the hidden layers, and the output weights on the
edges from the layer `L + 1` to the output. -/
def paramIdxS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) :
    towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → (towerGraph E (L + 1)).Index
  | Sum.inl s => Sum.inl ⟨towerEdgeS h0 L (by omega) s, towerEdgeS_adj h0 L _ s⟩
  | Sum.inr k => Sum.inl ⟨(⟨⟨L + 1, by omega⟩, k⟩, ⟨⟨L + 2, by omega⟩, ⟨0, by
      show 0 < E (L + 2)
      omega⟩⟩), rfl⟩

theorem paramIdxS_injective (h0 : E 0 = 1) (h1 : E (L + 2) = 1) :
    Function.Injective (paramIdxS h0 h1) := by
  rintro (s | k) (s' | k') e <;> simp only [paramIdxS, Sum.inl.injEq] at e <;>
    have e' := congrArg Subtype.val e <;> simp only at e'
  · exact congrArg Sum.inl (towerEdgeS_injective h0 L _ e')
  · have h1 := towerEdgeS_snd_le (L := L) h0 L (by omega) s
    have h2 := congrArg (fun p => (p.2.1 : ℕ)) e'
    simp only at h2
    omega
  · have h1 := towerEdgeS_snd_le (L := L) h0 L (by omega) s'
    have h2 := congrArg (fun p => (p.2.1 : ℕ)) e'
    simp only at h2
    omega
  · simp only [Prod.mk.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at e'
    rw [e'.1]

/-- **The count of the parameters**: `E 0 E 1 + ⋯ + E (L + 1) E (L + 2)` is the number of
parameters `card (towerIdxS _ L) + E (L + 1)` of the network of case (S). -/
theorem finrank_param_towerGraphS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) :
    finrank ℝ (towerGraph E (L + 1)).Param
      = Fintype.card (towerIdxS (hiddenWidths E) L) + hiddenWidths E L := by
  rw [layered.finrank_param, card_towerIdxS]
  refine (Fin.sum_univ_eq_sum_range (fun i => E i * E (i + 1)) (L + 1 + 1)).trans ?_
  have h1' : E (L + 1 + 1) = 1 := h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ', h0, h1', one_mul, mul_one]
  have : ∑ i ∈ Finset.range L, E (i + 1) * E (i + 1 + 1)
      = ∑ i ∈ Finset.range L, E (i + 1 + 1) * E (i + 1) :=
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _
  simp only [hiddenWidths, zero_add]
  omega

theorem card_index_towerGraphS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) :
    Fintype.card (towerGraph E (L + 1)).Index
      = Fintype.card (towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L)) := by
  rw [← finrank_euclideanSpace (𝕜 := ℝ), finrank_param_towerGraphS h0 h1, Fintype.card_sum,
    Fintype.card_fin]

/-- The bijection of the coordinates. -/
noncomputable def idxEquivS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) :
    towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) ≃ (towerGraph E (L + 1)).Index :=
  Equiv.ofBijective (paramIdxS h0 h1)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨paramIdxS_injective h0 h1, (card_index_towerGraphS h0 h1).symm⟩)

/-- **The identification of the parameter spaces** for case (S): a parameter of the readout of
`towerS` is the parameter of the graph network without biases with the same weights. -/
noncomputable def paramEquivS (h0 : E 0 = 1) (h1 : E (L + 2) = 1) :
    (towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ)
      ≃L[ℝ] (towerGraph E (L + 1)).Param :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (idxEquivS h0 h1).symm).trans
    (WithLp.linearEquiv 2 ℝ ((towerGraph E (L + 1)).Index → ℝ)).symm).toContinuousLinearEquiv

theorem paramEquivS_apply (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (θ : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ)
    (i : (towerGraph E (L + 1)).Index) :
    paramEquivS h0 h1 θ i = θ ((idxEquivS h0 h1).symm i) := rfl

theorem paramEquivS_symm_apply (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (η : (towerGraph E (L + 1)).Param)
    (s : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L)) :
    (paramEquivS h0 h1).symm η s = η (idxEquivS h0 h1 s) := by
  obtain ⟨θ, rfl⟩ := (paramEquivS h0 h1).surjective η
  rw [ContinuousLinearEquiv.symm_apply_apply, paramEquivS_apply, Equiv.symm_apply_apply]

theorem inner_paramEquivS (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (θ : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ)
    (ξ : (towerGraph E (L + 1)).Param) :
    ⟪paramEquivS h0 h1 θ, ξ⟫ = ∑ s, θ s * (paramEquivS h0 h1).symm ξ s := by
  rw [PiLp.inner_apply, ← (idxEquivS h0 h1).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [paramEquivS_apply, Equiv.symm_apply_apply, paramEquivS_symm_apply]
  simp [mul_comm]

/-! ### The forward pass at `x = 1/t` -/

/-- The weights of the hidden layers `1, …, ℓ + 1` read off a parameter of the graph. -/
noncomputable def wtsS (h0 : E 0 = 1) (η : (towerGraph E (L + 1)).Param) (ℓ : ℕ)
    (hℓ : ℓ < L + 1) : towerIdxS (hiddenWidths E) ℓ → ℝ :=
  fun s => Graph.weight η (towerEdgeS h0 ℓ hℓ s).1 (towerEdgeS h0 ℓ hℓ s).2

/-- The constant real input `x`. -/
def realInputS (x : ℝ) : (towerGraph E (L + 1)).Input → ℝ := fun _ => x

theorem PS.evalReal_monomial {ι : Type*} (θ : ι → ℝ) (t : ℝ) (k : ℕ) (a : MvPolynomial ι ℝ) :
    PS.evalReal θ t (Polynomial.monomial k a) = MvPolynomial.eval θ a * t ^ k := by
  rw [PS.evalReal_apply, Polynomial.eval₂_monomial]

/-- The activations of the first layer at the parameter `θ` and at `δ = t`. -/
theorem PS.evalReal_seedSys (s : Polynomial ℝ) {n : ℕ} (θ : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    PS.evalReal θ t ((seedSys s n).a () k)
      = ∑ i ∈ Finset.range (s.natDegree + 1), s.coeff i * θ k ^ i * t ^ (s.natDegree - i) := by
  show PS.evalReal θ t (∑ i ∈ Finset.range (s.natDegree + 1),
    Polynomial.monomial (s.natDegree - i) (C (s.coeff i) * X k ^ i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PS.evalReal_monomial]
  simp only [map_mul, map_pow, eval_C, eval_X]

theorem PS.evalReal_sum_var_mul_lift {ι κ : Type*} {m : ℕ} (θ : ι ⊕ κ → ℝ) (t : ℝ)
    (j : Fin m → κ) (A : Fin m → PS ι) :
    PS.evalReal θ t (∑ k, PS.var (Sum.inr (j k)) * PS.lift Sum.inl (A k))
      = ∑ k, θ (Sum.inr (j k)) * PS.evalReal (θ ∘ Sum.inl) t (A k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, PS.evalReal_var, PS.evalReal_lift]

/-- One layer at `δ = t ≠ 0`: if `P(t) = t^R u`, then
`∑_{m ≤ r} σ_m t^{(r - m) R} P(t)^m = t^{R r} σ(u)`. -/
theorem PS.evalReal_homLayer {ι : Type*} (s : Polynomial ℝ) (θ : ι → ℝ) (t : ℝ)
    (R : ℕ) (P : PS ι) (u : ℝ) (hP : PS.evalReal θ t P = t ^ R * u) :
    PS.evalReal θ t (∑ m ∈ Finset.range (s.natDegree + 1),
        Polynomial.monomial ((s.natDegree - m) * R) (C (s.coeff m)) * P ^ m)
      = t ^ (R * s.natDegree) * s.eval u := by
  rw [map_sum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [map_mul, map_pow, hP, PS.evalReal_monomial, eval_C, mul_pow, ← pow_mul]
  have e : t ^ ((s.natDegree - m) * R) * t ^ (R * m) = t ^ (R * s.natDegree) := by
    rw [← pow_add, mul_comm R m, ← add_mul, Nat.sub_add_cancel (by omega : m ≤ s.natDegree),
      mul_comm]
  rw [← e]
  ring

/-- `t^r σ(w/t) = ∑_{i ≤ r} σ_i t^{r-i} w^i` for `t ≠ 0`. -/
theorem pow_mul_eval_mul_inv (s : Polynomial ℝ) {t : ℝ} (ht : t ≠ 0) (w : ℝ) :
    ∑ i ∈ Finset.range (s.natDegree + 1), s.coeff i * w ^ i * t ^ (s.natDegree - i)
      = t ^ s.natDegree * s.eval (w * t⁻¹) := by
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← pow_sub_mul_pow t (show i ≤ s.natDegree by omega), mul_pow, inv_pow]
  field_simp

/-- **The homogenized activations at `δ = t ≠ 0`**: `Â^{ℓ+1}(t) = t^{r^{ℓ+1}} a^{ℓ+1}(1/t)`,
where `a^{ℓ+1}` is the activation of the hidden layer `ℓ + 1` of the graph network with the
activation `σ = s` at the real input `1/t`. -/
theorem homAct_eval (h0 : E 0 = 1) (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ)
    (s : Polynomial ℝ) (η : (towerGraph E (L + 1)).Param) {t : ℝ} (ht : t ≠ 0) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < L + 1) (k : Fin (hiddenWidths E ℓ)),
      PS.evalReal (wtsS h0 η ℓ hℓ) t (homAct s (hiddenWidths E) ℓ k)
        = t ^ s.natDegree ^ (ℓ + 1) * (towerGraph E (L + 1)).act (fun z => s.eval z) η
            (realInputS t⁻¹) ⟨⟨ℓ + 1, by omega⟩, k⟩
  | 0, hℓ, k => by
    rw [layered.act_layer_pos hpos _ _ _ _ (Nat.succ_pos 0),
      layered.pre_eq_layer _ _ _ (ℓ' := ⟨0, by omega⟩) rfl,
      Graph.bias_of_not_biased η (fun h => h.1), add_zero]
    have hj : ∀ j : Fin (E 0), j = ⟨0, by omega⟩ := fun j => Fin.ext (by have := j.isLt; omega)
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (E 0)) (fun j _ hj' => absurd (hj j) hj')
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [layered.act_layer_zero hpos _ _ _ _ rfl, pow_one]
    show _ = t ^ s.natDegree * Polynomial.eval (_ * t⁻¹) s
    rw [← pow_mul_eval_mul_inv s ht]
    exact PS.evalReal_seedSys s _ t k
  | ℓ + 1, hℓ, i => by
    rw [layered.act_layer_pos hpos _ _ _ _ (Nat.succ_pos _),
      layered.pre_eq_layer _ _ _ (ℓ' := ⟨ℓ + 1, by omega⟩) rfl,
      Graph.bias_of_not_biased η (fun h => h.1), add_zero, pow_succ]
    refine PS.evalReal_homLayer s (wtsS h0 η (ℓ + 1) hℓ) t _ _ _ ?_
    refine (PS.evalReal_sum_var_mul_lift (wtsS h0 η (ℓ + 1) hℓ) t (fun k => (i, k))
      (homAct s (hiddenWidths E) ℓ)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show wtsS h0 η (ℓ + 1) hℓ (Sum.inr (i, k))
        * PS.evalReal (wtsS h0 η ℓ (by omega)) t (homAct s (hiddenWidths E) ℓ k) = _
    rw [homAct_eval h0 hpos s η ht ℓ (by omega) k]
    show Graph.weight η (⟨⟨ℓ + 1, by omega⟩, k⟩ : LayeredVertex (layerWidths E (L + 1)))
      ⟨⟨ℓ + 1 + 1, by omega⟩, i⟩ * _ = _
    ring

theorem wtsS_eq_symm (h0 : E 0 = 1) (h1 : E (L + 2) = 1) (η : (towerGraph E (L + 1)).Param) :
    wtsS h0 η L (by omega) = (paramEquivS h0 h1).symm η ∘ Sum.inl := by
  funext s
  rw [Function.comp_apply, paramEquivS_symm_apply]
  exact weight_eq_of_adj η (towerEdgeS_adj h0 L _ s)

theorem weight_out_eq_symmS (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (η : (towerGraph E (L + 1)).Param) (k : Fin (E (L + 1))) :
    Graph.weight η (⟨⟨L + 1, by omega⟩, k⟩ : LayeredVertex (layerWidths E (L + 1))) (outV h1)
      = (paramEquivS h0 h1).symm η (Sum.inr k) := by
  rw [paramEquivS_symm_apply]
  exact weight_eq_of_adj (G := towerGraph E (L + 1)) η (a := ⟨⟨L + 1, by omega⟩, k⟩)
    (v := outV h1) rfl

/-- **The homogenized output at `δ = t ≠ 0`**: `δ^{R} f(1/δ)` at `δ = t`, `R = r^{L+1}`, is
`t^R` times the output of the graph network at the real input `1/t`. -/
theorem homReadout_eval (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) (s : Polynomial ℝ)
    (η : (towerGraph E (L + 1)).Param) {t : ℝ} (ht : t ≠ 0) :
    MvPolynomial.eval ((paramEquivS h0 h1).symm η)
        ((homReadout s (hiddenWidths E) L).eval (C t))
      = t ^ s.natDegree ^ (L + 1) *
          (towerGraph E (L + 1)).pre (fun z => s.eval z) η (realInputS t⁻¹) (outV h1) := by
  rw [PS.eval_eval_C, outV, layered.pre_eq_layer _ _ _ (ℓ' := ⟨L + 1, by omega⟩) rfl,
    Graph.bias_of_not_biased η (fun h => h.1), add_zero, homReadout, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, PS.evalReal_var, PS.evalReal_lift, ← wtsS_eq_symm h0 h1,
    homAct_eval h0 hpos s η ht L (by omega) k, ← weight_out_eq_symmS h0 h1]
  unfold outV
  ring

/-! ### The fields -/

/-- **The field of the graph network at the real input `1/t`** is the gradient of
`t^{-R} δ^R f(1/δ)` at `δ = t`, transported by the identification of the parameter spaces. -/
theorem field_paramEquivS (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) (s : Polynomial ℝ) {t : ℝ} (ht : t ≠ 0)
    (θ : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ) :
    ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field (paramEquivS h0 h1 θ)
        (realInputS t⁻¹) (outO hpos h1)
      = paramEquivS h0 h1 (polyEval (fun i => pderiv i
          (C (t ^ s.natDegree ^ (L + 1))⁻¹ * (homReadout s (hiddenWidths E) L).eval (C t))) θ) := by
  have e : (fun η => ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).f η (realInputS t⁻¹)
      (outO hpos h1)) = fun η => MvPolynomial.eval ((paramEquivS h0 h1).symm η)
        (C (t ^ s.natDegree ^ (L + 1))⁻¹ * (homReadout s (hiddenWidths E) L).eval (C t)) := by
    funext η
    rw [map_mul, eval_C, homReadout_eval h0 h1 hpos s η ht, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ ht), one_mul]
    rfl
  rw [Family.field, e]
  exact gradient_eval_symm _ (inner_paramEquivS h0 h1) _ θ

/-! ### The coefficient fields of case (S) are combinations of fields of the real network -/

/-- **The coefficient `j` of a polynomial from its values at `1, …, M + 1`**: there are real
numbers `a_0, …, a_M` with `g_j = ∑_s a_s g(s + 1)`. The points are nonzero, so that they are
values of `δ = 1/x` at real inputs `x`. -/
theorem exists_coeff_eq_sum_eval_succ {R : Type*} [CommRing R] [Algebra ℝ R] (g : Polynomial R)
    (j : ℕ) :
    ∃ (M : ℕ) (a : Fin (M + 1) → ℝ),
      g.coeff j = ∑ s, a s • g.eval (algebraMap ℝ R ((s : ℝ) + 1)) := by
  classical
  set M := g.natDegree + j
  let t : Fin (M + 1) → ℝ := fun s => (s : ℝ) + 1
  have ht : Function.Injective t := fun s s' h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))
  let V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.vandermonde t
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 ht)
  have hAV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have hj : j < M + 1 := by omega
  refine ⟨M, fun s => V⁻¹ ⟨j, hj⟩ s, ?_⟩
  have hval : ∀ s, g.eval (algebraMap ℝ R (t s))
      = ∑ k : Fin (M + 1), V s k • g.coeff k := by
    intro s
    rw [Polynomial.eval_eq_sum_range' (n := M + 1) (by omega), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, ← map_pow, mul_comm]
    simp [V, Matrix.vandermonde_apply]
  simp_rw [show ∀ s : Fin (M + 1), ((s : ℝ) + 1) = t s from fun _ => rfl, hval,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hk : ∀ k : Fin (M + 1), ∑ s, V⁻¹ ⟨j, hj⟩ s * V s k = if k = ⟨j, hj⟩ then 1 else 0 := by
    intro k
    have := congrFun (congrFun hAV ⟨j, hj⟩) k
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply]
    simp [eq_comm]
  simp_rw [hk, ite_smul, one_smul, zero_smul]
  simp

theorem polyEval_pderiv_sum {σ κ : Type*} [Fintype κ] (b : κ → ℝ) (Q : κ → MvPolynomial σ ℝ)
    (θ : σ → ℝ) :
    polyEval (fun i => pderiv i (∑ q, b q • Q q)) θ
      = ∑ q, b q • polyEval (fun i => pderiv i (Q q)) θ := by
  funext i
  simp only [polyEval_apply, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.map_smul, MvPolynomial.smul_eval]

/-- **Every coefficient field of case (S) is a combination of fields of the real network**
(equation `pt-top`): for `j < N ≤ n`, with `n` as in `homAct_sub_dvd` (for example `n = r e`),
there are finitely many real inputs `x_q` and real numbers `a_q`, independent of the parameter,
such that the coefficient field with the index `j` of the network of case (S) is
`∑_q a_q ∇_θ f_θ(x_q)` for the real network `f_θ` with the activation `σ = s` in all hidden
layers, under the identification `paramEquivS` of the parameter spaces. -/
theorem coeffFam_towerS_eq_sum (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ}
    (hsr : s.coeff s.natDegree ≠ 0) {n N : ℕ}
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree)
    (hN : N ≤ n) (j : Fin N) :
    ∃ (M : ℕ) (x a : Fin (M + 1) → ℝ), ∀ θ,
      paramEquivS h0 h1 (coeffFam N (towerS s (hiddenWidths E) L).readout ((), j) θ)
        = ∑ q, a q • ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).field
            (paramEquivS h0 h1 θ) (realInputS (x q)) (outO hpos h1) := by
  obtain ⟨M, a, ha⟩ := exists_coeff_eq_sum_eval_succ (homReadout s (hiddenWidths E) L) j
  set c := leadConst s L
  set R := s.natDegree ^ (L + 1)
  have hc : c ≠ 0 := leadConst_ne_zero hsr L
  have htq : ∀ q : Fin (M + 1), ((q : ℝ) + 1) ≠ 0 := fun q => by positivity
  let b : Fin (M + 1) → ℝ := fun q => c⁻¹ * a q * ((q : ℝ) + 1) ^ R
  have hpoly : ((towerS s (hiddenWidths E) L).readout ()).coeff j
      = ∑ q, b q • (C (((q : ℝ) + 1) ^ R)⁻¹ *
          (homReadout s (hiddenWidths E) L).eval (C ((q : ℝ) + 1))) := by
    have e := coeff_homReadout (d := hiddenWidths E) hn L (j.isLt.trans_le hN)
    have e' : ((towerS s (hiddenWidths E) L).readout ()).coeff j
        = C c⁻¹ * (homReadout s (hiddenWidths E) L).coeff j := by
      rw [e, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
    rw [e', ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [MvPolynomial.algebraMap_eq, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← C_mul, ← C_mul]
    congr 2
    have := pow_ne_zero R (htq q)
    simp only [b]
    field_simp
  refine ⟨M, fun q => ((q : ℝ) + 1)⁻¹, b, fun θ => ?_⟩
  show paramEquivS h0 h1 (polyEval (fun i => pderiv i
    (((towerS s (hiddenWidths E) L).readout ()).coeff j)) θ) = _
  rw [hpoly, polyEval_pderiv_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, field_paramEquivS h0 h1 hpos s (htq q)]

/-- **The Lie algebra of the coefficient fields of case (S) is no larger than that of the real
network**: `dim ev_θ Lie{∇_θ (f̂_θ)_j : j < N} ≤ K(θ)` at the corresponding parameter, for
`N ≤ n` as in `coeffFam_towerS_eq_sum` (for example `N = r e`). -/
theorem lieDim_coeffFam_towerS_le_lieRank (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ}
    (hsr : s.coeff s.natDegree ≠ 0) {n N : ℕ}
    (hn : ∀ m < s.natDegree, s.coeff m ≠ 0 → n ≤ (s.natDegree - m) * s.natDegree)
    (hN : N ≤ n) (θ : towerIdxS (hiddenWidths E) L ⊕ Fin (hiddenWidths E L) → ℝ) :
    lieDim (coeffFam N (towerS s (hiddenWidths E) L).readout) θ
      ≤ ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).lieRank
          (paramEquivS h0 h1 θ) := by
  set Φ := paramEquivS h0 h1
  set F := (towerGraph E (L + 1)).family (fun z => s.eval z) ∅
  set B := coeffFam N (towerS s (hiddenWidths E) L).readout
  let B' : Unit × Fin N → (towerGraph E (L + 1)).Param → (towerGraph E (L + 1)).Param :=
    fun k η => Φ (B k (Φ.symm η))
  have hB : ∀ k, ContDiff ℝ ∞ (B k) := fun k => contDiff_polyEval _
  have hB' : ∀ k, ContDiff ℝ ∞ (B' k) := fun k =>
    Φ.contDiff.comp ((hB k).comp Φ.symm.contDiff)
  have hspan : ∀ k, LieSpan F.gens (B' k) := by
    rintro ⟨⟨⟩, j⟩
    obtain ⟨M, x, a, hk⟩ := coeffFam_towerS_eq_sum h0 h1 hpos hsr hn hN j
    have : B' ((), j) = ∑ q, a q • F.gens (realInputS (x q), outO hpos h1) := by
      funext η
      simp only [B', B, Finset.sum_apply, Pi.smul_apply]
      rw [hk, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    rw [this]
    exact LieSpan.sum _ Finset.univ_nonempty fun q _ => (LieSpan.gen _).smul (a q)
  have e := lieDim_eq_of_equiv Φ 0 hB hB' (fun k p => by simp [B']) θ
  rw [add_zero] at e
  rw [← e, Family.lieRank_eq]
  exact Submodule.finrank_mono (lieEval_mono hspan _)

/-! ### The counts and the lower bound -/

/-- The hidden neurons of the real network are those of the first hidden layer and the `S'`
neurons of the further hidden layers, which carry the balances of the network of case (S). -/
theorem card_hidden_towerGraphS (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) (s : Polynomial ℝ) :
    Fintype.card (towerGraph E (L + 1)).Hidden
      = E 1 + (Fintype.card (towerS s (hiddenWidths E) L).κ
          + Fintype.card (towerS s (hiddenWidths E) L).τ) := by
  rw [card_hidden_towerGraph hpos, card_κ_add_card_τ_towerS, Finset.sum_range_succ', add_comm]

theorem card_κ_add_card_τ_towerS_eq_sub (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ)
    (s : Polynomial ℝ) :
    Fintype.card (towerS s (hiddenWidths E) L).κ + Fintype.card (towerS s (hiddenWidths E) L).τ
      = Fintype.card (towerGraph E (L + 1)).Hidden - E 1 := by
  rw [card_hidden_towerGraphS hpos s]
  omega

/-- **Proposition `app-m-prop:main` in case (S) gives the lower bound for the real network**:
for the architecture `(1, E 1, …, E (L + 1), 1)` without biases, the activation `σ = s` with
`r = deg σ ≥ 2` in all hidden layers, `p < r` the second largest exponent with `σ_p ≠ 0`, and
`E 1, …, E L ≥ 2`, there is a parameter with `D ≤ K(θ) + S'`, where `S' = S - E 1` is the number
of hidden neurons above the first hidden layer. -/
theorem exists_le_lieRank_add_of_poly (h0 : E 0 = 1) (h1 : E (L + 2) = 1)
    (hpos : ∀ ℓ, 0 < layerWidths E (L + 1) ℓ) {s : Polynomial ℝ} {p : ℕ}
    (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) (hd : ∀ i < L, 2 ≤ E (i + 1)) :
    ∃ θ : (towerGraph E (L + 1)).Param,
      finrank ℝ (towerGraph E (L + 1)).Param
        ≤ ((towerGraph E (L + 1)).family (fun z => s.eval z) ∅).lieRank θ
          + (Fintype.card (towerGraph E (L + 1)).Hidden - E 1) := by
  have hN : (s.natDegree - 1) * (s.natDegree - p) < s.natDegree * (s.natDegree - p) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hl : 1 ≤ hiddenWidths E L := hpos ⟨L + 1, by omega⟩
  obtain ⟨θ, hθ⟩ := towerS_complete (d := hiddenWidths E) hr hp hsp hgap hN L hd hl
  refine ⟨paramEquivS h0 h1 θ, ?_⟩
  have h2 := lieDim_coeffFam_towerS_le_lieRank h0 h1 hpos
    (coeff_natDegree_ne_zero_of_lt hp) (le_of_gap hp hgap) le_rfl θ
  have h3 := card_κ_add_card_τ_towerS_eq_sub hpos s
  rw [finrank_param_towerGraphS h0 h1]
  omega

end Unified

/-- The widths `d_1, d_2, …` of the hidden layers of an architecture `d = (d_0, …, d_h)`, extended
by `1`: the widths of the network of case (S). -/
abbrev Unified.hiddenWidthsFin {h : ℕ} (d : Fin (h + 1) → ℕ) : ℕ → ℕ :=
  fun i => if hi : i + 1 < h + 1 then d ⟨i + 1, hi⟩ else 1

/-- **The identification of the parameter spaces and the comparison of the Lie algebras** for
an architecture `d = (d_0, …, d_h)` with `h ≥ 2`, `d_0 = d_h = 1` and no biases (equation
`pt-top`): the parameters of the network of case (S) with the hidden widths `d_1, …, d_{h-1}`
are identified with those of the real network by a permutation of the coordinates, under which
the Lie algebra of the coefficient fields `j < N ≤ r e` has values of dimension at most `K(θ)`. -/
theorem layered.exists_paramEquiv_lieDim_le {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hp : p < s.natDegree)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) {N : ℕ}
    (hN : N ≤ s.natDegree * (s.natDegree - p)) :
    ∃ Φ : (Unified.towerIdxS (Unified.hiddenWidthsFin d) (h - 2)
        ⊕ Fin (Unified.hiddenWidthsFin d (h - 2)) → ℝ) ≃L[ℝ] (layered d False).Param,
      (Module.finrank ℝ (layered d False).Param
        = Fintype.card (Unified.towerIdxS (Unified.hiddenWidthsFin d) (h - 2))
          + Unified.hiddenWidthsFin d (h - 2)) ∧
      ∀ θ, lieDim
          (Unified.coeffFam N (Unified.towerS s (Unified.hiddenWidthsFin d) (h - 2)).readout) θ
        ≤ ((layered d False).family (fun z => s.eval z) ∅).lieRank (Φ θ) := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 + 1 := ⟨h - 2, by omega⟩
  set E : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1 with hE
  have hEi : ∀ i (hi : i < L + 1 + 1 + 1), E i = d ⟨i, hi⟩ := fun i hi => by
    show (if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  have e : d = Unified.layerWidths E (L + 1) := funext fun ℓ => (hEi ℓ ℓ.isLt).symm
  have h0 : E 0 = 1 := (hEi 0 (by omega)).trans hfirst
  have h1 : E (L + 2) = 1 := (hEi (L + 2) (by omega)).trans hlast
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths E (L + 1) ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  have key : ∀ d' : Fin (L + 1 + 1 + 1) → ℕ, d' = Unified.layerWidths E (L + 1) →
      ∃ Φ : (Unified.towerIdxS (Unified.hiddenWidths E) L
          ⊕ Fin (Unified.hiddenWidths E L) → ℝ) ≃L[ℝ] (layered d' False).Param,
        (Module.finrank ℝ (layered d' False).Param
          = Fintype.card (Unified.towerIdxS (Unified.hiddenWidths E) L)
            + Unified.hiddenWidths E L) ∧
        ∀ θ, lieDim
            (Unified.coeffFam N (Unified.towerS s (Unified.hiddenWidths E) L).readout) θ
          ≤ ((layered d' False).family (fun z => s.eval z) ∅).lieRank (Φ θ) := by
    rintro _ rfl
    exact ⟨Unified.paramEquivS h0 h1, Unified.finrank_param_towerGraphS h0 h1,
      Unified.lieDim_coeffFam_towerS_le_lieRank h0 h1 hpos'
        (Unified.coeff_natDegree_ne_zero_of_lt hp) (Unified.le_of_gap hp hgap) hN⟩
  exact key d e

/-- **The count of the balances** for an architecture `d = (d_0, …, d_h)` with `h ≥ 2`: the
balances of the network of case (S) are the hidden neurons of the layers `2, …, h - 1`. -/
theorem layered.card_κ_add_card_τ_towerS {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (s : Polynomial ℝ) :
    Fintype.card (Unified.towerS s (Unified.hiddenWidthsFin d) (h - 2)).κ
        + Fintype.card (Unified.towerS s (Unified.hiddenWidthsFin d) (h - 2)).τ
      = Fintype.card (layered d False).Hidden - d ⟨1, by omega⟩ := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 + 1 := ⟨h - 2, by omega⟩
  set E : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1 with hE
  have hEi : ∀ i (hi : i < L + 1 + 1 + 1), E i = d ⟨i, hi⟩ := fun i hi => by
    show (if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  have e : d = Unified.layerWidths E (L + 1) := funext fun ℓ => (hEi ℓ ℓ.isLt).symm
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths E (L + 1) ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  rw [← hEi 1 (by omega)]
  have key : ∀ d' : Fin (L + 1 + 1 + 1) → ℕ, d' = Unified.layerWidths E (L + 1) →
      Fintype.card (Unified.towerS s (Unified.hiddenWidths E) L).κ
          + Fintype.card (Unified.towerS s (Unified.hiddenWidths E) L).τ
        = Fintype.card (layered d' False).Hidden - E 1 := by
    rintro _ rfl
    exact Unified.card_κ_add_card_τ_towerS_eq_sub hpos' s
  exact key d e

/-- **Proposition `app-m-prop:main` in case (S) implies the lower bound `K(θ) ≥ D - S'`** for the
real polynomial network (equation `pt-top`): for an architecture `d = (d_0, …, d_h)` with `h ≥ 2`,
`d_0 = d_h = 1`, no biases, `d_ℓ ≥ 2` for `1 ≤ ℓ ≤ h - 2`, and the activation `σ = s` in all hidden
layers, where `r = deg σ ≥ 2`, `p < r` is the second largest exponent with `σ_p ≠ 0`, there is a
parameter with `D ≤ K(θ) + (S - d_1)`. -/
theorem layered.exists_le_lieRank_add_of_poly {h : ℕ} (hh : 2 ≤ h) (d : Fin (h + 1) → ℕ)
    (hfirst : d 0 = 1) (hlast : d (Fin.last h) = 1) (hpos : ∀ ℓ, 0 < d ℓ)
    (hd : ∀ ℓ : Fin (h + 1), 1 ≤ (ℓ : ℕ) → (ℓ : ℕ) + 2 ≤ h → 2 ≤ d ℓ)
    {s : Polynomial ℝ} {p : ℕ} (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0) :
    ∃ θ : (layered d False).Param,
      Module.finrank ℝ (layered d False).Param
        ≤ ((layered d False).family (fun z => s.eval z) ∅).lieRank θ
          + (Fintype.card (layered d False).Hidden - d ⟨1, by omega⟩) := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 + 1 := ⟨h - 2, by omega⟩
  set E : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1 with hE
  have hEi : ∀ i (hi : i < L + 1 + 1 + 1), E i = d ⟨i, hi⟩ := fun i hi => by
    show (if hi : i < L + 1 + 1 + 1 then d ⟨i, hi⟩ else 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  have e : d = Unified.layerWidths E (L + 1) := funext fun ℓ => (hEi ℓ ℓ.isLt).symm
  have h0 : E 0 = 1 := (hEi 0 (by omega)).trans hfirst
  have h1 : E (L + 2) = 1 := (hEi (L + 2) (by omega)).trans hlast
  have hpos' : ∀ ℓ, 0 < Unified.layerWidths E (L + 1) ℓ := fun ℓ => by rw [← e]; exact hpos ℓ
  have hd' : ∀ i < L, 2 ≤ E (i + 1) := fun i hi => by
    rw [hEi (i + 1) (by omega)]
    exact hd _ (by simp) (by simp; omega)
  rw [← hEi 1 (by omega)]
  have key : ∀ d' : Fin (L + 1 + 1 + 1) → ℕ, d' = Unified.layerWidths E (L + 1) →
      ∃ θ : (layered d' False).Param,
        Module.finrank ℝ (layered d' False).Param
          ≤ ((layered d' False).family (fun z => s.eval z) ∅).lieRank θ
            + (Fintype.card (layered d' False).Hidden - E 1) := by
    rintro _ rfl
    exact Unified.exists_le_lieRank_add_of_poly h0 h1 hpos' hr hp hsp hgap hd'
  exact key d e

end ConservationLaws
