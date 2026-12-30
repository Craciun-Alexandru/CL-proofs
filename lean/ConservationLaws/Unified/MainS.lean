/-
Case (S) of Proposition `app-m-prop:main`.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, equation
`app-m-eq:first-layer`, Lemma `app-m-lem:start`.

Let `σ(z) = ∑_{i ≤ r} σ_i z^i` be a polynomial of degree `r ≥ 2` which is not a monomial, let
`p < r` be the second largest exponent with `σ_p ≠ 0` and `e = r - p`. The network has one input,
one linear output, the activations `app-m-eq:first-layer` in the first hidden layer and `z^r` in
all further hidden layers. With the widths `d 0, d 1, …` of the hidden layers, the feature system
`towerS s d ℓ` describes the activations of the hidden layer `ℓ + 1`.

* `FeatSys.lieDim_add_card_le`: if the balances are laws and their gradients are independent, the
  rank of the coefficient fields is at most the number of parameters minus the number of balances.
* `FeatSys.exists_lieDim_add_card_eq`: if moreover the system is complete, equality holds at some
  parameter.
* `seedSys_good`: the first layer satisfies the invariants of the induction (`FeatSys.Good`) with
  `e = r - p`.
* `towerS_good`, `towerS_complete`: **Proposition `app-m-prop:main` in case (S)**.
* `towerS_exists_lieDim_add_eq`: the rank is exactly `D - S'` at some parameter, `S'` the number
  of neurons in the homogeneous layers.
-/
import ConservationLaws.Unified.Good
import ConservationLaws.Unified.SeedSys

set_option linter.unusedSectionVars false

namespace ConservationLaws.Unified

open MvPolynomial Module

/-! ### The rank at a generic parameter -/

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {𝔞 : FeatSys ι 𝒳 n} {r N : ℕ}

/-- **Upper bound for the rank**: if the balances of the network with one linear output on top of
`𝔞` annihilate the coefficients and their gradients are independent at `(θ, w)`, then the rank of
the coefficient fields at `(θ, w)` is at most the number of parameters minus the number of
balances. -/
theorem lieDim_add_card_le (hlaws : 𝔞.Laws r) (hr : r ≠ 0) (hnb : Function.Injective 𝔞.nb)
    {θ : ι → ℝ} (hli : 𝔞.LowerIndep θ) {w : Fin n → ℝ} (hw : ∀ t, w (𝔞.nb t) ≠ 0) :
    lieDim (coeffFam N 𝔞.readout) (Sum.elim θ w) + Fintype.card 𝔞.κ + Fintype.card 𝔞.τ ≤
      Fintype.card ι + n := by
  have h1 := lieDim_add_finrank_le N 𝔞.readout (𝔞.readoutBal r) hlaws.readoutBal (Sum.elim θ w)
  rw [finrank_span_eq_card (hli.readoutBal hnb hr hw), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin] at h1
  omega

/-- **The rank at a generic parameter**: if the balances are laws, the system is complete and the
gradients of the balances below the last layer are independent somewhere, then at some parameter
the rank of the coefficient fields is exactly the number of parameters minus the number of
balances. -/
theorem exists_lieDim_add_card_eq (hlaws : 𝔞.Laws r) (hr : r ≠ 0)
    (hnb : Function.Injective 𝔞.nb) (hc : 𝔞.Complete N) (hli : ∃ θ, 𝔞.LowerIndep θ) :
    ∃ θ : ι ⊕ Fin n → ℝ,
      lieDim (coeffFam N 𝔞.readout) θ + Fintype.card 𝔞.κ + Fintype.card 𝔞.τ =
        Fintype.card ι + n := by
  obtain ⟨θ₀, hθ₀⟩ := hc
  obtain ⟨θl, hθl⟩ := hli
  obtain ⟨Pl, hPl0, hPl⟩ := hθl.exists_poly
  let Q : MvPolynomial (ι ⊕ Fin n) ℝ := rename Sum.inl Pl * ∏ t, X (Sum.inr (𝔞.nb t))
  have hQ0 : Q ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).2 hPl0)
      (Finset.prod_ne_zero_iff.2 fun t _ => X_ne_zero _)
  have hev := eventually_lieDim_ge (B := coeffFam N 𝔞.readout) (fun k => contDiff_polyEval _) θ₀
  obtain ⟨U, hUsub, hUo, hθ₀U⟩ := mem_nhds_iff.1 hev
  obtain ⟨θ₁, hθ₁U, hθ₁Q⟩ :=
    (dense_setOf_eval_ne_zero hQ0).inter_open_nonempty U hUo ⟨θ₀, hθ₀U⟩
  have hθ₁Q' : eval θ₁ Q ≠ 0 := hθ₁Q
  simp only [Q, map_mul, map_prod, eval_rename, eval_X] at hθ₁Q'
  have hw := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hθ₁Q')
  have hup := lieDim_add_card_le (N := N) hlaws hr hnb (hPl _ (left_ne_zero_of_mul hθ₁Q'))
    (w := θ₁ ∘ Sum.inr) fun t => hw t (Finset.mem_univ t)
  rw [Sum.elim_comp_inl_inr] at hup
  have hlow : lieDim (coeffFam N 𝔞.readout) θ₀ ≤ lieDim (coeffFam N 𝔞.readout) θ₁ := hUsub hθ₁U
  exact ⟨θ₁, by omega⟩

end FeatSys

/-! ### The first layer -/

variable {s : Polynomial ℝ} {p N : ℕ}

/-- **The first layer of case (S) satisfies the invariants of the induction** (Lemma
`app-m-lem:start` and equation `app-m-eq:two-terms` for the first layer): with `r = deg σ ≥ 2`,
the second largest exponent `p` with `σ_p ≠ 0`, `e = r - p`, `(r - 1) e < N` and width `n ≥ 2`. -/
theorem seedSys_good (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hN : (s.natDegree - 1) * (s.natDegree - p) < N) {n : ℕ} (hn : 2 ≤ n) :
    (seedSys s n).Good s.natDegree (s.natDegree - p) N () where
  laws := seedSys_laws _
  zeroBelow := seedSys_zeroBelow hgap
  nz := seedSys_coeff_zero_ne_zero hp
  nb_injective := seedSys_nb_injective
  complete := seedSys_complete hr hp hsp
    (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hN)
  twoTerms := seedSys_twoTerms hp hsp hn
  lowerIndep := ⟨0, seedSys_lowerIndep _⟩
  free0 := seedSys_free0 hp
  cov := by
    obtain ⟨P, hP, hP'⟩ := seedSys_free (n := n) hp
    exact ⟨P, hP, fun θ₀ hθ hw hu hwnb ho => FeatSys.cov_of_free (by omega) (hP' _ hθ) hw hu
      (seedSys_lowerIndep _) seedSys_nb_injective hwnb ho⟩

/-! ### The networks of case (S) -/

/-- The index type of the weights of the network of case (S) up to the hidden layer `ℓ + 1`: the
weights `w ∈ ℝ^{d 0}` of the first layer and the weight matrices of the further layers. -/
def towerIdxS (d : ℕ → ℕ) : ℕ → Type
  | 0 => Fin (d 0)
  | ℓ + 1 => towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)

instance towerIdxS.fintype (d : ℕ → ℕ) : ∀ ℓ, Fintype (towerIdxS d ℓ)
  | 0 => inferInstanceAs (Fintype (Fin (d 0)))
  | ℓ + 1 =>
    haveI := towerIdxS.fintype d ℓ
    inferInstanceAs (Fintype (towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))

instance towerIdxS.decidableEq (d : ℕ → ℕ) : ∀ ℓ, DecidableEq (towerIdxS d ℓ)
  | 0 => inferInstanceAs (DecidableEq (Fin (d 0)))
  | ℓ + 1 =>
    haveI := towerIdxS.decidableEq d ℓ
    inferInstanceAs (DecidableEq (towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)))

/-- **The networks of case (S)**: the activations of the hidden layer `ℓ + 1` of the network with
one input, the activations `app-m-eq:first-layer` (`seedSys`) in the first hidden layer and `z^r`,
`r = deg σ`, in the further hidden layers, evaluated at truncated power series. The widths of the
hidden layers are `d 0, d 1, …`; thus `d 0` is the width `d_1` of the first hidden layer in the
paper, and `d ℓ` is `d_{ℓ+1}`. -/
noncomputable def towerS (s : Polynomial ℝ) (d : ℕ → ℕ) :
    ∀ ℓ, FeatSys (towerIdxS d ℓ) Unit (d ℓ)
  | 0 => seedSys s (d 0)
  | ℓ + 1 => (towerS s d ℓ).layer s.natDegree (d (ℓ + 1))

@[simp] theorem towerS_zero (s : Polynomial ℝ) (d : ℕ → ℕ) : towerS s d 0 = seedSys s (d 0) :=
  rfl

@[simp] theorem towerS_succ (s : Polynomial ℝ) (d : ℕ → ℕ) (ℓ : ℕ) :
    towerS s d (ℓ + 1) = (towerS s d ℓ).layer s.natDegree (d (ℓ + 1)) := rfl

/-- The number of weights below the output: `d 0 + ∑_{i < ℓ} d (i + 1) d i`. -/
theorem card_towerIdxS (d : ℕ → ℕ) :
    ∀ ℓ, Fintype.card (towerIdxS d ℓ) = d 0 + ∑ i ∈ Finset.range ℓ, d (i + 1) * d i
  | 0 => by
    show Fintype.card (Fin (d 0)) = _
    simp
  | ℓ + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, ← card_towerIdxS d ℓ]
    show Fintype.card (towerIdxS d ℓ ⊕ Fin (d (ℓ + 1)) × Fin (d ℓ)) = _
    simp

/-- **The number of balances** `S'`: one for every neuron of the homogeneous layers, that is of
the hidden layers above the first: `d 1 + ⋯ + d ℓ`. -/
theorem card_κ_add_card_τ_towerS (s : Polynomial ℝ) (d : ℕ → ℕ) :
    ∀ ℓ, Fintype.card (towerS s d ℓ).κ + Fintype.card (towerS s d ℓ).τ
      = ∑ i ∈ Finset.range ℓ, d (i + 1)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    show Fintype.card (seedSys s (d 0)).κ + Fintype.card (seedSys s (d 0)).τ = 0
    simp [Fintype.card_eq_zero]
  | ℓ + 1 => by
    rw [Finset.sum_range_succ, ← card_κ_add_card_τ_towerS s d ℓ]
    show Fintype.card ((towerS s d ℓ).κ ⊕ (towerS s d ℓ).τ) + Fintype.card (Fin (d (ℓ + 1))) = _
    rw [Fintype.card_sum, Fintype.card_fin]

variable {d : ℕ → ℕ}

/-- **The networks of case (S) are `Good`**: with `r = deg σ ≥ 2`, `p`, `e = r - p` as in
`seedSys_good`, `(r - 1) e < N`, and hidden widths `d 0, …, d ℓ` at least two, the hidden layer
`ℓ + 1` satisfies the invariants of the induction. -/
theorem towerS_good (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hN : (s.natDegree - 1) * (s.natDegree - p) < N) :
    ∀ ℓ, (∀ i ≤ ℓ, 2 ≤ d i) → (towerS s d ℓ).Good s.natDegree (s.natDegree - p) N ()
  | 0, hd => seedSys_good hr hp hsp hgap hN (hd 0 le_rfl)
  | ℓ + 1, hd =>
    (towerS_good hr hp hsp hgap hN ℓ fun i hi => hd i (by omega)).layer hr (hd ℓ (by omega))
      (by omega) hN (hd (ℓ + 1) le_rfl)

/-- **Proposition `app-m-prop:main` in case (S)**. Let `σ = s` have degree `r ≥ 2`, let `p < r` be
the second largest exponent with `σ_p ≠ 0`, `e = r - p`, and `(r - 1) e < N` (for example
`N = r e`). Let the hidden widths `d 0, …, d ℓ` satisfy `d i ≥ 2` for `i < ℓ` and `d ℓ ≥ 1`. Then
the network with one input, one linear output, the activations `app-m-eq:first-layer` in the first
hidden layer and `z^r` in the hidden layers `2, …, ℓ + 1` is complete: at some parameter
`θ : towerIdxS d ℓ ⊕ Fin (d ℓ) → ℝ` the values of the Lie algebra generated by the coefficient
fields of the output, evaluated at truncated power series of order `N`, have dimension at least
`D - S'`. Here `D = card (towerIdxS d ℓ) + d ℓ` is the number of weights
(`card_towerIdxS`), and `S' = card κ + card τ = d 1 + ⋯ + d ℓ` is the number of neurons of the
homogeneous layers (`card_κ_add_card_τ_towerS`). For `ℓ = 0` this is Lemma `app-m-lem:start`. -/
theorem towerS_complete (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree) (hsp : s.coeff p ≠ 0)
    (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hN : (s.natDegree - 1) * (s.natDegree - p) < N) (ℓ : ℕ) (hd : ∀ i < ℓ, 2 ≤ d i)
    (hl : 1 ≤ d ℓ) : (towerS s d ℓ).Complete N := by
  cases ℓ with
  | zero =>
    exact seedSys_complete hr hp hsp (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hN)
  | succ ℓ =>
    have h := (towerS_good (d := d) hr hp hsp hgap hN ℓ fun i hi => hd i (by omega)).complete_layer
      hr (hd ℓ (by omega)) hN (d (ℓ + 1) - 1)
    rw [Nat.sub_add_cancel hl] at h
    exact h

/-- **The rank in case (S) is exactly `D - S'`**: under the hypotheses of `towerS_complete` there
is a parameter at which the dimension of the values of the Lie algebra generated by the
coefficient fields is the number of weights `D` minus the number `S'` of balances. -/
theorem towerS_exists_lieDim_add_eq (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hN : (s.natDegree - 1) * (s.natDegree - p) < N) (ℓ : ℕ) (hd : ∀ i < ℓ, 2 ≤ d i)
    (hl : 1 ≤ d ℓ) :
    ∃ θ : towerIdxS d ℓ ⊕ Fin (d ℓ) → ℝ,
      lieDim (coeffFam N (towerS s d ℓ).readout) θ + Fintype.card (towerS s d ℓ).κ
        + Fintype.card (towerS s d ℓ).τ = Fintype.card (towerIdxS d ℓ) + d ℓ := by
  have hc := towerS_complete hr hp hsp hgap hN ℓ hd hl
  have hr0 : s.natDegree ≠ 0 := by omega
  cases ℓ with
  | zero =>
    exact FeatSys.exists_lieDim_add_card_eq (seedSys_laws s.natDegree) hr0 seedSys_nb_injective
      hc ⟨0, seedSys_lowerIndep _⟩
  | succ ℓ =>
    have hg := towerS_good (d := d) hr hp hsp hgap hN ℓ fun i hi => hd i (by omega)
    exact FeatSys.exists_lieDim_add_card_eq (hg.laws.layer _) hr0 (fun _ _ h => h) hc
      ⟨_, hg.lowerIndep.choose_spec.layer hg.nb_injective hr0 (V := fun _ => 1)
        fun _ => ⟨⟨0, by omega⟩, one_ne_zero⟩⟩

/-- `towerS_exists_lieDim_add_eq` with the counts written out: at some parameter the rank of the
coefficient fields plus `d 1 + ⋯ + d ℓ` is `d 0 + ∑_{i < ℓ} d (i + 1) d i + d ℓ`. -/
theorem towerS_exists_lieDim_add_sum_eq (hr : 2 ≤ s.natDegree) (hp : p < s.natDegree)
    (hsp : s.coeff p ≠ 0) (hgap : ∀ i, p < i → i < s.natDegree → s.coeff i = 0)
    (hN : (s.natDegree - 1) * (s.natDegree - p) < N) (ℓ : ℕ) (hd : ∀ i < ℓ, 2 ≤ d i)
    (hl : 1 ≤ d ℓ) :
    ∃ θ : towerIdxS d ℓ ⊕ Fin (d ℓ) → ℝ,
      lieDim (coeffFam N (towerS s d ℓ).readout) θ + ∑ i ∈ Finset.range ℓ, d (i + 1) =
        d 0 + ∑ i ∈ Finset.range ℓ, d (i + 1) * d i + d ℓ := by
  obtain ⟨θ, hθ⟩ := towerS_exists_lieDim_add_eq hr hp hsp hgap hN ℓ hd hl
  refine ⟨θ, ?_⟩
  rw [← card_κ_add_card_τ_towerS s d ℓ, ← card_towerIdxS d ℓ, ← add_assoc]
  exact hθ

end ConservationLaws.Unified
