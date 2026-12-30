/-
The invariants of the induction in Proposition `app-m-prop:main`, their propagation, and the
networks of case (M). Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`.

`FeatSys.Good 𝔞 r e N x` collects the properties of a feature system used by the induction step
(`FeatSys.complete_layer_succ`): the balances are conservation laws, the coefficients of `δ^j`,
`0 < j < e`, of the activations vanish and their constant coefficients do not, the neurons with a
balance are distinct, the system is complete, the first two terms and the gradients of the
balances are independent somewhere, the constant coefficients move freely generically, and they
cover an open set (`FeatSys.Cov`) generically.

* `FeatSys.Good.complete_layer`: adding a homogeneous layer of positive width gives a complete
  system;
* `FeatSys.Good.layer`: adding a homogeneous layer of width at least two preserves `Good`;
* `inputSys.good`: the inputs are `Good` (`e = 1`);
* `towerM_complete`: **Proposition `app-m-prop:main` in case (M)** with one output: the network
  with the activation `z^r` in all hidden layers, of widths `d 0, …, d ℓ`, `d i ≥ 2` for `i < ℓ`,
  is complete for every truncation order `N ≥ r`.
-/
import ConservationLaws.Unified.Step
import ConservationLaws.Unified.Tower

set_option linter.unusedSectionVars false

namespace ConservationLaws.Unified

open MvPolynomial

namespace FeatSys

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The invariants of the induction** in Proposition `app-m-prop:main`, for the activation
`z^r`, the order `e` of the first nonconstant term, the truncation order `N` and the input `x`. -/
structure Good (𝔞 : FeatSys ι 𝒳 n) (r e N : ℕ) (x : 𝒳) : Prop where
  laws : 𝔞.Laws r
  zeroBelow : 𝔞.ZeroBelow e
  nz : ∀ x k, (𝔞.a x k).coeff 0 ≠ 0
  nb_injective : Function.Injective 𝔞.nb
  complete : 𝔞.Complete N
  twoTerms : ∃ θ, LinearIndependent ℝ ![𝔞.A0 x θ, 𝔞.Ae e x θ]
  lowerIndep : ∃ θ, 𝔞.LowerIndep θ
  free0 : ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ θ, eval θ P ≠ 0 → 𝔞.Free0 x θ
  cov : ∃ P : MvPolynomial ι ℝ, P ≠ 0 ∧ ∀ θ₀ : (ι ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ,
    eval (θ₀ ∘ Sum.inl ∘ Sum.inl) P ≠ 0 →
    LinearIndependent ℝ ![fun k => θ₀ (Sum.inl (Sum.inr (0, k))),
      𝔞.A0 x (θ₀ ∘ Sum.inl ∘ Sum.inl)] →
    ∑ k, θ₀ (Sum.inl (Sum.inr (0, k))) * 𝔞.A0 x (θ₀ ∘ Sum.inl ∘ Sum.inl) k = 0 →
    (∀ t, θ₀ (Sum.inl (Sum.inr (0, 𝔞.nb t))) ≠ 0) → θ₀ (Sum.inr 0) ≠ 0 → 𝔞.Cov r θ₀

variable {𝔞 : FeatSys ι 𝒳 n} {r e N : ℕ} {x : 𝒳}

/-- **The induction step of Proposition `app-m-prop:main`**: adding a homogeneous layer of
positive width to a `Good` system gives a complete system. -/
theorem Good.complete_layer (h : 𝔞.Good r e N x) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hN : (r - 1) * e < N) (m : ℕ) : (𝔞.layer r (m + 1)).Complete N :=
  complete_layer_succ hr hn hN h.laws h.zeroBelow h.nz h.nb_injective h.complete h.twoTerms
    h.lowerIndep h.cov m

/-- **The invariants propagate**: adding a homogeneous layer of width at least two to a `Good`
system gives a `Good` system. -/
theorem Good.layer (h : 𝔞.Good r e N x) (hr : 2 ≤ r) (hn : 2 ≤ n) (he : 0 < e)
    (hN : (r - 1) * e < N) {m : ℕ} (hm : 2 ≤ m) : (𝔞.layer r m).Good r e N x := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hn0 : 0 < n := by omega
  have hr0 : r ≠ 0 := by omega
  -- independence of the gradients of the balances of the new system
  have hli : (𝔞.layer r (m + 1)).LowerIndep (Sum.elim h.lowerIndep.choose fun _ => 1) :=
    h.lowerIndep.choose_spec.layer h.nb_injective hr0 fun _ => ⟨0, one_ne_zero⟩
  obtain ⟨Pl, hPl, hPl'⟩ := hli.exists_poly
  obtain ⟨Pf, hPf, hPf'⟩ := exists_poly_free_layer (r := r) (by omega) hn (h.nz x) h.free0 (m + 1)
  refine
    { laws := h.laws.layer (m + 1)
      zeroBelow := h.zeroBelow.layer r (m + 1)
      nz := coeff_zero_layer_ne_zero (fun x' => ⟨⟨0, hn0⟩, h.nz x' _⟩) r (m + 1)
      nb_injective := fun _ _ h => h
      complete := h.complete_layer hr hn hN m
      twoTerms := ?_
      lowerIndep := ⟨_, hli⟩
      free0 := ⟨Pf, hPf, fun θ hθ => (hPf' θ hθ).free0⟩
      cov := ⟨Pf * Pl, mul_ne_zero hPf hPl, fun θ₀ hP hw hu hwnb ho => ?_⟩ }
  · obtain ⟨θ, hθ⟩ := h.twoTerms
    obtain ⟨V, hV⟩ := twoTerms_layer (r := r) h.zeroBelow he (by omega) hm hθ
    exact ⟨_, hV⟩
  · rw [map_mul, mul_ne_zero_iff] at hP
    exact cov_of_free (by omega) (hPf' _ hP.1) hw hu (hPl' _ hP.2) (fun _ _ h => h) hwnb ho

end FeatSys

/-! ### The inputs and the networks of case (M) -/

namespace inputSys

variable {n : ℕ}

/-- For the input `x_k = 1 + k δ` the first two terms are independent. -/
theorem linearIndependent_linInput (hn : 2 ≤ n) (θ : Empty → ℝ) :
    LinearIndependent ℝ ![(inputSys n).A0 (linInput n) θ, (inputSys n).Ae 1 (linInput n) θ] := by
  refine linearIndependent_pair_of_minor (k := ⟨0, by omega⟩) (k' := ⟨1, by omega⟩) ?_
  rw [A0_eq, Ae_eq]
  simp [linInput, Polynomial.coeff_one, Polynomial.coeff_X]

/-- **The inputs are `Good`** (with `e = 1`), for the input `x_k = 1 + k δ`. -/
theorem good {r N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) : (inputSys n).Good r 1 N (linInput n) where
  laws := laws r
  zeroBelow := zeroBelow_one
  nz := coeff_zero_ne_zero
  nb_injective := nb_injective
  complete := complete hN
  twoTerms := ⟨isEmptyElim, linearIndependent_linInput hn _⟩
  lowerIndep := ⟨isEmptyElim, lowerIndep _⟩
  free0 := ⟨1, one_ne_zero, fun θ _ => free0 _ θ⟩
  cov := ⟨1, one_ne_zero, fun θ₀ _ hw hu _ _ => by
    rw [A0_eq] at hu
    exact cov hu (hw.ne_zero 0)⟩

end inputSys

variable {d : ℕ → ℕ} {r N : ℕ}

/-- **The networks of case (M) are `Good`**: if the widths `d 0, …, d ℓ` are at least two and
`2 ≤ r ≤ N`, the layer `ℓ` of the network with the activation `z^r` is `Good` for the input
`x_k = 1 + k δ`. -/
theorem towerM_good (hr : 2 ≤ r) (hN : r ≤ N) :
    ∀ ℓ, (∀ i ≤ ℓ, 2 ≤ d i) → (towerM d r ℓ).Good r 1 N (inputSys.linInput (d 0))
  | 0, hd => inputSys.good (hd 0 le_rfl) (by omega)
  | ℓ + 1, hd =>
    (towerM_good hr hN ℓ fun i hi => hd i (by omega)).layer hr (hd ℓ (by omega)) one_pos
      (by omega) (hd (ℓ + 1) le_rfl)

/-- **Proposition `app-m-prop:main` in case (M)**, with one output: for `2 ≤ r ≤ N` and widths
`d 0, …, d ℓ` with `d i ≥ 2` for `i < ℓ` and `d ℓ ≥ 1`, the network with the activation `z^r` in
all hidden layers and one linear output is complete: at some parameter the rank of the coefficient
fields is the number of parameters minus the number of balances. -/
theorem towerM_complete (hr : 2 ≤ r) (hN : r ≤ N) (ℓ : ℕ) (hd : ∀ i < ℓ, 2 ≤ d i)
    (hl : 1 ≤ d ℓ) : (towerM d r ℓ).Complete N := by
  cases ℓ with
  | zero => exact inputSys.complete (by omega)
  | succ ℓ =>
    have h := (towerM_good (d := d) hr hN ℓ fun i hi => hd i (by omega)).complete_layer hr
      (hd ℓ (by omega)) (by omega) (d (ℓ + 1) - 1)
    rw [Nat.sub_add_cancel hl] at h
    exact h

end ConservationLaws.Unified
