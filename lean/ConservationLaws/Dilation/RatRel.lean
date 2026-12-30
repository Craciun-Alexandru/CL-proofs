/-
"The remaining linear dependence" in Section `an-dilation` of Appendix `sec:appendix-analytic`
(sections/appendix/c2-analytic.tex), equations (2) and (3): `σ` real analytic with a relation
`P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0` (in the paper `R σ' = σ - q` with `R = -P₂/P₁`,
`q = -P₀/P₁`).

Proved here: if `σ` is transcendental over the polynomials and `R` is not an affine function,
the tangent kernel is zero at a parameter of the same kind as in `Dilation/Descent.lean`, and
the Lie rank is full there, with and without biases
(`AnalyticStatement.fullRankScalar_of_ratRelData`). This is the case of the paper in which
"(3) descends to zero kernel" (first sentence of Section `an-minimal`). Not covered: algebraic
`σ` (Sections `an-minimal`, `an-rad`) and affine `R` (for constant `R` this is "a polynomial
plus an exponential", Section `an-retained`).
-/
import ConservationLaws.Dilation.RatDeriv

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

namespace Dilation

open scoped Topology Classical
open Finset Polynomial Filter Module

/-- A relation `P₂ σ' + P₁ σ + P₀ = 0` on the line with `P₁ ≠ 0`, `P₂ ≠ 0`, for a `σ` which is
transcendental over the polynomials. -/
structure RelCore (σ : ℝ → ℝ) where
  P0 : ℝ[X]
  P1 : ℝ[X]
  P2 : ℝ[X]
  hrel : ∀ z : ℝ, P2.eval z * deriv σ z + P1.eval z * σ z + P0.eval z = 0
  hP1 : P1 ≠ 0
  hP2 : P2 ≠ 0
  htr : ∀ (N : ℕ) (p : Fin (N + 1) → ℝ[X]),
    (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0) → p = 0

/-- The data of the class of this file: a relation as in `RelCore` such that `R = -P₂/P₁` is
not affine. -/
structure RatRelData (σ : ℝ → ℝ) extends RelCore σ where
  hna : ∀ a b : ℝ, P2 ≠ (C a * X + C b) * P1

theorem scl_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {t : ℝ} (ht : t ≠ 0) : scl p t ≠ 0 := by
  intro h
  apply hp
  refine Polynomial.funext fun z => ?_
  have h1 := congrArg (eval (z / t)) h
  rw [eval_scl, mul_div_cancel₀ _ ht] at h1
  simpa using h1

theorem scl_affine {P1 P2 : ℝ[X]} {t : ℝ} (ht : t ≠ 0) {c a b : ℝ}
    (h : C c * scl P2 t = (C a + C b * X) * scl P1 t) :
    C c * P2 = (C a + C (b / t) * X) * P1 := by
  refine Polynomial.funext fun z => ?_
  have h1 := congrArg (eval (z / t)) h
  simp only [eval_mul, eval_C, eval_add, eval_X, eval_scl, mul_div_cancel₀ _ ht] at h1
  simp only [eval_mul, eval_C, eval_add, eval_X]
  linear_combination h1

/-! ### Sets which determine analytic functions, and the property passed between layers -/

/-- A subset of `[0, 1]` on which an analytic function on `[0, 1]` cannot vanish unless it
vanishes on `[0, 1]`. -/
def Det (S : Set ℝ) : Prop :=
  S ⊆ Set.Icc (0 : ℝ) 1 ∧ ∀ u ∈ An (Set.Icc (0 : ℝ) 1), (∀ x ∈ S, u x = 0) →
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0

theorem Det.nonempty {S : Set ℝ} (h : Det S) : S.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h1 := h.2 (fun _ => (1 : ℝ)) (fun _ _ => analyticAt_const) (by simp [hne]) 0
    ⟨le_rfl, zero_le_one⟩
  exact one_ne_zero h1

theorem det_Icc : Det (Set.Icc (0 : ℝ) 1) := ⟨subset_rfl, fun _ _ h => h⟩

/-- The set where an analytic function `a ≢ 0` does not vanish determines analytic functions. -/
theorem det_ne {a : ℝ → ℝ} (ha : a ∈ An (Set.Icc (0 : ℝ) 1))
    (hne : ∃ x ∈ Set.Icc (0 : ℝ) 1, a x ≠ 0) : Det {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ a x ≠ 0} := by
  refine ⟨fun x hx => hx.1, fun u hu hzero => ?_⟩
  have h := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (mem_An.mp ha) (mem_An.mp hu)
    (fun z hz => by
      by_cases h : a z = 0
      · rw [h, zero_mul]
      · rw [hzero z ⟨hz, h⟩, mul_zero]) isPreconnected_Icc
  rcases h with h | h
  · obtain ⟨x, hx, hxne⟩ := hne
    exact absurd (h x hx) hxne
  · exact h

/-- The functions `f` with `a f = φ` on `S` for some `φ ∈ F₀`. -/
def quotSpace (F0 : Submodule ℝ (ℝ → ℝ)) (a : ℝ → ℝ) (S : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ φ ∈ F0, ∀ x ∈ S, a x * f x = φ x}
  add_mem' := by
    rintro f1 f2 ⟨φ, hφ, h1⟩ ⟨ψ, hψ, h2⟩
    exact ⟨φ + ψ, F0.add_mem hφ hψ, fun x hx => by
      simp only [Pi.add_apply]
      rw [mul_add, h1 x hx, h2 x hx]⟩
  zero_mem' := ⟨0, F0.zero_mem, fun x _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨φ, hφ, h1⟩
    exact ⟨c • φ, F0.smul_mem c hφ, fun x hx => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← h1 x hx]
      ring⟩

/-- The functions which are `ω + μ g` on `S` with `ω, μ ∈ F`. -/
def affSpace (F : Submodule ℝ (ℝ → ℝ)) (g : ℝ → ℝ) (S : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {v | ∃ ω ∈ F, ∃ μ ∈ F, ∀ x ∈ S, v x = ω x + μ x * g x}
  add_mem' := by
    rintro f1 f2 ⟨ω, hω, μ, hμ, h1⟩ ⟨ω', hω', μ', hμ', h2⟩
    exact ⟨ω + ω', F.add_mem hω hω', μ + μ', F.add_mem hμ hμ', fun x hx => by
      simp only [Pi.add_apply]
      rw [h1 x hx, h2 x hx]
      ring⟩
  zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, fun x _ => by simp⟩
  smul_mem' := by
    rintro c f ⟨ω, hω, μ, hμ, h1⟩
    exact ⟨c • ω, F.smul_mem c hω, c • μ, F.smul_mem c hμ, fun x hx => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1 x hx]
      ring⟩

theorem mem_affSpace_of_mem {F : Submodule ℝ (ℝ → ℝ)} {g : ℝ → ℝ} {S : Set ℝ} {w : ℝ → ℝ}
    (hw : w ∈ F) : w ∈ affSpace F g S :=
  ⟨w, hw, 0, F.zero_mem, fun x _ => by simp⟩

/-- The powers `g^d`, `d ≤ N`, are independent on `S` with coefficients in `F`. -/
def PGS (g : ℝ → ℝ) (F : Submodule ℝ (ℝ → ℝ)) (N : ℕ) (S : Set ℝ) : Prop :=
  ∀ w : ℕ → ℝ → ℝ, (∀ d, w d ∈ F) →
    (∀ x ∈ S, ∑ d ∈ range (N + 1), w d x * g x ^ d = 0) → ∀ d ≤ N, ∀ x ∈ S, w d x = 0

/-- The property of a pair `(g, V)` which is passed from layer to layer: on a set `S` which
determines analytic functions, `V ⊆ F + F g` for a space `F ∋ 1` over which the powers of `g`
up to `N` are independent. -/
def Inv2 (g : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ)) (N : ℕ) : Prop :=
  ∃ (F : Submodule ℝ (ℝ → ℝ)) (S : Set ℝ), Det S ∧ (fun _ : ℝ => (1 : ℝ)) ∈ F ∧
    V ≤ affSpace F g S ∧ PGS g F N S

theorem poly_zero_of_PGS {g : ℝ → ℝ} {F : Submodule ℝ (ℝ → ℝ)} {N : ℕ} {S : Set ℝ}
    (hPG : PGS g F N S) (px : ℝ → ℝ[X]) (hdeg : ∀ x, (px x).natDegree ≤ N)
    (hF : ∀ d, (fun x => (px x).coeff d) ∈ F) (hev : ∀ x ∈ S, (px x).eval (g x) = 0) :
    ∀ x ∈ S, px x = 0 := by
  have hall := hPG (fun d x => (px x).coeff d) hF (fun x hx => by
    rw [← hev x hx, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg x))])
  intro x hx
  ext d
  rw [coeff_zero]
  rcases Nat.lt_or_ge N d with hlt | hge
  · exact coeff_eq_zero_of_natDegree_lt ((hdeg x).trans_lt hlt)
  · exact hall d hge x hx

theorem const_poly_zero_of_PGS {g : ℝ → ℝ} {F : Submodule ℝ (ℝ → ℝ)} {N : ℕ} {S : Set ℝ}
    (hPG : PGS g F N S) (h1F : (fun _ : ℝ => (1 : ℝ)) ∈ F) (hS : S.Nonempty) (p : ℝ[X])
    (hdeg : p.natDegree ≤ N) (hev : ∀ x ∈ S, p.eval (g x) = 0) : p = 0 := by
  obtain ⟨x0, hx0⟩ := hS
  refine poly_zero_of_PGS hPG (fun _ => p) (fun _ => hdeg) (fun d => ?_) hev x0 hx0
  have e : (fun _ : ℝ => p.coeff d) = p.coeff d • (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    simp
  rw [e]
  exact F.smul_mem _ h1F

/-! ### The scales of one layer -/

/-- One more neuron: for all small `t ≠ 0` the functions `1, σ(s_k g), σ(t g)` are again
independent with coefficients in `E`. -/
theorem li_step {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (htr1 : ∀ p : Fin (1 + 1) → ℝ[X],
      (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0) → p = 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) (E : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) {m : ℕ} {s : ℕ → ℝ}
    (hLI : LI1 σ g E m s) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), LI1 σ g E (m + 1) (fun k => if k = m then t else s k) := by
  set Ek : Submodule ℝ (ℝ → ℝ) :=
    E ⊔ ⨆ k : Fin m, E.map (LinearMap.mulLeft ℝ (fun x => σ (s k * g x))) with hEk
  have hEkAn : Ek ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hE (iSup_le fun k => ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact (comp_mem_An hσ hg (s k)).mul (hE hw)
  have hdil := dilation_sub (q := 1 + 1) (f := fun i z => σ z ^ (i : ℕ)) zero_lt_one
    (pow_htr hσ 1) htr1 hg hgc Ek hEkAn
  filter_upwards [hdil] with t ht
  intro e0 e he0 he hrel
  have hsum : ∀ x, ∑ k ∈ range m, e k x * σ ((if k = m then t else s k) * g x)
      = ∑ k ∈ range m, e k x * σ (s k * g x) := by
    intro x
    refine sum_congr rfl fun k hk => ?_
    have hkm : k ≠ m := (mem_range.mp hk).ne
    simp only [hkm, ite_false]
  have hw0 : (fun x => e0 x + ∑ k ∈ range m, e k x * σ (s k * g x)) ∈ Ek := by
    have e' : (fun x => e0 x + ∑ k ∈ range m, e k x * σ (s k * g x))
        = e0 + ∑ k ∈ range m, (fun x => σ (s k * g x) * e k x) := by
      funext x
      simp only [Pi.add_apply, Finset.sum_apply]
      congr 1
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [e']
    refine Submodule.add_mem _ (le_sup_left (a := E) he0) (Submodule.sum_mem _ fun k hk => ?_)
    have hk' := mem_range.mp hk
    refine (le_sup_right : _ ≤ Ek) ?_
    exact (le_iSup (fun k : Fin m => E.map (LinearMap.mulLeft ℝ (fun x => σ (s k * g x))))
      ⟨k, hk'⟩) ⟨e k, he k (by omega), rfl⟩
  have key := ht ![fun x => e0 x + ∑ k ∈ range m, e k x * σ (s k * g x), e m]
    (fun i => by
      fin_cases i
      · exact hw0
      · exact le_sup_left (a := E) (he m (by omega)))
    (fun x hx => by
      have h3 := hrel x hx
      rw [sum_range_succ, hsum x] at h3
      simp only [ite_true] at h3
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
        pow_zero, pow_one, mul_one]
      linarith)
  have k0 := key 0
  have k1 := key 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k0 k1
  obtain ⟨h0, hk⟩ := hLI e0 e he0 (fun k hk => he k (by omega)) k0
  refine ⟨h0, fun k hk' => ?_⟩
  rcases Nat.lt_or_ge k m with hlt | hge
  · exact hk k hlt
  · obtain rfl : k = m := by omega
    exact k1

/-- Scales for `m` neurons with `1, σ(s_k g)` independent over `E`, and with a further property
`Pr` which holds for all small values of each new scale. -/
theorem exists_li {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (htr1 : ∀ p : Fin (1 + 1) → ℝ[X],
      (∀ᶠ z in 𝓝 (0 : ℝ), ∑ i, (p i).eval z * σ z ^ (i : ℕ) = 0) → p = 0)
    {g : ℝ → ℝ} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hgc : ¬ ∃ c : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = c) (E : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ E] (hE : E ≤ An (Set.Icc (0 : ℝ) 1)) (Pr : ℕ → (ℕ → ℝ) → Prop)
    (hPr0 : Pr 0 (fun _ => 1))
    (hPrs : ∀ (m : ℕ) (s : ℕ → ℝ), (∀ k, s k ≠ 0) → Pr m s →
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), Pr (m + 1) (fun k => if k = m then t else s k)) (m : ℕ) :
    ∃ s : ℕ → ℝ, (∀ k, s k ≠ 0) ∧ LI1 σ g E m s ∧ Pr m s := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun _ => one_ne_zero, fun e0 e _ _ hrel => ⟨?_, ?_⟩, hPr0⟩
    · intro x hx
      simpa using hrel x hx
    · intro k hk
      omega
  | succ m ih =>
    obtain ⟨s, hs0, hLI, hPr⟩ := ih
    obtain ⟨t, ⟨ht, htPr⟩, ht0⟩ :=
      (((li_step hσ htr1 hg hgc E hE hLI).and (hPrs m s hs0 hPr)).and
        eventually_mem_nhdsWithin).exists
    refine ⟨_, fun k => ?_, ht, htPr⟩
    show (if k = m then t else s k) ≠ 0
    split_ifs
    · exact ht0
    · exact hs0 k

theorem natDegree_prod_scl_le (p : ℝ[X]) (s : ℕ → ℝ) (T : Finset ℕ) {δ : ℕ}
    (h : p.natDegree ≤ δ) : (∏ k ∈ T, scl p (s k)).natDegree ≤ T.card * δ := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ k ∈ T, (scl p (s k)).natDegree ≤ ∑ k ∈ T, δ :=
        Finset.sum_le_sum fun k _ => (natDegree_scl_le _ _).trans h
    _ = T.card * δ := by simp

/-- **Equation (3) of `an-dilation`** at the explicit parameter. If `1, σ(s_k g)` are
independent over the products of `V` with powers of `g`, and `(g, V)` has the property `Inv2`
(with `F`, `S`), then `c_0 + ∑_k (c_k σ(s_k g) + v_k σ'(s_k g)) = 0` with `v_k ∈ V` gives the
part without `σ` (in the paper `ḃ_j + ∑_i s_i W_{ji} q(u_i) = 0`) and, for each `k`,
`c_k P₂(s_k z) = (ω_k + μ_k z) P₁(s_k z)` with `v_k = ω_k + μ_k g` on `S` (in the paper
`u̇_i = -s_i R(u_i)`). -/
theorem sep_core {σ : ℝ → ℝ} (A : RelCore σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)}
    (h1V : (fun _ : ℝ => (1 : ℝ)) ∈ V) {m : ℕ}
    {s : ℕ → ℝ} (hs0 : ∀ k, s k ≠ 0) {δ : ℕ} (h0δ : A.P0.natDegree ≤ δ)
    (h1δ : A.P1.natDegree ≤ δ) (h2δ : A.P2.natDegree ≤ δ)
    (hLI : LI1 σ g (powSpace g V ((m + 1) * δ)) m s) {F : Submodule ℝ (ℝ → ℝ)} {S : Set ℝ}
    (hSI : S ⊆ Set.Icc (0 : ℝ) 1) (h1F : (fun _ : ℝ => (1 : ℝ)) ∈ F)
    (hVF : V ≤ affSpace F g S) (hPG : PGS g F ((m + 1) * δ + 1) S) {c0 : ℝ} {c : ℕ → ℝ}
    {v : ℕ → ℝ → ℝ} (hv : ∀ k < m, v k ∈ V)
    (hrel : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c0 + ∑ k ∈ range m, (c k * σ (s k * g x) + v k x * deriv σ (s k * g x)) = 0) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, c0 * (∏ k ∈ range m, scl A.P2 (s k)).eval (g x)
      + ∑ k ∈ range m, -(((∏ j ∈ (range m).erase k, scl A.P2 (s j)) * scl A.P0 (s k)).eval (g x)
        * v k x) = 0) ∧
    ∃ ω μ : ℕ → ℝ → ℝ, ∀ k < m, ∀ x ∈ S, v k x = ω k x + μ k x * g x ∧
      C (c k) * scl A.P2 (s k) = (C (ω k x) + C (μ k x) * X) * scl A.P1 (s k) := by
  have hmδ : (m + 1) * δ = m * δ + δ := by ring
  set Pp : ℝ[X] := ∏ k ∈ range m, scl A.P2 (s k) with hPp
  set Ψ : ℕ → ℝ[X] := fun k => ∏ j ∈ (range m).erase k, scl A.P2 (s j) with hΨ
  have hPpdeg : Pp.natDegree ≤ m * δ := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ range m, (scl A.P2 (s k)).natDegree ≤ ∑ k ∈ range m, δ :=
          Finset.sum_le_sum fun k _ => (natDegree_scl_le _ _).trans h2δ
      _ = m * δ := by simp
  have hΨdeg : ∀ k, (Ψ k).natDegree ≤ m * δ := by
    intro k
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ j ∈ (range m).erase k, (scl A.P2 (s j)).natDegree
        ≤ ∑ j ∈ (range m).erase k, δ :=
          Finset.sum_le_sum fun j _ => (natDegree_scl_le _ _).trans h2δ
      _ = ((range m).erase k).card * δ := by simp
      _ ≤ m * δ := by
          refine Nat.mul_le_mul_right _ ?_
          calc ((range m).erase k).card ≤ (range m).card := Finset.card_erase_le
            _ = m := Finset.card_range m
  have hΨne : ∀ k, Ψ k ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.mpr fun j _ => scl_ne_zero A.hP2 (hs0 j)
  have hPpne : Pp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => scl_ne_zero A.hP2 (hs0 j)
  have hΨ1deg : ∀ k, (Ψ k * scl A.P1 (s k)).natDegree ≤ (m + 1) * δ := by
    intro k
    have h1 := hΨdeg k
    have h2 := (natDegree_scl_le A.P1 (s k)).trans h1δ
    have h3 := natDegree_mul_le (p := Ψ k) (q := scl A.P1 (s k))
    omega
  have hΨ0deg : ∀ k, (Ψ k * scl A.P0 (s k)).natDegree ≤ (m + 1) * δ := by
    intro k
    have h1 := hΨdeg k
    have h2 := (natDegree_scl_le A.P0 (s k)).trans h0δ
    have h3 := natDegree_mul_le (p := Ψ k) (q := scl A.P0 (s k))
    omega
  have hPpΨ : ∀ k < m, Pp = scl A.P2 (s k) * Ψ k := fun k hk =>
    (Finset.mul_prod_erase (range m) (fun j => scl A.P2 (s j)) (mem_range.mpr hk)).symm
  have hkey : ∀ x, ∀ k < m, Pp.eval (g x) * deriv σ (s k * g x)
      = -((Ψ k * scl A.P1 (s k)).eval (g x) * σ (s k * g x)
        + (Ψ k * scl A.P0 (s k)).eval (g x)) := by
    intro x k hk
    have h := A.hrel (s k * g x)
    rw [hPpΨ k hk]
    simp only [eval_mul, eval_scl]
    linear_combination (Ψ k).eval (g x) * h
  -- the relation multiplied by `Π`
  set e0 : ℝ → ℝ := fun x => c0 * Pp.eval (g x)
    + ∑ k ∈ range m, -((Ψ k * scl A.P0 (s k)).eval (g x) * v k x) with he0
  set e : ℕ → ℝ → ℝ := fun k x => c k * Pp.eval (g x)
    - (Ψ k * scl A.P1 (s k)).eval (g x) * v k x with he
  have hPpmem : (fun x => Pp.eval (g x) * 1) ∈ powSpace g V ((m + 1) * δ) :=
    eval_mul_mem_powSpace Pp (by omega) h1V
  have he0mem : e0 ∈ powSpace g V ((m + 1) * δ) := by
    have e' : e0 = c0 • (fun x => Pp.eval (g x) * 1)
        + ∑ k ∈ range m, -(fun x => (Ψ k * scl A.P0 (s k)).eval (g x) * v k x) := by
      funext x
      simp only [he0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply,
        Pi.neg_apply]
    rw [e']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hPpmem) (Submodule.sum_mem _ fun k hk =>
      Submodule.neg_mem _ (eval_mul_mem_powSpace _ (hΨ0deg k) (hv k (mem_range.mp hk))))
  have hemem : ∀ k < m, e k ∈ powSpace g V ((m + 1) * δ) := by
    intro k hk
    have e' : e k = c k • (fun x => Pp.eval (g x) * 1)
        - (fun x => (Ψ k * scl A.P1 (s k)).eval (g x) * v k x) := by
      funext x
      simp only [he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [e']
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hPpmem)
      (eval_mul_mem_powSpace _ (hΨ1deg k) (hv k hk))
  have hrel' : ∀ x ∈ Set.Icc (0 : ℝ) 1, e0 x + ∑ k ∈ range m, e k x * σ (s k * g x) = 0 := by
    intro x hx
    have h1 := hrel x hx
    have h2 : e0 x + ∑ k ∈ range m, e k x * σ (s k * g x)
        = Pp.eval (g x) * (c0 + ∑ k ∈ range m,
            (c k * σ (s k * g x) + v k x * deriv σ (s k * g x))) := by
      simp only [he0, he]
      rw [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k hk => ?_
        have := hkey x k (mem_range.mp hk)
        linear_combination (-(v k x)) * this
    rw [h2, h1, mul_zero]
  obtain ⟨he0z, hez⟩ := hLI e0 e he0mem hemem hrel'
  -- `v_k = ω_k + μ_k g` on `S`
  have hdec : ∀ k, ∃ (ω μ : ℝ → ℝ), ω ∈ F ∧ μ ∈ F ∧
      (k < m → ∀ x ∈ S, v k x = ω x + μ x * g x) := by
    intro k
    by_cases hk : k < m
    · obtain ⟨ω, hω, μ, hμ, h⟩ := hVF (hv k hk)
      exact ⟨ω, μ, hω, hμ, fun _ => h⟩
    · exact ⟨0, 0, F.zero_mem, F.zero_mem, fun h => absurd h hk⟩
  choose ω μ hωF hμF hvk using hdec
  refine ⟨he0z, ω, μ, fun k hk => ?_⟩
  have hpx0 := poly_zero_of_PGS hPG
    (fun x => C (c k) * Pp - (C (ω k x) * (Ψ k * scl A.P1 (s k))
      + C (μ k x) * (X * (Ψ k * scl A.P1 (s k)))))
    (fun x => by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by omega)
      · refine natDegree_add_le_of_degree_le
          ((natDegree_C_mul_le _ _).trans ((hΨ1deg k).trans (by omega))) ?_
        refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have := hΨ1deg k
        have h2 : (X : ℝ[X]).natDegree ≤ 1 := natDegree_X_le
        omega)
    (fun d => by
      have e' : (fun x => (C (c k) * Pp - (C (ω k x) * (Ψ k * scl A.P1 (s k))
            + C (μ k x) * (X * (Ψ k * scl A.P1 (s k))))).coeff d)
          = (c k * Pp.coeff d) • (fun _ : ℝ => (1 : ℝ))
            - ((Ψ k * scl A.P1 (s k)).coeff d • ω k
              + (X * (Ψ k * scl A.P1 (s k))).coeff d • μ k) := by
        funext x
        simp only [coeff_sub, coeff_add, coeff_C_mul, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, mul_one]
        ring
      rw [e']
      exact F.sub_mem (F.smul_mem _ h1F)
        (F.add_mem (F.smul_mem _ (hωF k)) (F.smul_mem _ (hμF k))))
    (fun x hx => by
      have h1 := hez k hk x (hSI hx)
      simp only [he] at h1
      rw [hvk k hk x hx] at h1
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
      simp only [eval_mul] at h1
      linear_combination h1)
  intro x hx
  refine ⟨hvk k hk x hx, ?_⟩
  have h := hpx0 x hx
  rw [hPpΨ k hk] at h
  apply mul_right_cancel₀ (hΨne k)
  linear_combination h

/-- **Separation for one layer** (equation (3) of `an-dilation` with `s_i = 0`), when `R` is
not affine: `c_0 + ∑_k (c_k σ(s_k g) + v_k σ'(s_k g)) = 0` with `v_k ∈ V` forces `c_0 = 0`,
`c_k = 0`, `v_k = 0`. -/
theorem sep_rel {σ : ℝ → ℝ} (A : RatRelData σ) {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)}
    (hVAn : V ≤ An (Set.Icc (0 : ℝ) 1)) (h1V : (fun _ : ℝ => (1 : ℝ)) ∈ V) {m : ℕ}
    {s : ℕ → ℝ} (hs0 : ∀ k, s k ≠ 0) {δ : ℕ} (h0δ : A.P0.natDegree ≤ δ)
    (h1δ : A.P1.natDegree ≤ δ) (h2δ : A.P2.natDegree ≤ δ)
    (hLI : LI1 σ g (powSpace g V ((m + 1) * δ)) m s) (hInv : Inv2 g V ((m + 1) * δ + 1)) :
    Sep σ g V m s := by
  refine ⟨hs0, fun c0 c v hv hrel => ?_⟩
  obtain ⟨F, S, hdet, h1F, hVF, hPG⟩ := hInv
  obtain ⟨x0, hx0⟩ := hdet.nonempty
  have hSI := hdet.1
  obtain ⟨he0z, ω, μ, hkey⟩ :=
    sep_core A.toRelCore h1V hs0 h0δ h1δ h2δ hLI hSI h1F hVF hPG hv hrel
  have hk_all : ∀ k < m, c k = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = 0 := by
    intro k hk
    have hid := fun x hx => (hkey k hk x hx).2
    have hvk := fun x hx => (hkey k hk x hx).1
    have hck : c k = 0 := by
      by_contra hc
      have h2 := scl_affine (hs0 k) (hid x0 hx0)
      refine A.hna (μ k x0 / s k / c k) (ω k x0 / c k) ?_
      have h3 : A.P2 = C (c k)⁻¹ * (C (c k) * A.P2) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have ea : C (μ k x0 / s k / c k) = C (μ k x0 / s k) * C (c k)⁻¹ := by
        rw [← C_mul, div_eq_mul_inv (μ k x0 / s k)]
      have eb : C (ω k x0 / c k) = C (ω k x0) * C (c k)⁻¹ := by
        rw [← C_mul, div_eq_mul_inv]
      rw [h3, h2, ea, eb]
      ring
    have hid0 : ∀ x ∈ S, (C (ω k x) + C (μ k x) * X : ℝ[X]) = 0 := by
      intro x hx
      have h := hid x hx
      rw [hck, C_0, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (scl_ne_zero A.hP1 (hs0 k))
    refine ⟨hck, hdet.2 (v k) (hVAn (hv k hk)) fun x hx => ?_⟩
    have h := hid0 x hx
    have hω0 : ω k x = 0 := by
      have := congrArg (fun p : ℝ[X] => p.coeff 0) h
      simpa using this
    have hμ0 : μ k x = 0 := by
      have := congrArg (fun p : ℝ[X] => p.coeff 1) h
      simpa using this
    rw [hvk x hx, hω0, hμ0]
    ring
  have hvz : ∀ k < m, ∀ x ∈ Set.Icc (0 : ℝ) 1, v k x = 0 := fun k hk => (hk_all k hk).2
  refine ⟨?_, fun k hk => (hk_all k hk).1, hvz⟩
  have hmδ : (range m).card * δ ≤ (m + 1) * δ + 1 := by
    rw [Finset.card_range]
    have : (m + 1) * δ = m * δ + δ := by ring
    omega
  have hp := const_poly_zero_of_PGS hPG h1F ⟨x0, hx0⟩
    (C c0 * ∏ k ∈ range m, scl A.P2 (s k))
    ((natDegree_C_mul_le _ _).trans ((natDegree_prod_scl_le _ _ _ h2δ).trans hmδ))
    (fun x hx => by
      have h1 := he0z x (hSI hx)
      rw [Finset.sum_eq_zero (fun k hk => by
        rw [hvz k (mem_range.mp hk) x (hSI hx), mul_zero, neg_zero]), add_zero] at h1
      rw [eval_mul, eval_C]
      exact h1)
  exact C_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun j _ => scl_ne_zero A.hP2 (hs0 j)))

/-! ### The next layer -/

/-- The pair of the next layer has the property `Inv2`, if the last scale is chosen by the
dilation test for the powers of `σ`. -/
theorem inv_next2 {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RelCore σ)
    {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)} (hg : g ∈ An (Set.Icc (0 : ℝ) 1))
    (hVAn : V ≤ An (Set.Icc (0 : ℝ) 1)) (h1V : (fun _ : ℝ => (1 : ℝ)) ∈ V) {m : ℕ}
    {s : ℕ → ℝ} {t : ℝ} {δ : ℕ} (h0δ : A.P0.natDegree ≤ δ) (h1δ : A.P1.natDegree ≤ δ)
    (h2δ : A.P2.natDegree ≤ δ) {N : ℕ}
    (hne : ∃ x ∈ Set.Icc (0 : ℝ) 1, A.P2.eval (t * g x) ≠ 0)
    (hlast : LastOK σ g (powSpace (fun x => ∑ k ∈ range m, σ (s k * g x))
      (powSpace g (layerSpace σ g V s m
        ⊔ V.map (LinearMap.mulLeft ℝ (fun x => ∑ k ∈ range m, σ (s k * g x)))) δ) N) N t) :
    Inv2 (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).1
      (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).2 N := by
  have hgn : ∀ x, (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).1 x
      = (∑ k ∈ range m, σ (s k * g x)) + σ (t * g x) := by
    intro x
    simp only [nextLT]
    rw [sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≠ m := (mem_range.mp hk).ne
      simp [this]
    · simp
  set gn := (nextLT σ (g, V) (fun k => if k = m then t else s k) (m + 1)).1 with hgndef
  set r : ℝ → ℝ := fun x => ∑ k ∈ range m, σ (s k * g x) with hr
  set W := layerSpace σ g V s m with hW
  set W2 := W ⊔ V.map (LinearMap.mulLeft ℝ r) with hW2
  set F0 := powSpace g W2 δ with hF0
  set At : ℝ → ℝ := fun x => A.P2.eval (t * g x) with hAt
  set S' : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ At x ≠ 0} with hS'
  set Fn := quotSpace F0 At S' with hFn
  have hVW : V ≤ W := le_layerSpace σ g V s m
  have hrW : r ∈ W := by
    have e : r = ∑ k ∈ range m, fun x => σ (s k * g x) := by
      funext x
      simp [hr]
    rw [e]
    exact Submodule.sum_mem _ fun k hk => comp_mem_layerSpace σ g V s (mem_range.mp hk)
  have hWAn : W ≤ An (Set.Icc (0 : ℝ) 1) := layerSpace_le_An hσ hg hVAn s m
  have hrAn : r ∈ An (Set.Icc (0 : ℝ) 1) := hWAn hrW
  have hW2An : W2 ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le hWAn ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (mem_An.mp hrAn).mul (hVAn hv)
  have hF0An : F0 ≤ An (Set.Icc (0 : ℝ) 1) := powSpace_le_An hg hW2An δ
  have hσtAn : (fun x => σ (t * g x)) ∈ An (Set.Icc (0 : ℝ) 1) := comp_mem_An hσ hg t
  have hAtAn : At ∈ An (Set.Icc (0 : ℝ) 1) := by
    have h1 : (fun x => (scl A.P2 t).eval (g x) * (1 : ℝ)) ∈ powSpace g V δ :=
      eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans h2δ) h1V
    have e : At = fun x => (scl A.P2 t).eval (g x) * (1 : ℝ) := by
      funext x
      simp [hAt, eval_scl]
    rw [e]
    exact powSpace_le_An hg hVAn δ h1
  have hdet : Det S' := det_ne hAtAn hne
  have hW2Fn : W2 ≤ Fn := by
    intro w hw
    refine ⟨fun x => (scl A.P2 t).eval (g x) * w x,
      eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans h2δ) hw, fun x _ => ?_⟩
    simp [hAt, eval_scl]
  have hWFn : W ≤ Fn := le_sup_left.trans hW2Fn
  have h1Fn : (fun _ : ℝ => (1 : ℝ)) ∈ Fn := hWFn (hVW h1V)
  refine ⟨Fn, S', hdet, h1Fn, ?_, ?_⟩
  · show layerSpace σ g V (fun k => if k = m then t else s k) (m + 1) ≤ _
    unfold layerSpace
    refine sup_le (fun v hv => mem_affSpace_of_mem (hWFn (hVW hv)))
      (iSup_le fun k => sup_le ?_ ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      by_cases hk : (k : ℕ) = m
      · refine ⟨-r, Fn.neg_mem (hWFn hrW), fun _ => 1, h1Fn, fun x hx => ?_⟩
        simp only [hk, if_true, Pi.neg_apply, hgn x, hr]
        ring
      · have hk' : (k : ℕ) < m := by
          have := k.2
          omega
        have e : (fun x => σ ((fun k => if k = m then t else s k) (k : ℕ) * g x))
            = fun x => σ (s k * g x) := by
          funext x
          simp [hk]
        rw [e]
        exact mem_affSpace_of_mem (hWFn (comp_mem_layerSpace σ g V s hk'))
    · rintro _ ⟨v, hv, rfl⟩
      by_cases hk : (k : ℕ) = m
      · refine ⟨fun x => -(A.P0.eval (t * g x) * v x) / At x
            - (-(A.P1.eval (t * g x) * v x) / At x) * r x,
          ⟨fun x => -((scl A.P0 t).eval (g x) * v x)
            + (scl A.P1 t).eval (g x) * (r x * v x), ?_, ?_⟩,
          fun x => -(A.P1.eval (t * g x) * v x) / At x,
          ⟨fun x => -((scl A.P1 t).eval (g x) * v x), ?_, ?_⟩, ?_⟩
        · exact F0.add_mem
            (F0.neg_mem (eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans h0δ)
              (le_sup_left (a := W) (hVW hv))))
            (eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans h1δ)
              (le_sup_right (a := W) ⟨v, hv, rfl⟩))
        · intro x hx
          have hA : At x ≠ 0 := hx.2
          simp only [eval_scl]
          field_simp
          ring
        · exact F0.neg_mem (eval_mul_mem_powSpace _ ((natDegree_scl_le _ _).trans h1δ)
            (le_sup_left (a := W) (hVW hv)))
        · intro x hx
          have hA : At x ≠ 0 := hx.2
          simp only [eval_scl]
          field_simp
        · intro x hx
          have hA : At x ≠ 0 := hx.2
          have h := A.hrel (t * g x)
          have hd : deriv σ (t * g x)
              = -(A.P1.eval (t * g x) * σ (t * g x) + A.P0.eval (t * g x)) / At x := by
            rw [eq_div_iff hA]
            simp only [hAt]
            linear_combination h
          simp only [LinearMap.mulLeft_apply, Pi.mul_apply, hk, if_true, hgn x]
          rw [hd]
          simp only [hr]
          field_simp
          ring
      · have hk' : (k : ℕ) < m := by
          have := k.2
          omega
        have e : LinearMap.mulLeft ℝ
            (fun x => deriv σ ((fun k => if k = m then t else s k) (k : ℕ) * g x)) v
            = fun x => deriv σ (s k * g x) * v x := by
          funext x
          simp [hk]
        rw [e]
        exact mem_affSpace_of_mem (hWFn (mul_mem_layerSpace σ g V s hk' hv))
  · intro w hw hrel d hd x hx
    choose φ hφ hφeq using hw
    set px : ℝ → ℝ[X] := fun x => ∑ d ∈ range (N + 1), C (φ d x) * (X + C (r x)) ^ d with hpx
    set cf : ℕ → ℝ → ℝ := fun i x =>
      ∑ d ∈ range (N + 1), φ d x * (r x ^ (d - i) * (d.choose i : ℝ)) with hcf
    have hcoeff : ∀ i x, (px x).coeff i = cf i x := by
      intro i x
      simp only [hpx, hcf, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
    have hcfF : ∀ i, cf i ∈ powSpace r F0 N := by
      intro i
      have e : cf i
          = ∑ d ∈ range (N + 1), (d.choose i : ℝ) • (fun x => r x ^ (d - i) * φ d x) := by
        funext x
        simp only [hcf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [e]
      exact Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _
        (pow_mul_mem_powSpace (by have := mem_range.mp hd; omega) (hφ d))
    have hcfAn : ∀ i, cf i ∈ An (Set.Icc (0 : ℝ) 1) := fun i =>
      powSpace_le_An hrAn hF0An N (hcfF i)
    have hpxdeg : ∀ x, (px x).natDegree ≤ N := by
      intro x
      refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      rw [natDegree_X_add_C, mul_one]
      have := mem_range.mp hd
      omega
    have hpxeval : ∀ x ∈ S', (px x).eval (σ (t * g x)) = 0 := by
      intro x hx
      have h1 := hrel x hx
      simp only [hpx, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
      have h2 : ∑ d ∈ range (N + 1), φ d x * (σ (t * g x) + r x) ^ d
          = At x * ∑ d ∈ range (N + 1), w d x * gn x ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hgn x, ← hφeq d x hx]
        simp only [hr]
        ring
      rw [h2, h1, mul_zero]
    have husum : ∀ x, ∑ i : Fin (N + 1), cf i x * σ (t * g x) ^ (i : ℕ)
        = (px x).eval (σ (t * g x)) := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hpxdeg x)),
        Fin.sum_univ_eq_sum_range (fun i => cf i x * σ (t * g x) ^ i) (N + 1)]
      exact Finset.sum_congr rfl fun i _ => by rw [hcoeff]
    have huAn : (fun x => ∑ i : Fin (N + 1), cf i x * σ (t * g x) ^ (i : ℕ))
        ∈ An (Set.Icc (0 : ℝ) 1) := by
      have e : (fun x => ∑ i : Fin (N + 1), cf i x * σ (t * g x) ^ (i : ℕ))
          = ∑ i : Fin (N + 1), (fun x => cf i x * σ (t * g x) ^ (i : ℕ)) := by
        funext x
        simp
      rw [e]
      exact Submodule.sum_mem _ fun i _ =>
        (mem_An.mp (hcfAn i)).mul ((mem_An.mp hσtAn).pow _)
    have hu0 := hdet.2 _ huAn (fun x hx => by rw [husum x, hpxeval x hx])
    have hall := hlast (fun i => cf i) (fun i => hcfF i) hu0
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := hx.1
    have hpx0 : px x = 0 := by
      ext i
      rw [coeff_zero]
      rcases Nat.lt_or_ge N i with hlt | hge
      · exact coeff_eq_zero_of_natDegree_lt ((hpxdeg x).trans_lt hlt)
      · rw [hcoeff]
        exact hall ⟨i, by omega⟩ x hxI
    have h2 : (∑ d' ∈ range (N + 1), C (φ d' x) * X ^ d' : ℝ[X]) = 0 :=
      Polynomial.funext fun z => by
        have h3 := congrArg (eval (z - r x)) hpx0
        simpa [hpx, eval_finsetSum] using h3
    have h3 := congrArg (fun p : ℝ[X] => p.coeff d) h2
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, mem_range] at h3
    have hd' : d < N + 1 := by omega
    rw [if_pos hd'] at h3
    have h4 := hφeq d x hx
    rw [h3] at h4
    exact (mul_eq_zero.mp h4).resolve_left hx.2

/-- **One layer** for the relation `P₂ σ' + P₁ σ + P₀ = 0`: nonzero scales with `1, σ(s_k g)`
independent, with a further property `Pr` which holds for all small values of each new scale,
and which pass the property `Inv2` to the next layer. -/
theorem core_step {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RelCore σ) {δ : ℕ}
    (h0δ : A.P0.natDegree ≤ δ) (h1δ : A.P1.natDegree ≤ δ) (h2δ : A.P2.natDegree ≤ δ)
    {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)} (hG : Good g V) {m : ℕ} (hm : 0 < m) (N : ℕ)
    (hInv : Inv2 g V ((m + 1) * δ + 1)) (Pr : ℕ → (ℕ → ℝ) → Prop)
    (hPr0 : Pr 0 (fun _ => 1))
    (hPrs : ∀ (m : ℕ) (s : ℕ → ℝ), (∀ k, s k ≠ 0) → Pr m s →
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), Pr (m + 1) (fun k => if k = m then t else s k)) :
    ∃ t : ℕ → ℝ, (∀ k, t k ≠ 0) ∧ LI1 σ g (powSpace g V ((m + 1) * δ)) m t ∧ Pr m t ∧
      Inv2 (nextLT σ (g, V) t m).1 (nextLT σ (g, V) t m).2 N := by
  obtain ⟨hg, hgc, hfin, hVAn, h1V⟩ := hG
  have := hfin
  obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
  have hE : powSpace g V ((m0 + 1 + 1) * δ) ≤ An (Set.Icc (0 : ℝ) 1) :=
    powSpace_le_An hg hVAn _
  obtain ⟨s, hs0, hLI, hPr⟩ := exists_li hσ (A.htr 1) hg hgc _ hE Pr hPr0 hPrs m0
  have h1 := li_step hσ (A.htr 1) hg hgc _ hE hLI
  have hrAn : (fun x => ∑ k ∈ range m0, σ (s k * g x)) ∈ An (Set.Icc (0 : ℝ) 1) := by
    have e : (fun x => ∑ k ∈ range m0, σ (s k * g x))
        = ∑ k ∈ range m0, fun x => σ (s k * g x) := by
      funext x
      simp
    rw [e]
    exact Submodule.sum_mem _ fun k _ => comp_mem_An hσ hg _
  have hW2An : layerSpace σ g V s m0
      ⊔ V.map (LinearMap.mulLeft ℝ (fun x => ∑ k ∈ range m0, σ (s k * g x)))
      ≤ An (Set.Icc (0 : ℝ) 1) := by
    refine sup_le (layerSpace_le_An hσ hg hVAn s m0) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (mem_An.mp hrAn).mul (hVAn hv)
  have hFt : powSpace (fun x => ∑ k ∈ range m0, σ (s k * g x))
      (powSpace g (layerSpace σ g V s m0
        ⊔ V.map (LinearMap.mulLeft ℝ (fun x => ∑ k ∈ range m0, σ (s k * g x)))) δ) N
      ≤ An (Set.Icc (0 : ℝ) 1) :=
    powSpace_le_An hrAn (powSpace_le_An hg hW2An δ) N
  have h2 := dilation_sub (q := N + 1) (f := fun i z => σ z ^ (i : ℕ)) zero_lt_one
    (pow_htr hσ N) (A.htr N) hg hgc _ hFt
  obtain ⟨t, ⟨⟨htLI, ht2⟩, htPr⟩, ht0⟩ :=
    (((h1.and h2).and (hPrs m0 s hs0 hPr)).and eventually_mem_nhdsWithin).exists
  have ht0' : t ≠ 0 := ht0
  have hs0' : ∀ k, (fun k => if k = m0 then t else s k) k ≠ 0 := by
    intro k
    show (if k = m0 then t else s k) ≠ 0
    split_ifs
    · exact ht0'
    · exact hs0 k
  have hne : ∃ x ∈ Set.Icc (0 : ℝ) 1, A.P2.eval (t * g x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨F, S, hdet, h1F, -, hPG⟩ := hInv
    have hp := const_poly_zero_of_PGS hPG h1F hdet.nonempty (scl A.P2 t)
      ((natDegree_scl_le _ _).trans (h2δ.trans (by
        have : (m0 + 1 + 1) * δ = (m0 + 1) * δ + δ := by ring
        omega)))
      (fun x hx => by rw [eval_scl]; exact hcon x (hdet.1 hx))
    exact scl_ne_zero A.hP2 ht0' hp
  exact ⟨_, hs0', htLI, htPr, inv_next2 hσ A hg hVAn h1V h0δ h1δ h2δ hne ht2⟩

/-- **One layer** when `R` is not affine: scales which separate the neurons and pass the
property `Inv2` to the next layer. -/
theorem rel_step {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatRelData σ) {δ : ℕ}
    (h0δ : A.P0.natDegree ≤ δ) (h1δ : A.P1.natDegree ≤ δ) (h2δ : A.P2.natDegree ≤ δ)
    {g : ℝ → ℝ} {V : Submodule ℝ (ℝ → ℝ)} (hG : Good g V) {m : ℕ} (hm : 0 < m) (N : ℕ)
    (hInv : Inv2 g V ((m + 1) * δ + 1)) :
    ∃ t : ℕ → ℝ, Sep σ g V m t ∧ Inv2 (nextLT σ (g, V) t m).1 (nextLT σ (g, V) t m).2 N := by
  obtain ⟨t, ht0, hLI, -, hInv'⟩ := core_step hσ A.toRelCore h0δ h1δ h2δ hG hm N hInv
    (fun _ _ => True) trivial (fun _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨t, sep_rel A hG.2.2.2.1 hG.2.2.2.2 ht0 h0δ h1δ h2δ hLI hInv, hInv'⟩

theorem inv2_zero (N : ℕ) :
    Inv2 (fun x : ℝ => x) (Submodule.span ℝ {fun _ : ℝ => (1 : ℝ), fun x : ℝ => x}) N := by
  refine ⟨Submodule.span ℝ {fun _ : ℝ => (1 : ℝ)}, Set.Icc (0 : ℝ) 1, det_Icc,
    Submodule.subset_span rfl, ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro v (rfl | rfl)
    · exact mem_affSpace_of_mem (Submodule.subset_span rfl)
    · exact ⟨0, Submodule.zero_mem _, fun _ => 1, Submodule.subset_span rfl, fun x _ => by simp⟩
  · intro w hw hrel d hd x hx
    have hc : ∀ d, ∃ c : ℝ, w d = fun _ => c := fun d => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hw d)
      refine ⟨c, ?_⟩
      rw [← hc]
      funext y
      simp
    choose c hc using hc
    have hp : (∑ d ∈ range (N + 1), C (c d) * X ^ d : ℝ[X]) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine (Set.Icc_infinite (zero_lt_one (α := ℝ))).mono fun y hy => ?_
      have h1 := hrel y hy
      simp only [Set.mem_setOf_eq, IsRoot.def, eval_finsetSum, eval_mul, eval_C, eval_pow,
        eval_X]
      rw [← h1]
      exact Finset.sum_congr rfl fun d _ => by rw [hc d]
    have h3 := congrArg (fun p : ℝ[X] => p.coeff d) hp
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, mem_range] at h3
    have hd' : d < N + 1 := by omega
    rw [if_pos hd'] at h3
    rw [hc d]
    exact h3

end Dilation

open _root_.ConservationLaws.Dilation in
/-- **Full Lie rank for a transcendental `σ` with `P₂ σ' + P₁ σ + P₀ = 0`, `P₁ ≠ 0`, when
`R = -P₂/P₁` is not affine** (Section `an-dilation` of `c2-analytic.tex`, equations (2), (3),
and the first sentence of Section `an-minimal`), for every architecture
`(1, d_1, …, d_{h-1}, d_h)` with scalar input, with biases (`wb = True`) or without
(`wb = False`). -/
theorem AnalyticStatement.fullRankScalar_of_ratRelData {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (A : RatRelData σ) (wb : Prop) :
    AnalyticStatement.FullRankScalar wb σ := by
  intro h d hh hd hd0 _
  obtain ⟨s, hS⟩ := exists_seq hσ (dn_pos hd)
    (fun n p => Inv2 p.1 p.2
      ((dn d (n + 1) + 1) * (max A.P0.natDegree (max A.P1.natDegree A.P2.natDegree)) + 1))
    (inv2_zero _)
    (fun n p hp hJ => rel_step hσ A (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      hp (dn_pos hd _) _ hJ)
  exact fullRank_of_sep hσ hd hd0 (by omega) hS

end ConservationLaws
