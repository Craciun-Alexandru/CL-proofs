/-
Part (B) of Theorem `app-thm:monomial`: networks with the activation `z^r`, without biases, with
a hidden layer of width one, by the argument of the paper.
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:bottleneck`, Lemma
`app-m-lem:factor` and the proof of Theorem `app-thm:monomial` (B).

Let `d = (d_0, …, d_h)` with `d_h = 1` and `d_q = 1` for some `1 ≤ q < h`. Write `ϑ` for the
weights `W_1, …, W_q` and `s` for `W_{q+1}, …, W_h`. The layers after `q` raise a scalar to
powers, so the output is `T(s) g_ϑ(x)^μ` with `μ = r^{h-q}`, where `g` is the output of the head
`(d_0, …, d_{q-1}, 1)` and `T` is a nonzero polynomial. This holds also at truncated power
series as inputs.

* `FeatSys.FactorForm`: activations of the form `c_k(s) g_x(ϑ)^μ`, up to a renaming of the
  parameters; `FeatSys.FactorForm.layer` (one more layer) and `FeatSys.FactorForm.readout_eq`
  (the output).
* `towerM_factorForm`: the layers `q, …, h - 1` of the network of case (M) have this form when
  `d_q = 1`.
* `exists_lieDim_coeffFam_towerM_le_factor`: by Lemma `app-m-lem:factor`, the rank of the
  coefficient fields of the network is at least that of the head.
* `layered.exists_le_lieRank_head_factor`: with case (M) of Proposition `app-m-prop:main` for
  the head, `K(θ) ≥ D_head - S_head` at some parameter.
* `layered.monomial_partB_factor`, `layered.monomial_count_factor`: Theorem `app-thm:monomial`
  (B), and the count `eq:excess`, with this lower bound.

The paper applies Lemma `app-m-lem:factor` to real inputs; here it is applied to the coefficient
fields at truncated power series, in which form case (M) of Proposition `app-m-prop:main` is
proved, and the result is carried to real inputs by `lieDim_coeffFam_le_lieRank`. The upper
bound `K(θ) ≤ D_head - S_head` is `layered.lieRank_add_card_hidden_head_le`, which counts the
private module formed by the layers after `q`; the paper's argument (the component in `s` of
every element of the Lie algebra is a multiple of `∇T`) is not formalized here. The case `q = 0`
is `layered.monomial_partB_zero`, and the case `q = h` of the count is part (A),
`layered.monomial_partA_unified`.
-/
import ConservationLaws.Unified.MainB
import ConservationLaws.Unified.Bridge
import ConservationLaws.Unified.Factor

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical

namespace Unified

open MvPolynomial Module

section lift

variable {σ τ : Type*}

theorem PS.lift_C (f : σ → τ) (a : MvPolynomial σ ℝ) :
    PS.lift f (Polynomial.C a) = Polynomial.C (rename f a) :=
  Polynomial.map_C _

theorem PS.lift_mul (f : σ → τ) (A B : PS σ) :
    PS.lift f (A * B) = PS.lift f A * PS.lift f B :=
  Polynomial.map_mul _

theorem PS.lift_pow (f : σ → τ) (A : PS σ) (n : ℕ) :
    PS.lift f (A ^ n) = PS.lift f A ^ n :=
  Polynomial.map_pow _ _

theorem PS.lift_sum {K : Type*} (s : Finset K) (f : σ → τ) (A : K → PS σ) :
    PS.lift f (∑ k ∈ s, A k) = ∑ k ∈ s, PS.lift f (A k) :=
  Polynomial.map_sum _ _ _

end lift

/-- The renaming `σ ⊕ (S ⊕ P) ≃ ι ⊕ P` obtained from `e : σ ⊕ S ≃ ι`. -/
def factorEquiv {σ S ι : Type*} (e : σ ⊕ S ≃ ι) (P : Type*) : σ ⊕ (S ⊕ P) ≃ ι ⊕ P :=
  (Equiv.sumAssoc σ S P).symm.trans (Equiv.sumCongr e (Equiv.refl P))

/-- **A linear layer on top of activations `c_k(s) g(ϑ)^μ`**: the result has the same form,
`c'(s') g(ϑ)^μ` with `c' = ∑_k v_{β k} c_k`. -/
theorem sum_var_mul_lift_factor {σ S ι P : Type*} {n : ℕ} (e : σ ⊕ S ≃ ι) (β : Fin n → P)
    (c : Fin n → MvPolynomial S ℝ) (G : PS σ) (μ : ℕ) :
    ∑ k, PS.var (Sum.inr (β k) : ι ⊕ P) *
        PS.lift Sum.inl (PS.lift e (Polynomial.C (rename Sum.inr (c k)) *
          PS.lift Sum.inl G ^ μ))
      = PS.lift (factorEquiv e P) (Polynomial.C (rename Sum.inr
          (∑ k, X (Sum.inr (β k)) * rename Sum.inl (c k))) * PS.lift Sum.inl G ^ μ) := by
  simp only [PS.lift_mul, PS.lift_pow, PS.lift_C, PS.lift_lift, PS.lift_sum, rename_rename, map_sum,
    map_mul, rename_X, PS.var, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]
  rfl

namespace FeatSys

variable {ι σ 𝒳 : Type*} [Fintype ι] {n : ℕ}

/-- **Activations of the form `c_k(s) g_x(ϑ)^μ`**: up to a renaming `e : σ ⊕ S ≃ ι` of the
parameters, the activation `k` of `𝔞` at the input `x` is `c_k(s) g_x(ϑ)^μ`, where `ϑ ∈ ℝ^σ`,
`s ∈ ℝ^S` and the polynomials `c_k` are positive at the point with all coordinates `1`. -/
structure FactorForm (𝔞 : FeatSys ι 𝒳 n) (g : 𝒳 → PS σ) (μ : ℕ) where
  /-- the index type of the parameters `s` -/
  S : Type
  [fintypeS : Fintype S]
  /-- the renaming of the parameters -/
  e : σ ⊕ S ≃ ι
  /-- the factors `c_k(s)` -/
  c : Fin n → MvPolynomial S ℝ
  pos : ∀ k, 0 < eval 1 (c k)
  eq : ∀ x k, 𝔞.a x k = PS.lift e (Polynomial.C (rename Sum.inr (c k)) * PS.lift Sum.inl (g x) ^ μ)

attribute [instance] FactorForm.fintypeS

theorem eval_one_linComb_pos {S P : Type*} {n : ℕ} (hn : 0 < n) (β : Fin n → P)
    (c : Fin n → MvPolynomial S ℝ) (hc : ∀ k, 0 < eval 1 (c k)) :
    0 < eval 1 (∑ k, X (Sum.inr (β k)) * rename (Sum.inl : S → S ⊕ P) (c k)) := by
  simp only [map_sum, map_mul, eval_X, eval_rename, Pi.one_apply, one_mul]
  exact Finset.sum_pos (fun k _ => hc k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- **One more homogeneous layer** keeps the form `c_k(s) g_x(ϑ)^μ`, with `μ` multiplied by
`r`. -/
noncomputable def FactorForm.layer {𝔞 : FeatSys ι 𝒳 n} {g : 𝒳 → PS σ} {μ : ℕ}
    (F : 𝔞.FactorForm g μ) (hn : 0 < n) (r m : ℕ) : (𝔞.layer r m).FactorForm g (μ * r) where
  S := F.S ⊕ Fin m × Fin n
  e := factorEquiv F.e (Fin m × Fin n)
  c i := (∑ k, X (Sum.inr (i, k)) * rename Sum.inl (F.c k)) ^ r
  pos i := by
    rw [map_pow]
    exact pow_pos (eval_one_linComb_pos hn (fun k => (i, k)) F.c F.pos) r
  eq x i := by
    show 𝔞.pre m x i ^ r = _
    rw [pre]
    simp only [F.eq x]
    rw [sum_var_mul_lift_factor F.e (fun k => (i, k)) F.c (g x) μ, ← PS.lift_pow, mul_pow,
      ← pow_mul, ← map_pow, ← map_pow]

/-- **The output on top of activations `c_k(s) g_x(ϑ)^μ`** is `T(s) g_x(ϑ)^μ` with a nonzero
polynomial `T`. -/
theorem FactorForm.readout_eq {𝔞 : FeatSys ι 𝒳 n} {g : 𝒳 → PS σ} {μ : ℕ}
    (F : 𝔞.FactorForm g μ) (x : 𝒳) :
    𝔞.readout x = PS.lift (factorEquiv F.e (Fin n)) (Polynomial.C (rename Sum.inr
      (∑ k, X (Sum.inr k) * rename Sum.inl (F.c k))) * PS.lift Sum.inl (g x) ^ μ) := by
  rw [readout]
  simp only [F.eq x]
  exact sum_var_mul_lift_factor F.e id F.c (g x) μ

/-- `Fin n ≃ Fin m × Fin n` for `m = 1`. -/
def widthOneEquiv {m : ℕ} (hm : m = 1) (n : ℕ) : Fin n ≃ Fin m × Fin n where
  toFun k := (⟨0, by omega⟩, k)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv p := Prod.ext (Fin.ext (by have := p.1.isLt; simp only; omega)) rfl

/-- **A homogeneous layer of width one** on top of `𝔞`: its activation is `g_x(ϑ)^r`, where
`g = 𝔞.readout` is the network with one linear output on top of `𝔞`. -/
noncomputable def FactorForm.widthOne (𝔞 : FeatSys ι 𝒳 n) (r : ℕ) {m : ℕ} (hm : m = 1) :
    (𝔞.layer r m).FactorForm 𝔞.readout r where
  S := Empty
  e := (Equiv.sumEmpty _ _).trans (Equiv.sumCongr (Equiv.refl ι) (widthOneEquiv hm n))
  c _ := 1
  pos _ := by simp
  eq x i := by
    show 𝔞.pre m x i ^ r = _
    rw [map_one, map_one, one_mul, PS.lift_pow, PS.lift_lift]
    congr 1
    rw [readout, PS.lift_sum, pre]
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; simp only; omega)
    subst hi
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PS.lift_mul, PS.lift_var, PS.lift_lift]
    rfl

end FeatSys


/-! ### The network of case (M) with a layer of width one -/

/-- The activations of the network of case (M) have nonzero constant coefficients. -/
theorem towerM_coeff_zero_ne_zero (D : ℕ → ℕ) (hpos : ∀ i, 0 < D i) (r : ℕ) :
    ∀ ℓ x k, ((towerM D r ℓ).a x k).coeff 0 ≠ 0
  | 0, x, k => inputSys.coeff_zero_ne_zero x k
  | ℓ + 1, x, k => FeatSys.coeff_zero_layer_ne_zero
      (fun x => ⟨⟨0, hpos ℓ⟩, towerM_coeff_zero_ne_zero D hpos r ℓ x _⟩) r _ x k

/-- **The layers after a layer of width one** (proof of Theorem `app-thm:monomial` (B)): if
`D (p + 1) = 1`, then the activations of the layer `p + 1 + j` of the network of case (M) are
`c_k(s) g_x(ϑ)^{r^{j+1}}`, where `g` is the network `(D 0, …, D p, 1)` with one linear output. -/
noncomputable def towerM_factorForm (D : ℕ → ℕ) (hpos : ∀ i, 0 < D i) (r p : ℕ)
    (h1 : D (p + 1) = 1) :
    ∀ j, (towerM D r (p + 1 + j)).FactorForm (towerM D r p).readout (r ^ (j + 1))
  | 0 => (pow_one r).symm ▸ FeatSys.FactorForm.widthOne (towerM D r p) r h1
  | j + 1 => (pow_succ r (j + 1)).symm ▸
      (towerM_factorForm D hpos r p h1 j).layer (hpos _) r (D (p + 1 + j + 1))

/-- **The reduction to the head by Lemma `app-m-lem:factor`** (proof of Theorem
`app-thm:monomial` (B), lower bound): if `D (p + 1) = 1` and `p + 1 ≤ L`, the rank of the
coefficient fields of the network `(D 0, …, D L, 1)` is at least that of the head
`(D 0, …, D p, 1)`. The output of the network is `T(s) g_x(ϑ)^μ`, where `g` is the output of the
head. -/
theorem exists_lieDim_coeffFam_towerM_le_factor (D : ℕ → ℕ) (hpos : ∀ i, 0 < D i) {r : ℕ}
    (hr : 1 ≤ r) (N : ℕ) {p L : ℕ} (hpL : p + 1 ≤ L) (h1 : D (p + 1) = 1)
    (ϑ : towerIdx D p ⊕ Fin (D p) → ℝ) :
    ∃ θ : towerIdx D L ⊕ Fin (D L) → ℝ,
      lieDim (coeffFam N (towerM D r p).readout) ϑ
        ≤ lieDim (coeffFam N (towerM D r L).readout) θ := by
  obtain ⟨j, rfl⟩ : ∃ j, L = p + 1 + j := ⟨L - (p + 1), by omega⟩
  set F := towerM_factorForm D hpos r p h1 j
  set T : MvPolynomial (F.S ⊕ Fin (D (p + 1 + j))) ℝ :=
    ∑ k, X (Sum.inr k) * rename Sum.inl (F.c k) with hTdef
  have hT : T ≠ 0 := by
    have hpos' : 0 < eval 1 T := FeatSys.eval_one_linComb_pos (hpos _) (fun k => k) F.c F.pos
    intro h
    rw [h, map_zero] at hpos'
    exact lt_irrefl _ hpos'
  have hnz : ∀ x, ((towerM D r p).readout x).coeff 0 ≠ 0 := fun x =>
    FeatSys.coeff_zero_readout_ne_zero ⟨⟨0, hpos p⟩, towerM_coeff_zero_ne_zero D hpos r p x _⟩
  obtain ⟨θ, hθ⟩ := exists_lieDim_coeffFam_le_factor N (towerM D r p).readout hT
    (Nat.one_le_pow (j + 1) r (by omega)) hnz ϑ
  refine ⟨θ ∘ (factorEquiv F.e (Fin (D (p + 1 + j)))).symm, ?_⟩
  have e1 : (towerM D r (p + 1 + j)).readout = fun x =>
      PS.lift (factorEquiv F.e (Fin (D (p + 1 + j))))
        (Polynomial.C (rename Sum.inr T) * PS.lift Sum.inl ((towerM D r p).readout x) ^
          r ^ (j + 1)) :=
    funext F.readout_eq
  rw [e1, lieDim_coeffFam_lift]
  convert hθ using 2
  funext i
  simp

/-- **The lower bound of Theorem `app-thm:monomial` (B) for the graph network**: if
`D (p + 1) = 1`, `p + 1 ≤ L`, `D (L + 1) = 1`, `D i ≥ 2` for `i < p`, then the network
`(D 0, …, D L, 1)` has a parameter with `K(θ) ≥ D_head - S_head`, where `D_head` and `S_head` are
the numbers of parameters and of hidden neurons of the head `(D 0, …, D p, 1)`. The rank of the
head is case (M) of Proposition `app-m-prop:main`; the passage to the network is Lemma
`app-m-lem:factor`. -/
theorem exists_le_lieRank_towerGraph_factor {r L p : ℕ} (hr : 2 ≤ r) (D : ℕ → ℕ)
    (hpos : ∀ i, 0 < D i) (h1 : D (L + 1) = 1) (hpL : p + 1 ≤ L) (hq : D (p + 1) = 1)
    (hd : ∀ i < p, 2 ≤ D i) :
    ∃ θ : (towerGraph D L).Param,
      Fintype.card (towerIdx D p) + D p
        ≤ ((towerGraph D L).family (fun z => z ^ r) ∅).lieRank θ
          + ∑ i ∈ Finset.range p, D (i + 1) := by
  obtain ⟨ϑ, hϑ⟩ := towerM_complete (d := D) hr le_rfl p hd (hpos p)
  obtain ⟨θ, hθ⟩ := exists_lieDim_coeffFam_towerM_le_factor D hpos (r := r) (by omega) r hpL hq ϑ
  refine ⟨paramEquiv h1 θ, ?_⟩
  have h2 := lieDim_coeffFam_le_lieRank (fun ℓ => hpos _) h1 r r θ
  have h3 := card_κ_add_card_τ_towerM D r p
  omega

end Unified

namespace layered

open Module

variable {h : ℕ}

/-- **The lower bound of Theorem `app-thm:monomial` (B)**, by Lemma `app-m-lem:factor`: for
`σ(z) = z^r`, `r ≥ 2`, without biases, `d_h = 1`, `d_q = 1` with `1 ≤ q < h` and
`d_0, …, d_{q-2} ≥ 2`, there is a parameter with `K(θ) ≥ D_head - S_head`, where `D_head` and
`S_head` are the numbers of parameters and of hidden neurons of the head `(d_0, …, d_q)`. -/
theorem exists_le_lieRank_head_factor {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ θ : (layered d False).Param,
      finrank ℝ (layered (headArch d q hqh) False).Param
        ≤ ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden := by
  obtain ⟨L, rfl⟩ : ∃ L, h = L + 1 := ⟨h - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  set D : ℕ → ℕ := fun i => if hi : i < L + 1 + 1 then d ⟨i, hi⟩ else 1 with hD
  have hDd : ∀ i (hi : i < L + 1 + 1), D i = d ⟨i, hi⟩ := fun i hi => by
    show (if hi : i < L + 1 + 1 then d ⟨i, hi⟩ else 1) = _
    rw [dite_eq_left_of_eq_true (eq_true hi)]
  have hDpos : ∀ i, 0 < D i := fun i => by
    show 0 < (if hi : i < L + 1 + 1 then d ⟨i, hi⟩ else 1)
    split_ifs
    · exact hpos _
    · exact one_pos
  have e : d = Unified.layerWidths D L := funext fun ℓ => (hDd ℓ ℓ.isLt).symm
  have eH : headArch d (p + 1) hqh = Unified.layerWidths D p :=
    funext fun ℓ => (hDd ℓ (by omega)).symm
  have h1 : D (L + 1) = 1 := by rw [hDd _ (by omega)]; exact hlast
  have hq : D (p + 1) = 1 := by rw [hDd _ (by omega)]; exact hdq
  have hd : ∀ i < p, 2 ≤ D i := fun i hi => by
    rw [hDd _ (by omega)]
    exact hmin _ (by show i + 1 < p + 1; omega)
  have key : ∀ (d' : Fin (L + 1 + 1) → ℕ) (e' : Fin (p + 1 + 1) → ℕ),
      d' = Unified.layerWidths D L → e' = Unified.layerWidths D p →
      ∃ θ : (layered d' False).Param,
        finrank ℝ (layered e' False).Param
          ≤ ((layered d' False).family (fun z => z ^ r) ∅).lieRank θ
            + Fintype.card (layered e' False).Hidden := by
    rintro _ _ rfl rfl
    obtain ⟨θ, hθ⟩ := Unified.exists_le_lieRank_towerGraph_factor hr D hDpos h1 (by omega) hq hd
    refine ⟨θ, ?_⟩
    rw [finrank_euclideanSpace, Unified.card_index_towerGraph hq, Fintype.card_sum,
      Fintype.card_fin, Unified.card_hidden_towerGraph (fun _ => hDpos _)]
    exact hθ
  exact key _ _ e eH

/-- **Theorem `app-thm:monomial` (B), with the head**: under the hypotheses of
`exists_le_lieRank_head_factor`, `K(θ) = D_head - S_head` outside the zero set of a real-analytic
function which is not identically zero. The lower bound is Lemma `app-m-lem:factor`; the upper
bound is `lieRank_add_card_hidden_head_le`. -/
theorem monomial_partB_head_factor {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered (headArch d q hqh) False).Hidden
          = finrank ℝ (layered (headArch d q hqh) False).Param := by
  have hσ : AnalyticOnNhd ℝ (fun z : ℝ => z ^ r) Set.univ := fun z _ => analyticAt_id.pow _
  obtain ⟨θ₀, hθ₀⟩ := exists_le_lieRank_head_factor hr d hpos hlast hq1 hqh hdq hmin
  obtain ⟨g, hg, hg0, hgK⟩ := (layered d False).exists_analytic_le_lieRank hσ θ₀
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle := lieRank_add_card_hidden_head_le (r := r) (by omega) d hpos hlast hq1 hqh hdq θ
  have := hgK θ hθ
  omega

/-- **Theorem `app-thm:monomial` (B)**, by the argument of the paper: for `σ(z) = z^r`, `r ≥ 2`,
without biases, `d_h = 1`, `d_q = 1` with `1 ≤ q < h` and `d_0, …, d_{q-2} ≥ 2`, the rank at a
generic parameter is `1 + ∑_{ℓ=1}^{q} d_ℓ (d_{ℓ-1} - 1)`. The count for the head
`(d_0, …, d_{q-1}, 1)` is case (M) of Proposition `app-m-prop:main`, and the passage from the
head to the network is Lemma `app-m-lem:factor`. -/
theorem monomial_partB_factor {r : ℕ} (hr : 2 ≤ r) (d : Fin (h + 1) → ℕ) (hpos : ∀ ℓ, 0 < d ℓ)
    (hlast : d (Fin.last h) = 1) {q : ℕ} (hq1 : 1 ≤ q) (hqh : q < h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := by
  obtain ⟨g, hg, hg0, hgK⟩ := monomial_partB_head_factor hr d hpos hlast hq1 hqh hdq hmin
  refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
  have h1 := hgK θ hθ
  rw [finrank_param, card_hidden (headArch_pos hpos q hqh),
    sum_mul_eq hq1 (headArch d q hqh) (headArch_pos hpos q hqh) hdq] at h1
  have h2 : (∑ ℓ : Fin q, headArch d q hqh ℓ.succ * (headArch d q hqh ℓ.castSucc - 1))
      = ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := rfl
  omega

/-- **Theorem `thm:monomial`, equation `eq:excess`**, in rank form, with Theorem
`app-thm:monomial` (B) by the argument of the paper: for `σ(z) = z^r`, `r ≥ 2`, without biases,
`d_h = 1`, `d_q = 1` with `0 ≤ q ≤ h` and `d_0, …, d_{q-2} ≥ 2`,
`K + S + ∑_{ℓ=q+1}^{h} d_ℓ (d_{ℓ-1} - 1) = D` at a generic parameter. -/
theorem monomial_count_factor {r : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) (d : Fin (h + 1) → ℕ)
    (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1) {q : ℕ} (hqh : q ≤ h)
    (hdq : d ⟨q, by omega⟩ = 1) (hmin : ∀ ℓ : Fin (h + 1), ℓ.val + 1 < q → 2 ≤ d ℓ) :
    ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
          + Fintype.card (layered d False).Hidden
          + ∑ ℓ : Fin h, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0)
          = finrank ℝ (layered d False).Param := by
  have hD := finrank_param d
  have hS := card_hidden (withBias := False) hpos
  have hid := sum_mul_eq hh d hpos hlast
  have hsp := sum_split d hqh
  by_cases hq : q = h
  · -- part (A)
    subst hq
    have hz : ∑ ℓ : Fin q, (if q ≤ ℓ.val then d ℓ.succ * (d ℓ.castSucc - 1) else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ _ => by
        have := ℓ.isLt
        split_ifs with hℓ
        · omega
        · rfl
    rw [hz]
    obtain ⟨g, hg, hg0, hgK⟩ := monomial_partA_unified hr hh d hpos hlast fun ℓ hℓ => hmin ℓ hℓ
    exact ⟨g, hg, hg0, fun θ hθ => by rw [add_zero]; exact hgK θ hθ⟩
  · have hK : ∃ g : (layered d False).Param → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
        ∀ θ, g θ ≠ 0 →
          ((layered d False).family (fun z => z ^ r) ∅).lieRank θ
            = 1 + ∑ ℓ : Fin q, d ⟨ℓ.val + 1, by omega⟩ * (d ⟨ℓ.val, by omega⟩ - 1) := by
      by_cases hq0 : q = 0
      · subst hq0
        have e : (⟨0, by omega⟩ : Fin (h + 1)) = 0 := Fin.ext (by simp)
        obtain ⟨g, hg, hg0, hgK⟩ := monomial_partB_zero (r := r) (by omega) hh d hpos
          (by rw [← e]; exact hdq) hlast
        exact ⟨g, hg, hg0, fun θ hθ => by rw [hgK θ hθ]; simp⟩
      · exact monomial_partB_factor hr d hpos hlast (by omega) (by omega) hdq hmin
    obtain ⟨g, hg, hg0, hgK⟩ := hK
    refine ⟨g, hg, hg0, fun θ hθ => ?_⟩
    have h1 := hgK θ hθ
    rw [hD, hS, hid, h1]
    omega

end layered

end ConservationLaws
