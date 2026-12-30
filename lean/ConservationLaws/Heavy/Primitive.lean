/-
Lemma AN (blueprint `polynomial-heavy` §3.2), the formal version of the paper's Lemma `an-primitive`,
formula (10), over an arbitrary constant field `k` of characteristic zero.

Let `ω` be a closed rational 1-form on `ℒ = k(B, D, y)` with `ω(X_s) = J(D+sB)·(sU + V)` for all
`s ∈ k`, where `X_s` are the fields of `anField` with multipliers `b_* ≠ 0`, `d_*`, and
`U, V ∈ k[B, D, y]^{d_2}` with `U` independent of `y`. Assume FAST(F). Expand along `B = εv`
(`anι`). Then (`an_primitive`):

* (i) no component of `ι(ω)` has negative powers of `ε`, and the constant coefficient of
  `ι(ω_B)` is `U(0, D)/b_*`;
* (ii) `d_* (∂_D U(0,D)) J(D; y) = b_* (∂_B V(0,D))ᵀ J(D; y)` (Jacobians with the output index
  first), an identity of polynomials.

The proof follows §3.2: the polynomial identity in `s` is mapped by `s ↦ t/ε` (`an_laurent`,
formula (AN.1)), the closedness and Euler relations (c1)–(c3) come from LAU-2, and the
no-pole step and the first formula use KILL on the slope block.
-/
import ConservationLaws.Heavy.PrimitiveData
import Mathlib.Algebra.CharZero.Infinite

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

open MvPolynomial Finset LaurentSeries AnVar
open HahnSeries (single single_mul_single coeff_single_mul_add C_mul_eq_smul)

noncomputable section

variable {ιZ ιY : Type*} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]
  {k : Type*} [Field k]

local notation "𝕃" => FractionRing (MvPolynomial (AnVar ιZ ιY) k)
local notation "ι₀" =>
  algebraMap (MvPolynomial (AnVar ιZ ιY) k) (FractionRing (MvPolynomial (AnVar ιZ ιY) k))

/-! ### The identity as a polynomial in `s` -/

/-- `G(D + sB; y)` as a polynomial in `s` over `ℒ`. -/
def mapS (G : MvPolynomial (ιZ ⊕ ιY) k) : Polynomial 𝕃 :=
  Polynomial.map ι₀ (shiftPoly ιZ ιY k G)

theorem eval_mapS (s : k) (G : MvPolynomial (ιZ ⊕ ιY) k) :
    (mapS G).eval (ι₀ (C s)) = ι₀ (shiftAt k s G) := by
  rw [mapS, Polynomial.eval_map, Polynomial.eval₂_hom, shiftPoly_eval]

/-- The identity `ω(X_s) - J(D+sB)·(sU + V)` as a polynomial in `s`. -/
def anPoly (F : MvPolynomial (ιZ ⊕ ιY) k) (bs ds : k) (U V : ιZ → MvPolynomial (AnVar ιZ ιY) k)
    (ω : AnVar ιZ ιY → 𝕃) : Polynomial 𝕃 :=
  ∑ m, Polynomial.C (ω (B m)) * (Polynomial.C (ι₀ (C bs)) * Polynomial.X * mapS (Jg F m)) +
    ∑ m, Polynomial.C (ω (D m)) * (Polynomial.C (ι₀ (C ds)) * mapS (Jg F m)) +
    ∑ l, Polynomial.C (ω (y l)) * mapS (Fy F l) -
    ∑ m, mapS (Jg F m) * (Polynomial.X * Polynomial.C (ι₀ (U m)) + Polynomial.C (ι₀ (V m)))

variable {F : MvPolynomial (ιZ ⊕ ιY) k} {bs ds : k} {U V : ιZ → MvPolynomial (AnVar ιZ ιY) k}
  {ω : AnVar ιZ ιY → FractionRing (MvPolynomial (AnVar ιZ ιY) k)}

theorem eval_anPoly (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s))
    (s : k) : (anPoly F bs ds U V ω).eval (ι₀ (C s)) = 0 := by
  have h := hid s
  simp only [dotProduct, sum_anVar, polyField, anField, anRhs, Sum.elim_inl, Sum.elim_inr,
    map_mul, map_sum, map_add] at h
  simp only [anPoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_mapS]
  rw [h, sub_self]

theorem anPoly_eq_zero [CharZero k]
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) :
    anPoly F bs ds U V ω = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  refine Set.infinite_of_injective_forall_mem (f := fun s : k => ι₀ (C s)) ?_
    fun s => eval_anPoly hid s
  exact (IsFractionRing.injective _ _).comp (C_injective _ _)

/-! ### Formula (AN.1): the substitution `s = t/ε` -/

theorem coeff_mul_C (f : LaurentSeries 𝕃) (a : 𝕃) (n : ℤ) :
    (f * HahnSeries.C a).coeff n = f.coeff n * a := by
  rw [mul_comm, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

theorem coeff_single_neg_one_mul (f : LaurentSeries 𝕃) (j : ℤ) :
    (single (-1) (1 : 𝕃) * f).coeff (j - 1) = f.coeff j := by
  rw [sub_eq_add_neg, coeff_single_mul_add, one_mul]

theorem anι_algebraMap_C (c : k) :
    anι ιZ ιY k (ι₀ (C c)) = HahnSeries.C (algebraMap k 𝕃 c) := by
  rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply, slopeLaurent_algebraMap_C]

/-- **Formula (AN.1)**, coefficient of `ε^{j-1}`:
`b_* t J(D+tv)·a_j + d_* J(D+tv)·b_{j-1} + ∇_yF(D+tv)·c_{j-1} = J(D+tv)·(t U_j + V_{j-1})`. -/
theorem an_laurent [CharZero k]
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) (t : k) (j : ℤ) :
    ∑ m, algebraMap k 𝕃 bs * algebraMap k 𝕃 t * ι₀ (shiftAt k t (Jg F m)) *
        (anι ιZ ιY k (ω (B m))).coeff j +
      ∑ m, algebraMap k 𝕃 ds * ι₀ (shiftAt k t (Jg F m)) *
        (anι ιZ ιY k (ω (D m))).coeff (j - 1) +
      ∑ l, ι₀ (shiftAt k t (Fy F l)) * (anι ιZ ιY k (ω (y l))).coeff (j - 1) =
    ∑ m, ι₀ (shiftAt k t (Jg F m)) * (algebraMap k 𝕃 t * (anι ιZ ιY k (ι₀ (U m))).coeff j +
      (anι ιZ ιY k (ι₀ (V m))).coeff (j - 1)) := by
  set x : LaurentSeries 𝕃 := HahnSeries.C (algebraMap k 𝕃 t) * single (-1) 1 with hx
  have h := congrArg (fun p => (Polynomial.eval₂ (anι ιZ ιY k) x p).coeff (j - 1))
    (anPoly_eq_zero hid)
  simp only [anPoly, mapS, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_zero] at h
  simp only [hx, eval₂_shiftPoly, anι_algebraMap_C] at h
  have c1 : ∀ (f : LaurentSeries 𝕃) (a J : 𝕃), (f * (HahnSeries.C a *
      (HahnSeries.C (algebraMap k 𝕃 t) * single (-1) 1) * HahnSeries.C J)).coeff (j - 1) =
      a * algebraMap k 𝕃 t * J * f.coeff j := by
    intro f a J
    have : f * (HahnSeries.C a * (HahnSeries.C (algebraMap k 𝕃 t) * single (-1) 1) *
        HahnSeries.C J) = HahnSeries.C (a * algebraMap k 𝕃 t * J) * (single (-1) 1 * f) := by
      simp only [map_mul]; ring
    rw [this, C_mul_eq_smul, HahnSeries.coeff_smul, coeff_single_neg_one_mul, smul_eq_mul]
  have c2 : ∀ (f : LaurentSeries 𝕃) (a J : 𝕃) (n : ℤ),
      (f * (HahnSeries.C a * HahnSeries.C J)).coeff n = a * J * f.coeff n := by
    intro f a J n
    rw [← map_mul, mul_comm, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have c3 : ∀ (f : LaurentSeries 𝕃) (J : 𝕃) (n : ℤ),
      (f * HahnSeries.C J).coeff n = J * f.coeff n := by
    intro f J n
    rw [mul_comm, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have c4 : ∀ (f g : LaurentSeries 𝕃) (J : 𝕃), (HahnSeries.C J *
      (HahnSeries.C (algebraMap k 𝕃 t) * single (-1) 1 * f + g)).coeff (j - 1) =
      J * (algebraMap k 𝕃 t * f.coeff j + g.coeff (j - 1)) := by
    intro f g J
    have : HahnSeries.C J * (HahnSeries.C (algebraMap k 𝕃 t) * single (-1) 1 * f + g) =
        HahnSeries.C (J * algebraMap k 𝕃 t) * (single (-1) 1 * f) + HahnSeries.C J * g := by
      simp only [map_mul]; ring
    rw [this, HahnSeries.coeff_add, C_mul_eq_smul, HahnSeries.coeff_smul,
      coeff_single_neg_one_mul, C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    ring
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum, c1, c2, c3, c4,
    HahnSeries.coeff_zero] at h
  exact sub_eq_zero.1 h

/-! ### The relations (c1)–(c3) from LAU-2 -/

/-- (c1): each `a_j` is a closed form in `v`. -/
theorem an_c1 (hω : IsClosedForm ω) (j : ℤ) (m n : ιZ) :
    fracPderiv k (B m) ((anι ιZ ιY k (ω (B n))).coeff j) =
      fracPderiv k (B n) ((anι ιZ ιY k (ω (B m))).coeff j) := by
  have h := congrArg (fun R => (anι ιZ ιY k R).coeff (j - 1)) (hω (B m) (B n))
  rwa [coeff_slopeLaurent_fracPderiv_of_scaled (s := IsB) (show IsB (B m : AnVar ιZ ιY) from rfl),
    coeff_slopeLaurent_fracPderiv_of_scaled (s := IsB) (show IsB (B n : AnVar ιZ ιY) from rfl),
    sub_add_cancel] at h

/-- (c2): `∂_{v_m} b_{j+1} = ∂_D a_{j,m}` and `∂_{v_m} c_{j+1} = ∂_y a_{j,m}`. -/
theorem an_c2 (hω : IsClosedForm ω) (j : ℤ) (m : ιZ) {v : AnVar ιZ ιY} (hv : ¬ IsB v) :
    fracPderiv k (B m) ((anι ιZ ιY k (ω v)).coeff (j + 1)) =
      fracPderiv k v ((anι ιZ ιY k (ω (B m))).coeff j) := by
  have h := congrArg (fun R => (anι ιZ ιY k R).coeff j) (hω (B m) v)
  rwa [coeff_slopeLaurent_fracPderiv_of_scaled (s := IsB) (show IsB (B m : AnVar ιZ ιY) from rfl),
    coeff_slopeLaurent_fracPderiv_of_not_scaled (s := IsB) hv] at h

/-- (c3), Euler: `Σ_m v_m ∂_{v_m} R_j = j R_j`. -/
theorem an_euler (R : 𝕃) (j : ℤ) :
    ∑ m, ι₀ (X (B m)) * fracPderiv k (B m) ((anι ιZ ιY k R).coeff j) =
      j • (anι ιZ ιY k R).coeff j := by
  rw [← slopeLaurent_coeff_euler (s := IsB) R j, sum_filter_isB]

theorem an_coeff_eq_zero_of_pderiv [CharZero k] (R : 𝕃) {j : ℤ} (hj : j ≠ 0)
    (h : ∀ m, fracPderiv k (B m) ((anι ιZ ιY k R).coeff j) = 0) :
    (anι ιZ ιY k R).coeff j = 0 := by
  have e := an_euler R j
  simp only [h, mul_zero, sum_const_zero] at e
  rw [eq_comm, zsmul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left (by exact_mod_cast hj)

/-! ### KILL on the slope block -/

/-- A closed form in `v` killing all fast fields `P_t` vanishes (FAST + KILL). -/
theorem an_kill (hfast : Fast F) (a : ιZ → 𝕃)
    (hclosed : ∀ m n, fracPderiv k (B m) (a n) = fracPderiv k (B n) (a m))
    (h : ∀ t : k, ∑ m, algebraMap k 𝕃 t * ι₀ (shiftAt k t (Jg F m)) * a m = 0) : a = 0 := by
  funext b
  set ω' : AnVar ιZ ιY → 𝕃 := Sum.elim a 0
  have := IsClosedAlong.eq_zero_of_blockFullRank (ω := ω') B_injective (fun m n => hclosed m n)
    (fastPolyField_supportedOn F) hfast (fun t => ?_) b
  · exact this
  rw [(fastPolyField_supportedOn F t).dotProduct_eq B_injective, ← h t]
  refine sum_congr rfl fun m _ => ?_
  simp only [ω', Sum.elim_inl, polyField, fastPolyField, map_mul, ← algebraMap_eq (R := k),
    ← IsScalarTower.algebraMap_apply]
  ring

/-! ### Lemma AN -/

theorem an_exists_lower (ω : AnVar ιZ ιY → 𝕃) :
    ∃ N : ℤ, ∀ v, ∀ j < N, (anι ιZ ιY k (ω v)).coeff j = 0 := by
  obtain ⟨N, hN⟩ := Finite.exists_ge fun v => (anι ιZ ιY k (ω v)).order
  exact ⟨N, fun v j hj => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj (hN v))⟩

theorem an_coeff_polynomial_neg (p : MvPolynomial (AnVar ιZ ιY) k) {j : ℤ} (hj : j < 0) :
    (anι ιZ ιY k (ι₀ p)).coeff j = 0 :=
  coeff_slopeLaurent_algebraMap_of_neg _ p hj

/-- **Lemma AN (no pole).** Under the hypotheses of AN, no component of `ι(ω)` has negative
powers of `ε`. -/
theorem an_no_pole [CharZero k] (hbs : bs ≠ 0) (hfast : Fast F) (hω : IsClosedForm ω)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) :
    ∀ v, ∀ j < 0, (anι ιZ ιY k (ω v)).coeff j = 0 := by
  obtain ⟨N, hN⟩ := an_exists_lower (k := k) ω
  -- the induction step: if all coefficients below `j < 0` vanish, so do those at `j`
  have step : ∀ j < 0, (∀ v, ∀ i < j, (anι ιZ ιY k (ω v)).coeff i = 0) →
      ∀ v, (anι ιZ ιY k (ω v)).coeff j = 0 := by
    intro j hj hQ
    have hD : ∀ v, ¬ IsB v → (anι ιZ ιY k (ω v)).coeff j = 0 := by
      intro v hv
      refine an_coeff_eq_zero_of_pderiv _ hj.ne fun m => ?_
      have e := an_c2 hω (j - 1) m hv
      rw [sub_add_cancel] at e
      rw [e, hQ _ _ (by omega), map_zero]
    have hB : (fun m => (anι ιZ ιY k (ω (B m))).coeff j) = 0 := by
      refine an_kill hfast _ (fun m n => an_c1 hω j m n) fun t => ?_
      have e := an_laurent hid t j
      simp only [hQ _ (j - 1) (by omega), an_coeff_polynomial_neg _ hj,
        an_coeff_polynomial_neg _ (by omega : j - 1 < 0), mul_zero, sum_const_zero,
        add_zero] at e
      have e' : ∑ m, algebraMap k 𝕃 bs * algebraMap k 𝕃 t * ι₀ (shiftAt k t (Jg F m)) *
          (anι ιZ ιY k (ω (B m))).coeff j = algebraMap k 𝕃 bs *
            ∑ m, algebraMap k 𝕃 t * ι₀ (shiftAt k t (Jg F m)) *
              (anι ιZ ιY k (ω (B m))).coeff j := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
      rw [e'] at e
      exact (mul_eq_zero.1 e).resolve_left
        ((map_ne_zero (algebraMap k 𝕃)).2 hbs)
    rintro (m | v)
    · exact congrFun hB m
    · exact hD _ (by simp [IsB])
  have H : ∀ n : ℕ, N + n ≤ 0 → ∀ v, ∀ i < N + n, (anι ιZ ιY k (ω v)).coeff i = 0 := by
    intro n
    induction n with
    | zero => intro _ v i hi; exact hN v i (by simpa using hi)
    | succ n ih =>
      intro hn v i hi
      have ih' := ih (by omega)
      rcases lt_or_eq_of_le (show i ≤ N + n by push_cast at hi; omega) with h | h
      · exact ih' v i h
      · subst h; exact step _ (by omega) ih' v
  intro v j hj
  by_cases hN0 : 0 ≤ N
  · exact hN v j (by omega)
  · exact H (-N).toNat (by omega) v j (by omega)

/-- **Lemma AN, first formula**: `b_* a_0 = U(0, D)`. -/
theorem an_first [CharZero k] (hbs : bs ≠ 0) (hfast : Fast F) (hω : IsClosedForm ω)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) (m : ιZ) :
    bs • (anι ιZ ιY k (ω (B m))).coeff 0 = ι₀ (scaleZero IsB (U m)) := by
  have hnp := an_no_pole hbs hfast hω hid
  have hk := an_kill hfast
    (fun m => bs • (anι ιZ ιY k (ω (B m))).coeff 0 - ι₀ (scaleZero IsB (U m)))
    (fun m n => by
      simp only [map_sub, Derivation.map_smul, fracPderiv_algebraMap,
        pderiv_scaleZero_of_scaled IsB (show IsB (B m : AnVar ιZ ιY) from rfl),
        pderiv_scaleZero_of_scaled IsB (show IsB (B n : AnVar ιZ ιY) from rfl), an_c1 hω 0 m n])
    (fun t => by
      have e := an_laurent hid t 0
      simp only [zero_sub, hnp _ (-1) (by norm_num), an_coeff_polynomial_neg _ (by norm_num :
        (-1 : ℤ) < 0), mul_zero, sum_const_zero, add_zero, coeff_zero_slopeLaurent_algebraMap] at e
      simp only [mul_sub, sum_sub_distrib, Algebra.smul_def]
      rw [sub_eq_zero]
      exact (sum_congr rfl fun x _ => by ring).trans (e.trans (sum_congr rfl fun x _ => by ring)))
  have := congrFun hk m
  simpa [sub_eq_zero] using this

theorem coeff_C_mul' (f : LaurentSeries 𝕃) (a : 𝕃) (n : ℤ) :
    (HahnSeries.C a * f).coeff n = a * f.coeff n := by
  rw [C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- **Lemma AN, second formula**:
`d_* (∂_D U(0,D)) J(D; y) = b_* (∂_B V(0,D))ᵀ J(D; y)`, as polynomials. -/
theorem an_second [CharZero k] (hbs : bs ≠ 0) (hfast : Fast F) (hω : IsClosedForm ω)
    (hU : ∀ m l, pderiv (y l) (U m) = 0)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) (n : ιZ) :
    C ds * ∑ m, scaleZero IsB (pderiv (D m) (U n)) * shiftAt k 0 (Jg F m) =
      C bs * ∑ m, scaleZero IsB (pderiv (B n) (V m)) * shiftAt k 0 (Jg F m) := by
  have hB : IsB (B n : AnVar ιZ ιY) := rfl
  -- the coefficient of `s^0` of the hypothesis
  have h0 := hid 0
  simp only [dotProduct, sum_anVar, polyField, anField, anRhs, Sum.elim_inl, Sum.elim_inr,
    mul_zero, map_zero, zero_mul, zero_add, sum_const_zero, map_mul, map_sum] at h0
  -- its coefficient of `ε`
  have h1 := congrArg (fun R => (anι ιZ ιY k R).coeff 1) h0
  simp only [map_add, map_sum, map_mul, anι_algebraMap_C, anι_shiftAt_zero, HahnSeries.coeff_add,
    HahnSeries.coeff_sum, ← mul_assoc, coeff_mul_C, coeff_C_mul'] at h1
  -- differentiate in `v_n`
  have hJ0 : ∀ G, fracPderiv k (B n) (ι₀ (shiftAt k 0 G)) = 0 := fun G => by
    rw [fracPderiv_algebraMap, pderiv_B_shiftAt_zero, map_zero]
  have h2 := congrArg (fracPderiv k (B n)) h1
  simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, hJ0, Derivation.map_algebraMap,
    mul_zero, add_zero, zero_add] at h2
  have hb : ∀ m, bs • fracPderiv k (B n) ((anι ιZ ιY k (ω (D m))).coeff 1) =
      ι₀ (scaleZero IsB (pderiv (D m) (U n))) := by
    intro m
    have e := an_c2 hω 0 n (v := D m) (by simp [IsB])
    rw [zero_add] at e
    rw [e, ← Derivation.map_smul, an_first hbs hfast hω hid n, fracPderiv_algebraMap,
      pderiv_scaleZero_of_not_scaled IsB (by simp [IsB])]
  have hc : ∀ l, fracPderiv k (B n) ((anι ιZ ιY k (ω (y l))).coeff 1) = 0 := by
    intro l
    have e := an_c2 hω 0 n (v := y l) (by simp [IsB])
    rw [zero_add] at e
    have : bs • fracPderiv k (B n) ((anι ιZ ιY k (ω (y l))).coeff 1) = 0 := by
      rw [e, ← Derivation.map_smul, an_first hbs hfast hω hid n, fracPderiv_algebraMap,
        pderiv_scaleZero_of_not_scaled IsB (by simp [IsB]), hU, map_zero, map_zero]
    exact (smul_eq_zero.1 this).resolve_left hbs
  have hV : ∀ m, fracPderiv k (B n) ((anι ιZ ιY k (ι₀ (V m))).coeff 1) =
      ι₀ (scaleZero IsB (pderiv (B n) (V m))) := by
    intro m
    have e := coeff_slopeLaurent_fracPderiv_of_scaled (s := IsB) hB (ι₀ (V m)) 0
    rw [zero_add, fracPderiv_algebraMap, coeff_zero_slopeLaurent_algebraMap] at e
    exact e.symm
  simp only [hc, hV, mul_zero, sum_const_zero, add_zero] at h2
  apply IsFractionRing.injective (MvPolynomial (AnVar ιZ ιY) k) 𝕃
  rw [map_mul, map_mul, map_sum, map_sum, ← algebraMap_eq (R := k),
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have R : ∑ m, ι₀ (scaleZero IsB (pderiv (B n) (V m)) * shiftAt k 0 (Jg F m)) =
      ∑ m, ι₀ (shiftAt k 0 (Jg F m)) *
        (algebraMap k 𝕃 ds * fracPderiv k (B n) ((anι ιZ ιY k (ω (D m))).coeff 1)) := by
    rw [h2]; exact sum_congr rfl fun m _ => by rw [map_mul, mul_comm]
  rw [R, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul, ← hb, Algebra.smul_def]
  ring

/-- **Lemma AN** (blueprint `polynomial-heavy` §3.2; the paper's Lemma `an-primitive`, formula (10)).
Let `k` be a field of characteristic zero, `F ∈ k[Z, y]`, `b_* ≠ 0`, and assume FAST(F). Let
`ω` be a closed rational 1-form on `k(B, D, y)` with `ω(X_s) = J(D+sB)·(sU + V)` for all
`s ∈ k`, where `U` does not involve `y`. Then, along `B = εv`:
* (i) `ι(ω)` has no negative powers of `ε`, and `b_* · [ε⁰] ι(ω_{B_m}) = U_m(0, D)`;
* (ii) `d_* (∂_D U(0,D)) J(D; y) = b_* (∂_B V(0,D))ᵀ J(D; y)`. -/
theorem an_primitive [CharZero k] (hbs : bs ≠ 0) (hfast : Fast F) (hω : IsClosedForm ω)
    (hU : ∀ m l, pderiv (y l) (U m) = 0)
    (hid : ∀ s : k, ω ⬝ᵥ polyField (anField F bs ds s) = ι₀ (anRhs F U V s)) :
    (∀ v, ∀ j < 0, (anι ιZ ιY k (ω v)).coeff j = 0) ∧
    (∀ m, bs • (anι ιZ ιY k (ω (B m))).coeff 0 = ι₀ (scaleZero IsB (U m))) ∧
    ∀ n, C ds * ∑ m, scaleZero IsB (pderiv (D m) (U n)) * shiftAt k 0 (Jg F m) =
      C bs * ∑ m, scaleZero IsB (pderiv (B n) (V m)) * shiftAt k 0 (Jg F m) :=
  ⟨an_no_pole hbs hfast hω hid, an_first hbs hfast hω hid, an_second hbs hfast hω hU hid⟩

end

end Heavy

end ConservationLaws
