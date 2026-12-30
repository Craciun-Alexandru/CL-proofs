/-
The frozen system and Proposition `app-m-prop:frozen`.
Paper: Section `app-m-sec:frozen` (sections/appendix/e-monomial-proof.tex): the system
`app-m-eq:frozen`, equation `app-m-eq:AB`, Step 1 (`app-m-eq:step1`), Step 2
(Lemma `app-m-lem:transl`) and the proof of Proposition `app-m-prop:frozen`.

The frozen system is defined here with parameters (`FrozenData`), so that it covers

* the system `app-m-eq:frozen` of the network without biases (`lam = 1`, `cη i = r^{h-ℓ-1}`,
  `s' = s`, `eta i ↔ lay i + 1 < h`), and
* the system in the proof of Theorem `app-m-thm:ext` (ii) (constants `λ_ℓ ≠ 0` in front of
  `t^{p_ℓ}`, constants `s'_j ≠ 0`, no coordinates `η`).

The new neurons are the elements of a finite type `J`, and `lay i` is the layer of `i`. The
fiber has the coordinates `v_i = (y_i, z_i)` for `i ∈ J`, `η_i` for the neurons with `eta i`, and
`ω_{ji}` for the pairs with `lay j = lay i + 1`.

Main results, for a point `b` of the fiber with `v_i = (1, 0)` for all `i`:

* `FrozenData.Fbar_zero`, `FrozenData.Fbar_p`: equation `app-m-eq:AB`;
* `FrozenData.step1`: `app-m-eq:step1`;
* `FrozenData.transl`: Lemma `app-m-lem:transl`;
* `FrozenData.span_word_frozenCoeff_eq_top`: **Proposition `app-m-prop:frozen`**.
-/
import ConservationLaws.FrozenLemmas
import ConservationLaws.Flat

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff
open Set Module VectorField Polynomial

/-- The data of a frozen system (`app-m-eq:frozen`, and its variant in the proof of Theorem
`app-m-thm:ext` (ii)). The degree is `r = δ + 2 ≥ 2`, the depth is `h`, and `J` is the set of
the new neurons. -/
structure FrozenData where
  /-- `δ = r - 2`. -/
  δ : ℕ
  /-- The number `h` of layers. -/
  h : ℕ
  /-- The new neurons. -/
  J : Type
  [fintypeJ : Fintype J]
  [decEqJ : DecidableEq J]
  /-- The layer of a new neuron, a number in `{1, …, h - 1}`. -/
  lay : J → ℕ
  lay_pos : ∀ i, 1 ≤ lay i
  lay_lt : ∀ i, lay i < h
  /-- The constants `s_i`: positive, and pairwise different in each layer. -/
  s : J → ℝ
  s_pos : ∀ i, 0 < s i
  s_inj : ∀ i j, lay i = lay j → s i = s j → i = j
  /-- The constants `λ_ℓ ≠ 0` in front of `t^{p_ℓ}` (all `1` in `app-m-eq:frozen`). -/
  lam : ℕ → ℝ
  lam_ne : ∀ ℓ, lam ℓ ≠ 0
  /-- The neurons which have a coordinate `η_i`; they lie in the layers `ℓ ≤ h - 2`. -/
  eta : J → Prop
  [decEta : DecidablePred eta]
  eta_lt : ∀ i, eta i → lay i + 1 < h
  /-- The constants in the second line of `app-m-eq:frozen` (there: `r^{h-ℓ-1}`). -/
  cη : J → ℝ
  cη_ne : ∀ i, cη i ≠ 0
  /-- The constants in the third line of `app-m-eq:frozen` (there: `s_j`). -/
  s' : J → ℝ
  s'_ne : ∀ j, s' j ≠ 0

attribute [instance] FrozenData.fintypeJ FrozenData.decEqJ FrozenData.decEta

namespace FrozenData

variable (D : FrozenData)

/-- The degree `r = δ + 2`. -/
def r : ℕ := D.δ + 2

/-- `p_ℓ = r^{ℓ-1}`. -/
def p (ℓ : ℕ) : ℕ := D.r ^ (ℓ - 1)

/-- `N = r^{h-1}`. -/
def N : ℕ := D.r ^ (D.h - 1)

/-- The pairs `(j, i)` of new neurons in consecutive layers, `lay j = lay i + 1`: the index set
of the corner coordinates `ω_{ji}`. -/
abbrev Corner : Type := {c : D.J × D.J // D.lay c.1 = D.lay c.2 + 1}

/-- The neurons which have a coordinate `η_i`. -/
abbrev EtaIdx : Type := {i : D.J // D.eta i}

/-- The fiber, with the coordinates `b = (v, η, ω)`. -/
abbrev Fiber : Type := (D.J → ℝ × ℝ) × (D.EtaIdx → ℝ) × (D.Corner → ℝ)

/-- `u_i = y_i + λ_ℓ t^{p_ℓ} z_i` for a neuron `i` of layer `ℓ`. -/
def u (t : ℝ) (i : D.J) (v : D.J → ℝ × ℝ) : ℝ :=
  (v i).1 + D.lam (D.lay i) * t ^ D.p (D.lay i) * (v i).2

/-- **The frozen field `F_t`** (equation `app-m-eq:frozen`):
`v̇_i = s_i u_i^{r-1} (1, λ_ℓ t^{p_ℓ})`, `η̇_i = cη_i t^{N - p_{ℓ+1}} u_i^r`,
`ω̇_{ji} = s'_j u_j^{r-1} u_i^r`, where `u_i = y_i + λ_ℓ t^{p_ℓ} z_i` and `ℓ` is the layer of
`i`. -/
def frozenField (t : ℝ) : D.Fiber → D.Fiber := fun b =>
  (fun i => (D.s i * D.u t i b.1 ^ (D.δ + 1),
      D.s i * D.u t i b.1 ^ (D.δ + 1) * (D.lam (D.lay i) * t ^ D.p (D.lay i))),
    fun i => D.cη i.1 * t ^ (D.N - D.p (D.lay i.1 + 1)) * D.u t i.1 b.1 ^ (D.δ + 2),
    fun c => D.s' c.1.1 * D.u t c.1.1 b.1 ^ (D.δ + 1) * D.u t c.1.2 b.1 ^ (D.δ + 2))

/-- **The frozen coefficient fields** `F_0, …, F_N`: `F_t = ∑_k t^k F_k`. -/
noncomputable def frozenCoeff (k : Fin (D.N + 1)) : D.Fiber → D.Fiber :=
  coeffField D.frozenField D.N k

theorem contDiff_frozenField (t : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (D.frozenField t) := by
  unfold frozenField
  simp only [u]
  fun_prop

theorem contDiff_frozenCoeff' (k : Fin (D.N + 1)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (D.frozenCoeff k) := by
  have e : D.frozenCoeff k = fun x => ∑ j : Fin (D.N + 1),
      (nodeMatrix D.N)⁻¹ k j • D.frozenField ((j : ℕ) : ℝ) x := by
    funext x
    simp [frozenCoeff, coeffField, interp, Finset.sum_apply]
  rw [e]
  exact ContDiff.sum fun (j : Fin (D.N + 1)) _ =>
    (D.contDiff_frozenField ((j : ℕ) : ℝ)).const_smul ((nodeMatrix D.N)⁻¹ k j)

theorem contDiff_frozenCoeff (k : Fin (D.N + 1)) : ContDiff ℝ ∞ (D.frozenCoeff k) :=
  D.contDiff_frozenCoeff' k

/-- The frozen coefficient fields depend on `v` only. -/
theorem frozenCoeff_fstOnly (k : Fin (D.N + 1)) (b : D.Fiber) (q : (D.EtaIdx → ℝ) × (D.Corner → ℝ)) :
    D.frozenCoeff k b = D.frozenCoeff k (b.1, q) := by
  simp only [frozenCoeff, coeffField, interp_apply]
  rfl

/-! ### Arithmetic of `r`, `p_ℓ`, `N` -/

theorem two_le_r : 2 ≤ D.r := by unfold r; omega

theorem r_pos : 0 < D.r := by unfold r; omega

theorem p_pos (ℓ : ℕ) : 0 < D.p ℓ := pow_pos D.r_pos _

/-- `p_{ℓ+1} = r p_ℓ`. -/
theorem p_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : D.p (ℓ + 1) = (D.δ + 2) * D.p ℓ := by
  obtain ⟨L, rfl⟩ : ∃ L, ℓ = L + 1 := ⟨ℓ - 1, by omega⟩
  simp only [p, Nat.add_sub_cancel]
  rw [pow_succ, mul_comm]
  rfl

theorem p_le_N {ℓ : ℕ} (hℓ : ℓ ≤ D.h) : D.p ℓ ≤ D.N :=
  Nat.pow_le_pow_right D.r_pos (by omega)

theorem mul_p_le_N {m ℓ : ℕ} (hm : m ≤ D.δ + 2) (h1 : 1 ≤ ℓ) (h2 : ℓ < D.h) :
    m * D.p ℓ ≤ D.N := by
  have := D.p_le_N (ℓ := ℓ + 1) (by omega)
  rw [D.p_succ h1] at this
  exact (Nat.mul_le_mul_right _ hm).trans this

/-! ### The frozen field as a polynomial in `t` -/

/-- `u_i` as a polynomial in `t`. -/
noncomputable def upoly (i : D.J) (v : D.J → ℝ × ℝ) : ℝ[X] :=
  C (v i).1 + C (D.lam (D.lay i) * (v i).2) * X ^ D.p (D.lay i)

theorem eval_upoly (t : ℝ) (i : D.J) (v : D.J → ℝ × ℝ) : (D.upoly i v).eval t = D.u t i v := by
  simp [upoly, u]
  ring

theorem upoly_eq_zero {i : D.J} {v : D.J → ℝ × ℝ} (h : v i = 0) : D.upoly i v = 0 := by
  simp [upoly, h]

theorem natDegree_upoly_pow_le (i : D.J) (v : D.J → ℝ × ℝ) (n : ℕ) :
    (D.upoly i v ^ n).natDegree ≤ n * D.p (D.lay i) :=
  natDegree_lin_pow_le _ _ _ _

/-- The first coordinate of the `v_i`-component of `F_k`. -/
theorem frozenCoeff_v1 (k : Fin (D.N + 1)) (b : D.Fiber) (i : D.J) :
    ((D.frozenCoeff k b).1 i).1 = (C (D.s i) * D.upoly i b.1 ^ (D.δ + 1)).coeff k := by
  let f : D.Fiber →ₗ[ℝ] ℝ :=
    { toFun := fun x => (x.1 i).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine coeffField_apply_of_eval (P := D.frozenField) f b _ ?_ (fun t => ?_) k
  · refine (natDegree_C_mul_le _ _).trans ((D.natDegree_upoly_pow_le i b.1 _).trans ?_)
    exact D.mul_p_le_N (by omega) (D.lay_pos i) (D.lay_lt i)
  · show D.s i * D.u t i b.1 ^ (D.δ + 1) = _
    simp [eval_upoly]

/-- The second coordinate of the `v_i`-component of `F_k`. -/
theorem frozenCoeff_v2 (k : Fin (D.N + 1)) (b : D.Fiber) (i : D.J) :
    ((D.frozenCoeff k b).1 i).2
      = (C (D.s i * D.lam (D.lay i))
          * (X ^ D.p (D.lay i) * D.upoly i b.1 ^ (D.δ + 1))).coeff k := by
  let f : D.Fiber →ₗ[ℝ] ℝ :=
    { toFun := fun x => (x.1 i).2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine coeffField_apply_of_eval (P := D.frozenField) f b _ ?_ (fun t => ?_) k
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := D.natDegree_upoly_pow_le i b.1 (D.δ + 1)
    have h2 : (X ^ D.p (D.lay i) : ℝ[X]).natDegree ≤ D.p (D.lay i) := natDegree_X_pow_le _
    have h3 := D.mul_p_le_N (m := D.δ + 2) le_rfl (D.lay_pos i) (D.lay_lt i)
    have e : (D.δ + 2) * D.p (D.lay i) = D.p (D.lay i) + (D.δ + 1) * D.p (D.lay i) := by ring
    omega
  · show D.s i * D.u t i b.1 ^ (D.δ + 1) * (D.lam (D.lay i) * t ^ D.p (D.lay i)) = _
    simp [eval_upoly]
    ring

/-- The `η_i`-component of `F_k`. -/
theorem frozenCoeff_eta (k : Fin (D.N + 1)) (b : D.Fiber) (i : D.EtaIdx) :
    (D.frozenCoeff k b).2.1 i
      = (C (D.cη i.1) * (X ^ (D.N - D.p (D.lay i.1 + 1)) * D.upoly i.1 b.1 ^ (D.δ + 2))).coeff k := by
  let f : D.Fiber →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.2.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine coeffField_apply_of_eval (P := D.frozenField) f b _ ?_ (fun t => ?_) k
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := D.natDegree_upoly_pow_le i.1 b.1 (D.δ + 2)
    have h2 : (X ^ (D.N - D.p (D.lay i.1 + 1)) : ℝ[X]).natDegree ≤ D.N - D.p (D.lay i.1 + 1) :=
      natDegree_X_pow_le _
    have h3 := D.p_le_N (ℓ := D.lay i.1 + 1) (by have := D.lay_lt i.1; omega)
    have h4 := D.p_succ (D.lay_pos i.1)
    omega
  · show D.cη i.1 * t ^ (D.N - D.p (D.lay i.1 + 1)) * D.u t i.1 b.1 ^ (D.δ + 2) = _
    simp [eval_upoly]
    ring

/-- The `ω_{ji}`-component of `F_k`. -/
theorem frozenCoeff_omega (k : Fin (D.N + 1)) (b : D.Fiber) (c : D.Corner) :
    (D.frozenCoeff k b).2.2 c
      = (C (D.s' c.1.1)
          * (D.upoly c.1.1 b.1 ^ (D.δ + 1) * D.upoly c.1.2 b.1 ^ (D.δ + 2))).coeff k := by
  let f : D.Fiber →ₗ[ℝ] ℝ :=
    { toFun := fun x => x.2.2 c, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine coeffField_apply_of_eval (P := D.frozenField) f b _ ?_ (fun t => ?_) k
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 := D.natDegree_upoly_pow_le c.1.1 b.1 (D.δ + 1)
    have h2 := D.natDegree_upoly_pow_le c.1.2 b.1 (D.δ + 2)
    have hc : D.lay c.1.1 = D.lay c.1.2 + 1 := c.2
    have h3 := D.p_succ (D.lay_pos c.1.2)
    have h4 := D.mul_p_le_N (m := D.δ + 2) le_rfl (D.lay_pos c.1.1) (D.lay_lt c.1.1)
    rw [hc] at h1 h4
    have e : (D.δ + 2) * D.p (D.lay c.1.2 + 1)
        = (D.δ + 1) * D.p (D.lay c.1.2 + 1) + D.p (D.lay c.1.2 + 1) := by ring
    omega
  · show D.s' c.1.1 * D.u t c.1.1 b.1 ^ (D.δ + 1) * D.u t c.1.2 b.1 ^ (D.δ + 2) = _
    simp [eval_upoly]
    ring

/-! ### The `v`-parts: equation `app-m-eq:AB` -/

/-- The `v`-part `F̄_k` of the frozen coefficient field `F_k`, a vector field on the space of
all `v_i`. -/
noncomputable def Fbar (k : Fin (D.N + 1)) : (D.J → ℝ × ℝ) → (D.J → ℝ × ℝ) :=
  fun v => (D.frozenCoeff k (v, 0)).1

theorem fst_frozenCoeff (k : Fin (D.N + 1)) (b : D.Fiber) :
    (D.frozenCoeff k b).1 = D.Fbar k b.1 := by
  rw [Fbar, ← D.frozenCoeff_fstOnly k b 0]

theorem contDiff_Fbar (k : Fin (D.N + 1)) : ContDiff ℝ ∞ (D.Fbar k) :=
  contDiff_fst.comp ((D.contDiff_frozenCoeff k).comp (contDiff_id.prodMk contDiff_const))

theorem Fbar_apply (k : Fin (D.N + 1)) (v : D.J → ℝ × ℝ) (i : D.J) :
    D.Fbar k v i = ((C (D.s i) * D.upoly i v ^ (D.δ + 1)).coeff k,
      (C (D.s i * D.lam (D.lay i)) * (X ^ D.p (D.lay i) * D.upoly i v ^ (D.δ + 1))).coeff k) :=
  Prod.ext (D.frozenCoeff_v1 k (v, 0) i) (D.frozenCoeff_v2 k (v, 0) i)

/-- The index `0`. -/
def idx0 : Fin (D.N + 1) := ⟨0, Nat.succ_pos _⟩

/-- The index `p_ℓ`, for `1 ≤ ℓ ≤ h - 1`. -/
def idxp (ℓ : ℕ) (hℓ : ℓ < D.h) : Fin (D.N + 1) :=
  ⟨D.p ℓ, Nat.lt_succ_of_le (D.p_le_N hℓ.le)⟩

/-- The constant in front of `V_1^{(i)}` in `F̄_{p_ℓ}`: `s_i λ_ℓ` for the neurons of layer `ℓ`. -/
noncomputable def c1 (ℓ : ℕ) (i : D.J) : ℝ := if D.lay i = ℓ then D.s i * D.lam ℓ else 0

/-- The constant in front of `V_r^{(i)}` in `F̄_{p_ℓ}`: `s_i λ_{ℓ-1}^r` for the neurons of layer
`ℓ - 1`. -/
noncomputable def c2 (ℓ : ℕ) (i : D.J) : ℝ :=
  if D.lay i + 1 = ℓ then D.s i * D.lam (D.lay i) ^ (D.δ + 2) else 0

theorem c1_mul_c2 (ℓ : ℕ) (i : D.J) : D.c1 ℓ i * D.c2 ℓ i = 0 := by
  unfold c1 c2
  by_cases h : D.lay i = ℓ
  · have : ¬ D.lay i + 1 = ℓ := by omega
    simp [this]
  · simp [h]

/-- "`p_ℓ = j p_{ℓ'}` with `1 ≤ j ≤ r` holds only for `ℓ' = ℓ`, `j = 1` and for `ℓ' = ℓ - 1`,
`j = r`." -/
theorem p_eq_cases {ℓ ℓ' j : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ') (hj : j ≤ D.δ + 2)
    (h : D.p ℓ = D.p ℓ' * j) : (j = 1 ∧ ℓ' = ℓ) ∨ (j = D.δ + 2 ∧ ℓ' + 1 = ℓ) := by
  rcases pow_eq_pow_mul_cases D.two_le_r hj h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

/-- **Equation `app-m-eq:AB`, first part**: `F̄_0 = ∑_i s_i V_0^{(i)}`. -/
theorem Fbar_zero : D.Fbar D.idx0 = diagField fun i => fieldV0 D.δ (D.s i) := by
  funext v i
  rw [Fbar_apply]
  have hp := D.p_pos (D.lay i)
  refine Prod.ext ?_ ?_
  · show (C (D.s i) * D.upoly i v ^ (D.δ + 1)).coeff 0 = D.s i * (v i).1 ^ (D.δ + 1)
    rw [coeff_C_mul, upoly, coeff_lin_pow, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      have : ¬ (0 = D.p (D.lay i) * m) := by
        intro h0
        rcases Nat.eq_zero_or_pos m with h | h
        · exact hm h
        · have := Nat.mul_pos hp h; omega
      simp only [this, ↓reduceIte]
    · intro h; simp at h
  · show (C (D.s i * D.lam (D.lay i))
        * (X ^ D.p (D.lay i) * D.upoly i v ^ (D.δ + 1))).coeff 0 = 0
    rw [coeff_C_mul, upoly, coeff_X_pow_mul_lin_pow, Finset.sum_eq_zero, mul_zero]
    intro m _
    have : ¬ (0 = D.p (D.lay i) * (m + 1)) := by
      intro h0
      have : 0 < D.p (D.lay i) * (m + 1) := Nat.mul_pos hp (Nat.succ_pos m)
      omega
    simp only [this, ↓reduceIte]

/-- **Equation `app-m-eq:AB`, second part**:
`F̄_{p_ℓ} = ∑_{i ∈ ℓ} s_i λ_ℓ V_1^{(i)} + ∑_{i ∈ ℓ-1} s_i λ_{ℓ-1}^r V_r^{(i)}`. -/
theorem Fbar_p {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < D.h) :
    D.Fbar (D.idxp ℓ h2) = diagField fun i => fieldV1r D.δ (D.c1 ℓ i) (D.c2 ℓ i) := by
  funext v i
  rw [Fbar_apply]
  have hp := D.p_pos (D.lay i)
  have hli := D.lay_pos i
  show ((C (D.s i) * D.upoly i v ^ (D.δ + 1)).coeff (D.p ℓ),
      (C (D.s i * D.lam (D.lay i)) * (X ^ D.p (D.lay i) * D.upoly i v ^ (D.δ + 1))).coeff (D.p ℓ))
    = fieldV1r D.δ (D.c1 ℓ i) (D.c2 ℓ i) (v i)
  rw [fieldV1r_apply, coeff_C_mul, coeff_C_mul, upoly, coeff_lin_pow, coeff_X_pow_mul_lin_pow]
  set y := (v i).1
  set z := (v i).2
  by_cases hA : D.lay i = ℓ
  · have hB : ¬ D.lay i + 1 = ℓ := by omega
    have e1 : D.c1 ℓ i = D.s i * D.lam ℓ := by simp [c1, hA]
    have e2 : D.c2 ℓ i = 0 := by simp [c2, hB]
    rw [e1, e2, hA]
    refine Prod.ext ?_ ?_
    · show D.s i * _ = _
      rw [Finset.sum_eq_single 1]
      · simp; ring
      · intro m hm hm1
        have : ¬ (D.p ℓ = D.p ℓ * m) := by
          intro h0
          rcases D.p_eq_cases h1 h1 (by have := Finset.mem_range.mp hm; omega) h0 with ⟨h, -⟩ | ⟨-, h⟩
          · exact hm1 h
          · omega
        simp only [this, ↓reduceIte]
      · intro h; simp at h
    · show D.s i * D.lam ℓ * _ = _
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m hm hm0
        have : ¬ (D.p ℓ = D.p ℓ * (m + 1)) := by
          intro h0
          rcases D.p_eq_cases h1 h1 (by have := Finset.mem_range.mp hm; omega) h0 with ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · omega
        simp only [this, ↓reduceIte]
      · intro h; simp at h
  · have e1 : D.c1 ℓ i = 0 := by simp [c1, hA]
    rw [e1]
    have hfirst : ∀ m ∈ Finset.range (D.δ + 1 + 1), ¬ (D.p ℓ = D.p (D.lay i) * m) := by
      intro m hm h0
      rcases D.p_eq_cases h1 hli (by have := Finset.mem_range.mp hm; omega) h0 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hA h
      · have := Finset.mem_range.mp hm; omega
    refine Prod.ext ?_ ?_
    · show D.s i * _ = _
      rw [Finset.sum_eq_zero fun m hm => by simp only [hfirst m hm, ↓reduceIte]]
      simp
    · show D.s i * D.lam (D.lay i) * _ = _
      by_cases hB : D.lay i + 1 = ℓ
      · have e2 : D.c2 ℓ i = D.s i * D.lam (D.lay i) ^ (D.δ + 2) := by simp [c2, hB]
        rw [e2, Finset.sum_eq_single (D.δ + 1)]
        · have hpe : D.p ℓ = D.p (D.lay i) * (D.δ + 1 + 1) := by
            rw [← hB, D.p_succ hli]; ring
          rw [ite_eq_left_of_eq_true _ _ (eq_true hpe)]
          simp
          ring
        · intro m hm hm0
          have : ¬ (D.p ℓ = D.p (D.lay i) * (m + 1)) := by
            intro h0
            rcases D.p_eq_cases h1 hli (by have := Finset.mem_range.mp hm; omega) h0
              with ⟨-, h⟩ | ⟨h, -⟩
            · exact hA h
            · omega
          simp only [this, ↓reduceIte]
        · intro h; simp at h
      · have e2 : D.c2 ℓ i = 0 := by simp [c2, hB]
        rw [e2, Finset.sum_eq_zero, mul_zero]
        · simp
        · intro m hm
          have : ¬ (D.p ℓ = D.p (D.lay i) * (m + 1)) := by
            intro h0
            rcases D.p_eq_cases h1 hli (by have := Finset.mem_range.mp hm; omega) h0
              with ⟨-, h⟩ | ⟨-, h⟩
            · exact hA h
            · exact hB h
          simp only [this, ↓reduceIte]

/-- If `k ≠ 0` is not in `𝒫`, then `F_k` is a *translation field*: its `v`-part vanishes. -/
theorem fst_frozenCoeff_eq_zero {k : Fin (D.N + 1)} (hk0 : (k : ℕ) ≠ 0)
    (hkP : ¬ InP D.r D.h k) (b : D.Fiber) : (D.frozenCoeff k b).1 = 0 := by
  rw [fst_frozenCoeff]
  funext i
  rw [Fbar_apply]
  have hli := D.lay_pos i
  have hlt := D.lay_lt i
  refine Prod.ext ?_ ?_
  · show (C (D.s i) * D.upoly i b.1 ^ (D.δ + 1)).coeff k = 0
    rw [coeff_C_mul, upoly, coeff_lin_pow, Finset.sum_eq_zero, mul_zero]
    intro m hm
    have : ¬ ((k : ℕ) = D.p (D.lay i) * m) := by
      intro h0
      have hm' := Finset.mem_range.mp hm
      refine hkP ⟨m, D.lay i, ?_, ?_, hli, hlt, by rw [h0, mul_comm]; rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at h0; exact absurd h0 hk0
        · exact h
      · unfold r; omega
    simp only [this, ↓reduceIte]
  · show (C (D.s i * D.lam (D.lay i))
        * (X ^ D.p (D.lay i) * D.upoly i b.1 ^ (D.δ + 1))).coeff k = 0
    rw [coeff_C_mul, upoly, coeff_X_pow_mul_lin_pow, Finset.sum_eq_zero, mul_zero]
    intro m hm
    have : ¬ ((k : ℕ) = D.p (D.lay i) * (m + 1)) := by
      intro h0
      have hm' := Finset.mem_range.mp hm
      exact hkP ⟨m + 1, D.lay i, by omega, by unfold r; omega, hli, hlt,
        by rw [h0, mul_comm]; rfl⟩
    simp only [this, ↓reduceIte]

/-! ### Step 1: the incoming weights -/

/-- The `v`-part of a word in the frozen coefficient fields is the same word in the fields
`F̄_k` ("forgetting the coordinates `η, ω` maps brackets to brackets"). -/
theorem fst_word (w : List (Fin (D.N + 1))) (b : D.Fiber) :
    (word D.frozenCoeff w b).1 = word D.Fbar w b.1 := by
  have h := word_related (ContinuousLinearMap.fst ℝ (D.J → ℝ × ℝ) ((D.EtaIdx → ℝ) × (D.Corner → ℝ)))
    0 (B := D.frozenCoeff) (B' := D.Fbar) D.contDiff_frozenCoeff D.contDiff_Fbar
    (fun k p => by simpa using D.fst_frozenCoeff k p) w b
  simpa using h

/-- The word `G^ℓ_n = (ad F_0)^n F_{p_ℓ}` of length `n + 1`. -/
def wordG (ℓ : ℕ) (hℓ : ℓ < D.h) (n : ℕ) : List (Fin (D.N + 1)) :=
  List.replicate n D.idx0 ++ [D.idxp ℓ hℓ]

/-- The word `H^ℓ_n = [F_{p_ℓ}, G^ℓ_n]` of length `n + 2`. -/
def wordH (ℓ : ℕ) (hℓ : ℓ < D.h) (n : ℕ) : List (Fin (D.N + 1)) :=
  D.idxp ℓ hℓ :: D.wordG ℓ hℓ n

theorem length_wordG (ℓ : ℕ) (hℓ : ℓ < D.h) (n : ℕ) : (D.wordG ℓ hℓ n).length = n + 1 := by
  simp [wordG]

theorem length_wordH (ℓ : ℕ) (hℓ : ℓ < D.h) (n : ℕ) : (D.wordH ℓ hℓ n).length = n + 2 := by
  simp [wordH, wordG]

/-- The `v`-part of `G^ℓ_{n+1}`:
`∑_{i ∈ ℓ} s_i^{n+2} λ_ℓ ((ad V_0)^{n+1} V_1)^{(i)}`. -/
theorem word_Fbar_wordG {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < D.h) (n : ℕ) :
    word D.Fbar (D.wordG ℓ h2 (n + 1))
      = diagField fun i => fieldB D.δ (D.s i ^ (n + 1) * D.c1 ℓ i * betaSeq D.δ (n + 1))
          (D.s i ^ (n + 1) * D.c1 ℓ i * muSeq D.δ (n + 1)) ((n + 2) * D.δ) 0 := by
  rw [wordG, word_replicate_append, D.Fbar_zero, D.Fbar_p h1 h2,
    iterate_lieBracket_diagField (fun i => contDiff_fieldV0 _ _) (fun i => contDiff_fieldV1r _ _ _)]
  congr 1
  funext i
  exact iterate_ad_fieldV1r _ _ _ _ _

/-- The value of the `v`-part of `G^ℓ_{n+1}` at a point with `v_i = (1, 0)`:
`μ_{n+1} ∑_{i ∈ ℓ} s_i^{n+2} λ_ℓ ∂_{z_i}`. -/
theorem fst_word_wordG {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < D.h) (n : ℕ) {b : D.Fiber}
    (hb : ∀ i, b.1 i = (1, 0)) :
    (word D.frozenCoeff (D.wordG ℓ h2 (n + 1)) b).1
      = fun i => (0, D.s i ^ (n + 1) * D.c1 ℓ i * muSeq D.δ (n + 1)) := by
  rw [fst_word, D.word_Fbar_wordG h1 h2]
  funext i
  simp only [diagField]
  rw [hb i, fieldB_apply_one_zero]

/-- The value of the `v`-part of `H^ℓ_{n+1}` at a point with `v_i = (1, 0)`:
`(β_{n+1} - (r-1) μ_{n+1}) ∑_{i ∈ ℓ} s_i^{n+3} λ_ℓ² ∂_{y_i}`. -/
theorem fst_word_wordH {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ < D.h) (n : ℕ) {b : D.Fiber}
    (hb : ∀ i, b.1 i = (1, 0)) :
    (word D.frozenCoeff (D.wordH ℓ h2 (n + 1)) b).1
      = fun i => (D.s i ^ (n + 1) * D.c1 ℓ i ^ 2
          * (betaSeq D.δ (n + 1) - (D.δ + 1) * muSeq D.δ (n + 1)), 0) := by
  rw [fst_word, wordH, word_cons _ _ (by simp [wordG]), D.word_Fbar_wordG h1 h2, D.Fbar_p h1 h2,
    lieBracket_diagField (fun i => (contDiff_fieldV1r _ _ _ (n := ∞)).differentiable_top)
      (fun i => (contDiff_fieldB _ _ _ _ _ (n := ∞)).differentiable_top)]
  funext i
  simp only [diagField]
  rw [hb i, lieBracket_fieldV1r_fieldB_apply]
  refine Prod.ext ?_ ?_
  · show _ = _
    ring
  · show -(D.c2 ℓ i * (D.δ + 1) * 0 ^ D.δ * (D.s i ^ (n + 1) * D.c1 ℓ i * muSeq D.δ (n + 1))) = 0
    have := D.c1_mul_c2 ℓ i
    linear_combination (-((D.δ + 1 : ℝ) * 0 ^ D.δ * D.s i ^ (n + 1) * muSeq D.δ (n + 1))) * this

/-- A linear functional on the space of the `v_i`, in terms of its values on the directions
`∂_{y_i}` and `∂_{z_i}`. -/
theorem dual_apply_eq (ν : (D.J → ℝ × ℝ) →ₗ[ℝ] ℝ) (a c : D.J → ℝ) :
    ν (fun i => (a i, c i))
      = ∑ i, a i * ν (Pi.single i (1, 0)) + ∑ i, c i * ν (Pi.single i (0, 1)) := by
  have e : (fun i => (a i, c i)) = ∑ i, (a i • Pi.single (M := fun _ : D.J => ℝ × ℝ) i ((1 : ℝ), (0 : ℝ))
      + c i • Pi.single (M := fun _ : D.J => ℝ × ℝ) i ((0 : ℝ), (1 : ℝ))) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [e, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **Step 1, equation `app-m-eq:step1`**: the `v`-parts of the words of length at least three
span all directions `∂_{y_i}`, `∂_{z_i}` at a point `b` with `v_i = (1, 0)` for all `i`. In dual
form: a linear functional `ν` on the space of the `v_i` which annihilates the `v`-parts of the
values at `b` of all words of length at least three is zero. -/
theorem step1 {b : D.Fiber} (hb : ∀ i, b.1 i = (1, 0)) (ν : (D.J → ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hν : ∀ w : List (Fin (D.N + 1)), 3 ≤ w.length → ν (word D.frozenCoeff w b).1 = 0) :
    ν = 0 := by
  have key : ∀ i₀ : D.J, ν (Pi.single i₀ (1, 0)) = 0 ∧ ν (Pi.single i₀ (0, 1)) = 0 := by
    intro i₀
    set ℓ := D.lay i₀ with hℓ
    have h1 : 1 ≤ ℓ := D.lay_pos i₀
    have h2 : ℓ < D.h := D.lay_lt i₀
    set S : Finset D.J := Finset.univ.filter fun i => D.lay i = ℓ with hS
    have hi₀ : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hSpos : ∀ i ∈ S, 0 < D.s i := fun i _ => D.s_pos i
    have hSinj : Set.InjOn D.s S := by
      intro i hi j hj hij
      have hi' : D.lay i = ℓ := (Finset.mem_filter.mp hi).2
      have hj' : D.lay j = ℓ := (Finset.mem_filter.mp hj).2
      exact D.s_inj i j (hi'.trans hj'.symm) hij
    have hlam : D.lam ℓ ≠ 0 := D.lam_ne ℓ
    constructor
    · -- the directions `∂_y`, from the words `H`
      refine eq_zero_of_sum_pow_even S D.s (fun i => ν (Pi.single i (1, 0))) hSpos hSinj 5
        (fun m => ?_) i₀ hi₀
      have h := hν (D.wordH ℓ h2 (2 * m + 2 + 1)) (by rw [length_wordH]; omega)
      rw [D.fst_word_wordH h1 h2 (2 * m + 2) hb, D.dual_apply_eq] at h
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at h
      have hodd : Odd (2 * m + 2 + 1) := ⟨m + 1, by ring⟩
      have hneg := betaSeq_sub_lt_zero D.δ hodd
      set κ := betaSeq D.δ (2 * m + 2 + 1) - (D.δ + 1) * muSeq D.δ (2 * m + 2 + 1) with hκ
      have e : ∑ i, D.s i ^ (2 * m + 2 + 1) * D.c1 ℓ i ^ 2 * κ * ν (Pi.single i (1, 0))
          = (κ * D.lam ℓ ^ 2) * ∑ i ∈ S, D.s i ^ (2 * m + 5) * ν (Pi.single i (1, 0)) := by
        rw [Finset.mul_sum, hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold c1
        split_ifs <;> ring
      rw [e] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hneg.ne (pow_ne_zero _ hlam))
    · -- the directions `∂_z`, from the words `G`
      refine eq_zero_of_sum_pow_even S D.s (fun i => ν (Pi.single i (0, 1))) hSpos hSinj 4
        (fun m => ?_) i₀ hi₀
      have h := hν (D.wordG ℓ h2 (2 * m + 2 + 1)) (by rw [length_wordG]; omega)
      rw [D.fst_word_wordG h1 h2 (2 * m + 2) hb, D.dual_apply_eq] at h
      simp only [zero_mul, Finset.sum_const_zero, zero_add] at h
      have hμ := muSeq_pos D.δ (2 * m + 2 + 1)
      have e : ∑ i, D.s i ^ (2 * m + 2 + 1) * D.c1 ℓ i * muSeq D.δ (2 * m + 2 + 1)
            * ν (Pi.single i (0, 1))
          = (muSeq D.δ (2 * m + 2 + 1) * D.lam ℓ)
            * ∑ i ∈ S, D.s i ^ (2 * m + 4) * ν (Pi.single i (0, 1)) := by
        rw [Finset.mul_sum, hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold c1
        split_ifs <;> ring
      rw [e] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hμ.ne' hlam)
  refine LinearMap.pi_ext fun i x => ?_
  have hx : Pi.single (M := fun _ : D.J => ℝ × ℝ) i x
      = x.1 • Pi.single (M := fun _ : D.J => ℝ × ℝ) i ((1 : ℝ), (0 : ℝ))
        + x.2 • Pi.single (M := fun _ : D.J => ℝ × ℝ) i ((0 : ℝ), (1 : ℝ)) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    congr 1
    ext <;> simp
  rw [hx, map_add, map_smul, map_smul, (key i).1, (key i).2]
  simp

/-- **Equation `app-m-eq:step1`** as a statement about spans. -/
theorem span_fst_word_eq_top {b : D.Fiber} (hb : ∀ i, b.1 i = (1, 0)) :
    Submodule.span ℝ {x | ∃ w : List (Fin (D.N + 1)), 3 ≤ w.length ∧
      (word D.frozenCoeff w b).1 = x} = ⊤ := by
  by_contra hne
  obtain ⟨ν, hν0, hν⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  exact hν0 (D.step1 hb ν fun w hw => hν (Submodule.subset_span ⟨w, hw, rfl⟩))

/-! ### Step 2: the outgoing and the corner weights -/

/-- The space of the coordinates `q = (η, ω)`. -/
abbrev Qspace : Type := (D.EtaIdx → ℝ) × (D.Corner → ℝ)

omit D in
theorem wordSpanGE_anti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*}
    (B : I → E → E) {m m' : ℕ} (h : m ≤ m') : wordSpanGE B m' ≤ wordSpanGE B m := by
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, by omega, rfl⟩

/-- Words in the frozen coefficient fields depend on `v` only. -/
theorem word_fstOnly (w : List (Fin (D.N + 1))) (b : D.Fiber) (q : D.Qspace) :
    word D.frozenCoeff w b = word D.frozenCoeff w (b.1, q) := by
  induction w generalizing b q with
  | nil => rfl
  | cons k w ih =>
    cases w with
    | nil => exact D.frozenCoeff_fstOnly k b q
    | cons k' w =>
      rw [word_cons_cons]
      exact lieBracket_fstOnly_congr (D.contDiff_frozenCoeff k).differentiable_top
        (contDiff_word D.contDiff_frozenCoeff _).differentiable_top
        (fun p q => D.frozenCoeff_fstOnly k p q) (fun p q => ih p q) b q

theorem mem_wordSpanGE_fstOnly {m : ℕ} {Y : D.Fiber → D.Fiber}
    (hY : Y ∈ wordSpanGE D.frozenCoeff m) (b : D.Fiber) (q : D.Qspace) : Y b = Y (b.1, q) := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨w, -, rfl⟩ := hY
    exact D.word_fstOnly w b q
  | zero => rfl
  | add Y Z _ _ h1 h2 => rw [Pi.add_apply, Pi.add_apply, h1, h2]
  | smul c Y _ h => rw [Pi.smul_apply, Pi.smul_apply, h]

/-- A functional which annihilates the values at `b` of the words of length at least three
annihilates the values at `b` of their linear combinations. -/
theorem apply_eq_zero_of_mem_wordSpanGE {b : D.Fiber} (f : D.Fiber →ₗ[ℝ] ℝ)
    (hf : ∀ w : List (Fin (D.N + 1)), 3 ≤ w.length → f (word D.frozenCoeff w b) = 0)
    {Y : D.Fiber → D.Fiber} (hY : Y ∈ wordSpanGE D.frozenCoeff 3) : f (Y b) = 0 := by
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨w, hw, rfl⟩ := hY
    exact hf w hw
  | zero => simp
  | add Y Z _ _ h1 h2 => rw [Pi.add_apply, map_add, h1, h2, add_zero]
  | smul c Y _ h => rw [Pi.smul_apply, map_smul, h, smul_zero]

/-- "If `W = (P, Q) ∈ 𝔚` and `(0, Q')` is a field with zero `v`-part, then
`[W, (0, Q')] = (0, P Q')`, where the vector field `P` acts as a derivation on the entries of
`Q'`" (proof of Lemma `app-m-lem:transl`). Here in the form which is used: for a linear
functional `f`, the derivative of `v ↦ f(Z(v, q))` along the `v`-part of `W` is
`v ↦ f([W, Z](v, q))`, and `[W, Z]` has zero `v`-part. -/
theorem bracket_aux (f : D.Fiber →ₗ[ℝ] ℝ) (q : D.Qspace) {W Z : D.Fiber → D.Fiber}
    (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z) (hWv : ∀ p q, W p = W (p.1, q))
    (hZv : ∀ p q, Z p = Z (p.1, q)) (hZ0 : ∀ x, (Z x).1 = 0) :
    (∀ x, (lieBracket ℝ W Z x).1 = 0) ∧
      (fun v => fderiv ℝ (fun v => f (Z (v, q))) v (W (v, q)).1)
        = fun v => f (lieBracket ℝ W Z (v, q)) := by
  have hbr := fun x => lieBracket_fstOnly hW.differentiable_top hZ.differentiable_top hWv hZv q x
  have hZ1 : (fun v => (Z (v, q)).1) = 0 := funext fun v => hZ0 _
  have hpair : Differentiable ℝ fun v : D.J → ℝ × ℝ => (v, q) :=
    differentiable_id.prodMk (differentiable_const q)
  have dZ2 : Differentiable ℝ fun v => (Z (v, q)).2 := (hZ.differentiable_top.comp hpair).snd
  constructor
  · intro x
    rw [hbr x, hZ1, lieBracket_zero_right]
    rfl
  · funext v
    rw [hbr (v, q), hZ1, lieBracket_zero_right, hZ0, map_zero, sub_zero]
    let fc : D.Fiber →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
    have e : (fun v => f (Z (v, q)))
        = fun v => fc ((0 : D.J → ℝ × ℝ), (Z (v, q)).2) :=
      funext fun v => by
        have : Z (v, q) = ((0 : D.J → ℝ × ℝ), (Z (v, q)).2) := Prod.ext (hZ0 _) rfl
        rw [this]
        rfl
    have hd : HasFDerivAt (fun v => fc ((0 : D.J → ℝ × ℝ), (Z (v, q)).2))
        (fc.comp ((0 : (D.J → ℝ × ℝ) →L[ℝ] (D.J → ℝ × ℝ)).prod
          (fderiv ℝ (fun v => (Z (v, q)).2) v))) v :=
      fc.hasFDerivAt.comp v ((hasFDerivAt_const _ v).prodMk (dZ2 v).hasFDerivAt)
    rw [e, hd.fderiv]
    rfl

/-- **Lemma `app-m-lem:transl`.** Let `b` be a point of the fiber with `v_i = (1, 0)` for all
`i`, and let `f` be a covector on the fiber which annihilates the values at `b` of all words of
length at least three. Then for every translation field `F_k` (that is, `k ∉ 𝒫`, `k ≠ 0`) the
function `v ↦ f(F_k(v))` is constant. (Since `F_k = (0, Q_k)`, this function is
`⟨ξ, Q_k(v)⟩` in the notation of the paper.) -/
theorem transl {b : D.Fiber} (hb : ∀ i, b.1 i = (1, 0)) (f : D.Fiber →ₗ[ℝ] ℝ)
    (hf : ∀ w : List (Fin (D.N + 1)), 3 ≤ w.length → f (word D.frozenCoeff w b) = 0)
    {k : Fin (D.N + 1)} (hk0 : (k : ℕ) ≠ 0) (hkP : ¬ InP D.r D.h k) (v : D.J → ℝ × ℝ) :
    f (D.frozenCoeff k (v, b.2)) = f (D.frozenCoeff k b) := by
  let fc : D.Fiber →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f
  have hsm : ∀ k, ContDiff ℝ ∞ (D.frozenCoeff k) := D.contDiff_frozenCoeff
  have hpair : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n fun v : D.J → ℝ × ℝ => (v, b.2) :=
    contDiff_id.prodMk contDiff_const
  let Flds : Set ((D.J → ℝ × ℝ) → (D.J → ℝ × ℝ)) :=
    {P | ∃ W ∈ wordSpanGE D.frozenCoeff 3, P = fun v => (W (v, b.2)).1}
  let Ψ : Set ((D.J → ℝ × ℝ) → ℝ) :=
    {ψ | ∃ Z ∈ wordSpanGE D.frozenCoeff 3, (∀ x, (Z x).1 = 0) ∧ ψ = fun v => f (Z (v, b.2))}
  have h3 : ∀ {m : ℕ} {Y : D.Fiber → D.Fiber}, Y ∈ wordSpanGE D.frozenCoeff m →
      ContDiff ℝ ∞ Y := fun hY => contDiff_of_mem_wordSpanGE hsm hY
  have hmain := eq_const_of_closed (Flds := Flds) (Ψ := Ψ) (vs := b.1)
    (φ := fun v => f (D.frozenCoeff k (v, b.2))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · exact hmain
  · rintro _ ⟨W, hW, rfl⟩
    exact (contDiff_fst.comp ((h3 hW).comp hpair)).continuous.continuousAt
  · rw [eq_top_iff, ← D.span_fst_word_eq_top hb]
    refine Submodule.span_mono ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨fun v => (word D.frozenCoeff w (v, b.2)).1,
      ⟨word D.frozenCoeff w, word_mem_wordSpanGE _ hw, rfl⟩, rfl⟩
  · rintro _ ⟨Z, hZ, -, rfl⟩
    exact (fc.contDiff.comp ((h3 hZ).comp hpair)).differentiable_top
  · rintro _ ⟨Z, hZ, hZ0, rfl⟩ _ ⟨W, hW, rfl⟩
    obtain ⟨h0', he⟩ := D.bracket_aux f b.2 (h3 hW) (h3 hZ)
      (D.mem_wordSpanGE_fstOnly hW) (D.mem_wordSpanGE_fstOnly hZ) hZ0
    exact ⟨lieBracket ℝ W Z, wordSpanGE_anti _ (by norm_num)
      (lieBracket_mem_wordSpanGE hsm (by norm_num) (by norm_num) hW hZ), h0', he⟩
  · rintro _ ⟨Z, hZ, -, rfl⟩
    exact D.apply_eq_zero_of_mem_wordSpanGE f hf hZ
  · have : ContDiff ℝ ⊤ fun v => fc (D.frozenCoeff k (v, b.2)) :=
      fc.contDiff.comp ((D.contDiff_frozenCoeff' k).comp hpair)
    exact this.analyticOnNhd
  · rintro _ ⟨W, hW, rfl⟩
    have hZ : D.frozenCoeff k ∈ wordSpanGE D.frozenCoeff 1 :=
      word_mem_wordSpanGE _ (w := [k]) (by simp)
    obtain ⟨h0', he⟩ := D.bracket_aux f b.2 (h3 hW) (hsm k)
      (D.mem_wordSpanGE_fstOnly hW) (D.mem_wordSpanGE_fstOnly hZ)
      (D.fst_frozenCoeff_eq_zero hk0 hkP)
    exact ⟨lieBracket ℝ W (D.frozenCoeff k), wordSpanGE_anti _ (by norm_num)
      (lieBracket_mem_wordSpanGE hsm (by norm_num) (by norm_num) hW hZ), h0', he⟩

/-- At `v = 0` the `(η, ω)`-part of every frozen coefficient field vanishes. -/
theorem snd_frozenCoeff_zero (k : Fin (D.N + 1)) (q : D.Qspace) :
    (D.frozenCoeff k (0, q)).2 = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun c => ?_)
  · rw [frozenCoeff_eta, D.upoly_eq_zero (v := (0 : D.J → ℝ × ℝ)) (i := i.1) rfl]
    simp
  · rw [frozenCoeff_omega, D.upoly_eq_zero (v := (0 : D.J → ℝ × ℝ)) (i := c.1.1) rfl]
    simp

theorem p_succ' (ℓ : ℕ) : D.p (ℓ + 1) = D.r ^ ℓ := by simp [p]

/-- **Proposition `app-m-prop:frozen`.** Let `b` be a point of the fiber with `v_i = (1, 0)` for
all new neurons `i`. The values at `b` of the words of length at least three in the frozen
coefficient fields `F_0, …, F_N` span the fiber. -/
theorem span_word_frozenCoeff_eq_top {b : D.Fiber} (hb : ∀ i, b.1 i = (1, 0)) :
    Submodule.span ℝ {x | ∃ w : List (Fin (D.N + 1)), 3 ≤ w.length ∧
      word D.frozenCoeff w b = x} = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hfker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  have hf : ∀ w : List (Fin (D.N + 1)), 3 ≤ w.length → f (word D.frozenCoeff w b) = 0 :=
    fun w hw => hfker (Submodule.subset_span ⟨w, hw, rfl⟩)
  apply hf0
  have hsplit : ∀ x : D.Fiber, f x = f (x.1, 0) + f (0, x.2) := by
    intro x
    rw [← map_add]
    congr 1
    simp
  have hsplit2 : ∀ (a : D.EtaIdx → ℝ) (c : D.Corner → ℝ),
      f (0, (a, c)) = f (0, (a, 0)) + f (0, (0, c)) := by
    intro a c
    rw [← map_add]
    congr 1
    simp
  -- a translation field gives `f (0, Q_k(v)) = 0` for all `v`
  have hT : ∀ {k : Fin (D.N + 1)}, (k : ℕ) ≠ 0 → ¬ InP D.r D.h k → ∀ v : D.J → ℝ × ℝ,
      f (0, (D.frozenCoeff k (v, b.2)).2) = 0 := by
    intro k hk0 hkP v
    have e : ∀ v, D.frozenCoeff k (v, b.2) = (0, (D.frozenCoeff k (v, b.2)).2) := fun v =>
      Prod.ext (D.fst_frozenCoeff_eq_zero hk0 hkP _) rfl
    have h1 := D.transl hb f hf hk0 hkP v
    have h2 := D.transl hb f hf hk0 hkP 0
    calc f (0, (D.frozenCoeff k (v, b.2)).2) = f (D.frozenCoeff k (v, b.2)) :=
          congrArg f (e v).symm
      _ = f (D.frozenCoeff k (0, b.2)) := h1.trans h2.symm
      _ = f (0, (D.frozenCoeff k (0, b.2)).2) := congrArg f (e 0)
      _ = 0 := by rw [D.snd_frozenCoeff_zero]; exact map_zero f
  -- the coordinates `η`
  have hη : ∀ i₀ : D.EtaIdx, f (0, (Pi.single i₀ 1, 0)) = 0 := by
    intro i₀
    have hℓ1 := D.lay_pos i₀.1
    have hℓh := D.eta_lt i₀.1 i₀.2
    have hpN := D.p_le_N (ℓ := D.lay i₀.1 + 1) (by omega)
    have hpp := D.p_pos (D.lay i₀.1)
    have hle : D.N - D.p (D.lay i₀.1 + 1) + D.p (D.lay i₀.1) ≤ D.N := by
      have := exponent_eta_le D.two_le_r hℓ1 hℓh
      rw [D.p_succ']
      exact this
    let k : Fin (D.N + 1) := ⟨D.N - D.p (D.lay i₀.1 + 1) + D.p (D.lay i₀.1), Nat.lt_succ_of_le hle⟩
    have hk0 : (k : ℕ) ≠ 0 := by show D.N - D.p (D.lay i₀.1 + 1) + D.p (D.lay i₀.1) ≠ 0; omega
    have hkP : ¬ InP D.r D.h k := by
      show ¬ InP D.r D.h (D.N - D.p (D.lay i₀.1 + 1) + D.p (D.lay i₀.1))
      rw [D.p_succ']
      exact not_inP_eta D.two_le_r hℓ1 hℓh
    set v1 : D.J → ℝ × ℝ := Pi.single i₀.1 ((1 : ℝ), (1 : ℝ)) with hv1
    set κ : ℝ := D.cη i₀.1 * (D.lam (D.lay i₀.1) * (D.δ + 2)) with hκ
    have hκ0 : κ ≠ 0 := by
      have : (D.δ + 2 : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (D.cη_ne _) (mul_ne_zero (D.lam_ne _) this)
    have h1 : (D.frozenCoeff k (v1, b.2)).2.1 = κ • Pi.single i₀ (1 : ℝ) := by
      funext i
      rw [frozenCoeff_eta]
      by_cases hi : i = i₀
      · subst hi
        have hu : D.upoly i.1 v1 = C 1 + C (D.lam (D.lay i.1)) * X ^ D.p (D.lay i.1) := by
          simp [upoly, hv1]
        show (C (D.cη i.1) * (X ^ (D.N - D.p (D.lay i.1 + 1)) * D.upoly i.1 v1 ^ (D.δ + 2))).coeff
            (D.N - D.p (D.lay i.1 + 1) + D.p (D.lay i.1)) = _
        rw [coeff_C_mul, coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          hu, coeff_lin_pow_self _ _ hpp (by omega)]
        simp [hκ]
      · have hne : i.1 ≠ i₀.1 := fun h => hi (Subtype.ext h)
        rw [D.upoly_eq_zero (by simp [hv1, hne])]
        simp [hi]
    have h2 : (D.frozenCoeff k (v1, b.2)).2.2 = 0 := by
      funext c
      rw [frozenCoeff_omega]
      have hc : D.lay c.1.1 = D.lay c.1.2 + 1 := c.2
      by_cases hj : c.1.1 = i₀.1
      · have hne : c.1.2 ≠ i₀.1 := by
          intro h
          rw [hj, h] at hc
          omega
        rw [D.upoly_eq_zero (i := c.1.2) (by simp [hv1, hne])]
        simp
      · rw [D.upoly_eq_zero (i := c.1.1) (by simp [hv1, hj])]
        simp
    have h3 := hT hk0 hkP v1
    have e : (D.frozenCoeff k (v1, b.2)).2 = κ • ((Pi.single i₀ (1 : ℝ), 0) : D.Qspace) :=
      Prod.ext (by rw [h1]; rfl) (by rw [h2]; simp)
    have e' : ((0 : D.J → ℝ × ℝ), κ • ((Pi.single i₀ (1 : ℝ), 0) : D.Qspace))
        = κ • (((0 : D.J → ℝ × ℝ), ((Pi.single i₀ (1 : ℝ), 0) : D.Qspace)) : D.Fiber) := by
      simp
    rw [e, e', map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left hκ0
  have hηall : ∀ a : D.EtaIdx → ℝ, f (0, (a, 0)) = 0 := by
    let g : (D.EtaIdx → ℝ) →ₗ[ℝ] ℝ :=
      f.comp ((LinearMap.inr ℝ (D.J → ℝ × ℝ) D.Qspace).comp
        (LinearMap.inl ℝ (D.EtaIdx → ℝ) (D.Corner → ℝ)))
    have hg : g = 0 := by
      refine LinearMap.pi_ext fun i x => ?_
      have hx : Pi.single (M := fun _ : D.EtaIdx => ℝ) i x
          = x • Pi.single (M := fun _ : D.EtaIdx => ℝ) i (1 : ℝ) := by
        rw [← Pi.single_smul]; simp
      rw [hx, map_smul]
      have : g (Pi.single i 1) = 0 := hη i
      rw [this]
      simp
    intro a
    exact DFunLike.congr_fun hg a
  -- the coordinates `ω`
  have hω : ∀ c₀ : D.Corner, f (0, (0, Pi.single c₀ 1)) = 0 := by
    intro c₀
    obtain ⟨⟨j₀, i₀⟩, hc₀⟩ := c₀
    have hc₀' : D.lay j₀ = D.lay i₀ + 1 := hc₀
    have hℓ1 := D.lay_pos i₀
    have hℓh : D.lay i₀ + 1 < D.h := by have := D.lay_lt j₀; omega
    have hpp := D.p_pos (D.lay i₀)
    have hle : (D.r + 1) * D.p (D.lay i₀) ≤ D.N := exponent_omega_le D.two_le_r hℓ1 hℓh
    let k : Fin (D.N + 1) := ⟨(D.r + 1) * D.p (D.lay i₀), Nat.lt_succ_of_le hle⟩
    have hk0 : (k : ℕ) ≠ 0 := by
      show (D.r + 1) * D.p (D.lay i₀) ≠ 0
      exact (Nat.mul_pos (Nat.succ_pos _) hpp).ne'
    have hkP : ¬ InP D.r D.h k := not_inP_omega D.two_le_r
    set v2 : D.J → ℝ × ℝ := fun i => if i = i₀ ∨ i = j₀ then ((1 : ℝ), (1 : ℝ)) else 0 with hv2
    set κ : ℝ := D.s' j₀ * (D.lam (D.lay j₀) * (D.δ + 1) * (D.lam (D.lay i₀) * (D.δ + 2))) with hκ
    have hκ0 : κ ≠ 0 := by
      have h1 : (D.δ + 2 : ℝ) ≠ 0 := by positivity
      have h2 : (D.δ + 1 : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (D.s'_ne _) (mul_ne_zero (mul_ne_zero (D.lam_ne _) h2)
        (mul_ne_zero (D.lam_ne _) h1))
    have hui : D.upoly i₀ v2 = C 1 + C (D.lam (D.lay i₀)) * X ^ D.p (D.lay i₀) := by
      simp [upoly, hv2]
    have huj : D.upoly j₀ v2 = C 1 + C (D.lam (D.lay j₀)) * X ^ D.p (D.lay j₀) := by
      simp [upoly, hv2]
    have hpj : D.p (D.lay j₀) = (D.δ + 2) * D.p (D.lay i₀) := by
      rw [hc₀', D.p_succ hℓ1]
    have h2 : (D.frozenCoeff k (v2, b.2)).2.2
        = κ • Pi.single (⟨(j₀, i₀), hc₀⟩ : D.Corner) (1 : ℝ) := by
      funext c
      rw [frozenCoeff_omega]
      by_cases hc : c = ⟨(j₀, i₀), hc₀⟩
      · subst hc
        show (C (D.s' j₀) * (D.upoly j₀ v2 ^ (D.δ + 1) * D.upoly i₀ v2 ^ (D.δ + 2))).coeff
          ((D.r + 1) * D.p (D.lay i₀)) = _
        rw [coeff_C_mul, hui, huj, coeff_lin_pow_mul, Finset.sum_eq_single 1]
        · have hle1 : D.p (D.lay j₀) * 1 ≤ (D.r + 1) * D.p (D.lay i₀) := by
            rw [hpj, mul_one]
            exact Nat.mul_le_mul_right _ (by unfold r; omega)
          have hsub : (D.r + 1) * D.p (D.lay i₀) - D.p (D.lay j₀) * 1 = D.p (D.lay i₀) := by
            rw [hpj, mul_one]
            have : (D.r + 1) * D.p (D.lay i₀)
                = (D.δ + 2) * D.p (D.lay i₀) + D.p (D.lay i₀) := by unfold r; ring
            omega
          rw [ite_eq_left hle1, hsub, coeff_lin_pow_self _ _ hpp (by omega)]
          simp [hκ]
        · intro m hm hm1
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · rw [mul_zero, ite_eq_left (Nat.zero_le _), Nat.sub_zero, coeff_lin_pow_eq_zero, mul_zero]
            intro m' hm' h0
            rw [Nat.sub_zero] at h0
            have : (D.r + 1) * D.p (D.lay i₀) = m' * D.p (D.lay i₀) := by rw [h0, mul_comm]
            have := Nat.eq_of_mul_eq_mul_right hpp this
            unfold r at this
            omega
          · have hnot : ¬ (D.p (D.lay j₀) * m ≤ (D.r + 1) * D.p (D.lay i₀)) := by
              intro hle'
              rw [hpj] at hle'
              have h2m : 2 ≤ m := by omega
              have h1 : (D.δ + 2) * D.p (D.lay i₀) * 2 ≤ (D.δ + 2) * D.p (D.lay i₀) * m :=
                Nat.mul_le_mul_left _ h2m
              have h3 : (D.r + 1) * D.p (D.lay i₀)
                  = (D.δ + 2) * D.p (D.lay i₀) + D.p (D.lay i₀) := by unfold r; ring
              have h4 : D.p (D.lay i₀) ≤ (D.δ + 2) * D.p (D.lay i₀) :=
                Nat.le_mul_of_pos_left _ (by omega)
              have h5 : D.p (D.lay i₀) < (D.δ + 2) * D.p (D.lay i₀) := by
                have : 2 * D.p (D.lay i₀) ≤ (D.δ + 2) * D.p (D.lay i₀) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              omega
            rw [ite_eq_right hnot, mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      · have hcl : D.lay c.1.1 = D.lay c.1.2 + 1 := c.2
        have hzero : v2 c.1.1 = 0 ∨ v2 c.1.2 = 0 := by
          by_contra hcon
          rw [not_or] at hcon
          obtain ⟨hA, hB⟩ := hcon
          have hA' : c.1.1 = i₀ ∨ c.1.1 = j₀ := by
            by_contra h; exact hA (by simp [hv2, h])
          have hB' : c.1.2 = i₀ ∨ c.1.2 = j₀ := by
            by_contra h; exact hB (by simp [hv2, h])
          rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB'
          · rw [hA', hB'] at hcl; omega
          · rw [hA', hB'] at hcl; omega
          · exact hc (Subtype.ext (Prod.ext hA' hB'))
          · rw [hA', hB'] at hcl; omega
        have hne : Pi.single (M := fun _ : D.Corner => ℝ) (⟨(j₀, i₀), hc₀⟩ : D.Corner) (1 : ℝ) c
            = 0 := Pi.single_eq_of_ne hc _
        rcases hzero with hz | hz
        · rw [D.upoly_eq_zero hz]
          simp [hne]
        · rw [D.upoly_eq_zero hz]
          simp [hne]
    have h3 := hT hk0 hkP v2
    rw [hsplit2, hηall, zero_add, h2] at h3
    have e' : ((0 : D.J → ℝ × ℝ), ((0 : D.EtaIdx → ℝ),
          κ • Pi.single (M := fun _ : D.Corner => ℝ) (⟨(j₀, i₀), hc₀⟩ : D.Corner) (1 : ℝ)))
        = κ • (((0 : D.J → ℝ × ℝ), ((0 : D.EtaIdx → ℝ),
          Pi.single (M := fun _ : D.Corner => ℝ) (⟨(j₀, i₀), hc₀⟩ : D.Corner) (1 : ℝ))) : D.Fiber) := by
      simp
    rw [e', map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_left hκ0
  have hωall : ∀ c : D.Corner → ℝ, f (0, (0, c)) = 0 := by
    let g : (D.Corner → ℝ) →ₗ[ℝ] ℝ :=
      f.comp ((LinearMap.inr ℝ (D.J → ℝ × ℝ) D.Qspace).comp
        (LinearMap.inr ℝ (D.EtaIdx → ℝ) (D.Corner → ℝ)))
    have hg : g = 0 := by
      refine LinearMap.pi_ext fun i x => ?_
      have hx : Pi.single (M := fun _ : D.Corner => ℝ) i x
          = x • Pi.single (M := fun _ : D.Corner => ℝ) i (1 : ℝ) := by
        rw [← Pi.single_smul]; simp
      rw [hx, map_smul]
      have : g (Pi.single i 1) = 0 := hω i
      rw [this]
      simp
    intro c
    exact DFunLike.congr_fun hg c
  have hq : ∀ q : D.Qspace, f (0, q) = 0 := fun q => by
    rw [show q = (q.1, q.2) from rfl, hsplit2, hηall, hωall, add_zero]
  -- now `f` sees the `v`-parts only, and Step 1 applies
  have hν : f.comp (LinearMap.inl ℝ (D.J → ℝ × ℝ) D.Qspace) = 0 := by
    refine D.step1 hb _ fun w hw => ?_
    have h1 := hsplit (word D.frozenCoeff w b)
    rw [hf w hw, hq, add_zero] at h1
    exact h1.symm
  refine LinearMap.ext fun x => ?_
  rw [hsplit x, hq, add_zero]
  exact DFunLike.congr_fun hν x.1

end FrozenData

end ConservationLaws
