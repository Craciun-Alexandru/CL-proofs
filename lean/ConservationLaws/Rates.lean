/-
Rates: long words see the frozen system.
Paper: Section `app-m-sec:rate` (sections/appendix/e-monomial-proof.tex), Lemma
`app-m-lem:leading` and Proposition `app-m-prop:rate`.

Setting: smooth vector fields `X k` on `E₁` and smooth maps `Y k : E₁ × E₂ → E₂`, `k ∈ I`. For a
number `T` the fields `Z^T_k = (X_k, T Y_k)` on `E₁ × E₂` are `rateField X Y T k`, and the
*frozen fields* at `θ` are `frozen Y θ k = Y_k(θ, ·)` on `E₂`.

* `word_rateField` (Lemma `app-m-lem:leading`, in the form which is proved by induction in the
  paper): for a sequence `w` of length `n ≥ 1` there are smooth maps `R_0, …, R_{n-1}`,
  independent of `T`, with `Z^T_w(θ, b) = (X_w(θ), ∑_{j<n} T^{j+1} R_j(θ, b))` for all `T`, and
  `R_{n-1}(θ, ·)` is the word `w` in the frozen fields at `θ`, for every `θ`.
* `rate` (Proposition `app-m-prop:rate`).

Differences from the paper: the fields `X k` are defined on all of `E₁` (the paper allows an
open subset `U`), and the index set `I` is arbitrary.
-/
import ConservationLaws.FieldLemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Topology ContDiff
open Set Module VectorField Filter

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {I : Type*}

/-- The field `Z^T_k = (X_k, T Y_k)` on `E₁ × E₂` (`app-m-sec:rate`). -/
def rateField (X : I → E₁ → E₁) (Y : I → E₁ × E₂ → E₂) (T : ℝ) (k : I) :
    E₁ × E₂ → E₁ × E₂ :=
  fun p => (X k p.1, T • Y k p)

/-- The frozen field `F_k = Y_k(θ, ·)` on `E₂` (`app-m-sec:rate`). -/
def frozen (Y : I → E₁ × E₂ → E₂) (θ : E₁) (k : I) : E₂ → E₂ := fun b => Y k (θ, b)

theorem contDiff_rateField {X : I → E₁ → E₁} {Y : I → E₁ × E₂ → E₂}
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hY : ∀ k, ContDiff ℝ ∞ (Y k)) (T : ℝ) (k : I) :
    ContDiff ℝ ∞ (rateField X Y T k) :=
  ((hX k).comp contDiff_fst).prodMk ((hY k).const_smul T)

theorem contDiff_frozen {Y : I → E₁ × E₂ → E₂} (hY : ∀ k, ContDiff ℝ ∞ (Y k)) (θ : E₁) (k : I) :
    ContDiff ℝ ∞ (frozen Y θ k) :=
  (hY k).comp (contDiff_const.prodMk contDiff_id)

/-- The partial derivative in the second variable. -/
theorem fderiv_comp_prodMk_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E₁ × E₂ → G} (hf : Differentiable ℝ f) (θ : E₁) (b v : E₂) :
    fderiv ℝ (fun b => f (θ, b)) b v = fderiv ℝ f (θ, b) (0, v) := by
  have h : HasFDerivAt (fun b : E₂ => f (θ, b))
      ((fderiv ℝ f (θ, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) b :=
    (hf (θ, b)).hasFDerivAt.comp b (hasFDerivAt_prodMk_right θ b)
  rw [h.fderiv]
  simp

section leading

variable {X : I → E₁ → E₁} {Y : I → E₁ × E₂ → E₂} (hX : ∀ k, ContDiff ℝ ∞ (X k))
  (hY : ∀ k, ContDiff ℝ ∞ (Y k))
include hX hY

/-- **Lemma `app-m-lem:leading`**, in the form proved by induction in the paper. For a sequence
`w` of length `n ≥ 1` there are smooth maps `R_j : E₁ × E₂ → E₂`, which do not depend on `T`,
such that for all `T` and all `(θ, b)`

`Z^T_w(θ, b) = (X_w(θ), ∑_{j < n} T^{j+1} R_j(θ, b))`,

and for every `θ` the map `R_{n-1}(θ, ·)` is the word `w` in the frozen fields `Y_k(θ, ·)`. -/
theorem word_rateField {w : List I} (hw : w ≠ []) :
    ∃ R : ℕ → E₁ × E₂ → E₂, (∀ j, ContDiff ℝ ∞ (R j)) ∧
      (∀ θ, (fun b => R (w.length - 1) (θ, b)) = word (frozen Y θ) w) ∧
      ∀ (T : ℝ) (p : E₁ × E₂), word (rateField X Y T) w p
        = (word X w p.1, ∑ j ∈ Finset.range w.length, T ^ (j + 1) • R j p) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons k w ih =>
    cases w with
    | nil =>
      refine ⟨fun _ => Y k, fun _ => hY k, fun θ => rfl, fun T p => ?_⟩
      simp [rateField]
    | cons k' w =>
      obtain ⟨R, hR, hRtop, hRw⟩ := ih (by simp)
      set w₁ := k' :: w with hw₁
      set n := w₁.length with hn
      have hn1 : 1 ≤ n := by simp [hn, hw₁]
      have hXw : ContDiff ℝ ∞ (word X w₁) := contDiff_word hX w₁
      -- the three kinds of terms
      let A : ℕ → E₁ × E₂ → E₂ := fun j p => fderiv ℝ (R j) p (X k p.1, 0)
      let C : E₁ × E₂ → E₂ := fun p => fderiv ℝ (Y k) p (word X w₁ p.1, 0)
      let D : ℕ → E₁ × E₂ → E₂ := fun j p =>
        fderiv ℝ (R j) p (0, Y k p) - fderiv ℝ (Y k) p (0, R j p)
      have hfd : ∀ {f : E₁ × E₂ → E₂}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fderiv ℝ f) :=
        fun hf => hf.fderiv_right (by simp)
      have hA : ∀ j, ContDiff ℝ ∞ (A j) := fun j =>
        (hfd (hR j)).clm_apply (((hX k).comp contDiff_fst).prodMk contDiff_const)
      have hC : ContDiff ℝ ∞ C :=
        (hfd (hY k)).clm_apply ((hXw.comp contDiff_fst).prodMk contDiff_const)
      have hD : ∀ j, ContDiff ℝ ∞ (D j) := fun j =>
        ((hfd (hR j)).clm_apply (contDiff_const.prodMk (hY k))).sub
          ((hfd (hY k)).clm_apply (contDiff_const.prodMk (hR j)))
      refine ⟨fun j => (if j < n then A j else 0) - (if j = 0 then C else 0)
        + (if 1 ≤ j then D (j - 1) else 0), fun j => ?_, fun θ => ?_, fun T p => ?_⟩
      · refine ContDiff.add (ContDiff.sub ?_ ?_) ?_
        · split_ifs
          · exact hA j
          · exact contDiff_const
        · split_ifs
          · exact hC
          · exact contDiff_const
        · split_ifs
          · exact hD (j - 1)
          · exact contDiff_const
      · -- the top coefficient is the bracket of the frozen fields
        have hlen : (k :: w₁).length - 1 = n := by simp [hn]
        rw [hlen, word_cons _ k (by simp [hw₁]), ← hRtop θ]
        funext b
        have h1 : ¬ n < n := lt_irrefl n
        have h2 : ¬ n = 0 := by omega
        have hfr : frozen Y θ k = fun b => Y k (θ, b) := rfl
        simp only [h1, h2, hn1, ite_false, ite_true, Pi.add_apply, Pi.zero_apply,
          sub_zero, zero_add, D, lieBracket_eq, hfr]
        rw [fderiv_comp_prodMk_left (hR _).differentiable_top,
          fderiv_comp_prodMk_left (hY k).differentiable_top]
      · -- the bracket
        have hQ : ContDiff ℝ ∞ fun p : E₁ × E₂ => ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p :=
          ContDiff.sum fun j _ => (hR j).const_smul _
        have hword : word (rateField X Y T) w₁
            = fun p : E₁ × E₂ => (word X w₁ p.1, ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p) :=
          funext fun p => hRw T p
        rw [word_cons _ k (by simp [hw₁]), word_cons _ k (by simp [hw₁]), hword]
        have hbr := lieBracket_prod (A := X k) (B := word X w₁) (P := fun p => T • Y k p)
          (Q := fun p => ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p) (hX k).differentiable_top
          hXw.differentiable_top ((hY k).const_smul T).differentiable_top hQ.differentiable_top p
        have hrf : rateField X Y T k = fun p : E₁ × E₂ => (X k p.1, T • Y k p) := rfl
        rw [hrf, hbr]
        refine Prod.ext rfl ?_
        show fderiv ℝ (fun p : E₁ × E₂ => ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p) p
              (X k p.1, T • Y k p)
            - fderiv ℝ (fun p => T • Y k p) p
              (word X w₁ p.1, ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p)
          = ∑ j ∈ Finset.range (n + 1), T ^ (j + 1) •
              (((if j < n then A j else 0) - (if j = 0 then C else 0)
                + (if 1 ≤ j then D (j - 1) else 0)) p)
        have hdQ : fderiv ℝ (fun p : E₁ × E₂ => ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p) p
            = ∑ j ∈ Finset.range n, T ^ (j + 1) • fderiv ℝ (R j) p := by
          exact (HasFDerivAt.fun_sum fun j _ =>
            ((hR j).differentiable_top p).hasFDerivAt.const_smul (T ^ (j + 1))).fderiv
        have hdY : fderiv ℝ (fun p => T • Y k p) p = T • fderiv ℝ (Y k) p :=
          (((hY k).differentiable_top p).hasFDerivAt.const_smul T).fderiv
        have e1 : (X k p.1, T • Y k p) = (X k p.1, (0 : E₂)) + T • ((0 : E₁), Y k p) := by
          simp
        have e2 : (word X w₁ p.1, ∑ j ∈ Finset.range n, T ^ (j + 1) • R j p)
            = (word X w₁ p.1, (0 : E₂))
              + ∑ j ∈ Finset.range n, T ^ (j + 1) • ((0 : E₁), R j p) := by
          refine Prod.ext ?_ ?_
          · simp [Prod.fst_sum]
          · simp [Prod.snd_sum]
        -- the three sums on the right-hand side
        have s1 : ∑ j ∈ Finset.range (n + 1), T ^ (j + 1) • (if j < n then A j else 0) p
            = ∑ j ∈ Finset.range n, T ^ (j + 1) • A j p := by
          rw [Finset.sum_range_succ]
          simp only [lt_irrefl, ite_false, Pi.zero_apply, smul_zero, add_zero]
          exact Finset.sum_congr rfl fun j hj => by
            simp [Finset.mem_range.mp hj]
        have s2 : ∑ j ∈ Finset.range (n + 1), T ^ (j + 1) • (if j = 0 then C else 0) p
            = T • C p := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
        have s3 : ∑ j ∈ Finset.range (n + 1), T ^ (j + 1) • (if 1 ≤ j then D (j - 1) else 0) p
            = ∑ j ∈ Finset.range n, T ^ (j + 2) • D j p := by
          rw [Finset.sum_range_succ']
          simp
        simp only [Pi.add_apply, Pi.sub_apply, smul_add, smul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        rw [s1, s2, s3, hdQ, hdY, e1, e2]
        simp only [sum_apply, smul_apply, map_add, map_smul, map_sum, A, C, D, smul_sub,
          Finset.sum_sub_distrib]
        have t1 : T • ∑ j ∈ Finset.range n, T ^ (j + 1) • (fderiv ℝ (R j) p) ((0 : E₁), Y k p)
            = ∑ j ∈ Finset.range n, T ^ (j + 2) • (fderiv ℝ (R j) p) ((0 : E₁), Y k p) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← pow_succ']
        have t2 : ∑ j ∈ Finset.range n, T ^ (j + 1) • T • (fderiv ℝ (Y k) p) ((0 : E₁), R j p)
            = ∑ j ∈ Finset.range n, T ^ (j + 2) • (fderiv ℝ (Y k) p) ((0 : E₁), R j p) :=
          Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← pow_succ]
        rw [t1, t2]
        abel

/-- **Lemma `app-m-lem:leading`** as stated in the paper, at a fixed `θ`:
`Z^T_w(θ, b) = (X_w(θ), T^n F_w(b) + ∑_{j=1}^{n-1} T^j R_{w,j}(b))` with vectors `R_{w,j}(b)`
which do not depend on `T`, where `F_w` is the word in the frozen fields at `θ`. -/
theorem word_rateField_apply {w : List I} (hw : w ≠ []) (θ : E₁) :
    ∃ r : ℕ → E₂ → E₂, ∀ (T : ℝ) (b : E₂), word (rateField X Y T) w (θ, b)
      = (word X w θ, T ^ w.length • word (frozen Y θ) w b
          + ∑ j ∈ Finset.range (w.length - 1), T ^ (j + 1) • r j b) := by
  obtain ⟨R, -, hRtop, hRw⟩ := word_rateField hX hY hw
  refine ⟨fun j b => R j (θ, b), fun T b => ?_⟩
  have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
  rw [hRw T (θ, b), ← hRtop θ]
  refine Prod.ext rfl ?_
  obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
  simp only [hm, Finset.sum_range_succ, Nat.add_sub_cancel]
  abel

end leading

/-! ### Proposition `app-m-prop:rate` -/

/-- `T^{j+1} / T^n → 0` for `j + 1 < n`, and it is `1` for `j + 1 = n`. -/
theorem tendsto_inv_pow_smul_sum (n : ℕ) (hn : 1 ≤ n) (c : ℕ → E₂) :
    Tendsto (fun T : ℝ => (T ^ n)⁻¹ • ∑ j ∈ Finset.range n, T ^ (j + 1) • c j) atTop
      (𝓝 (c (n - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Finset.sum_range_succ, smul_add, Nat.add_sub_cancel, Finset.smul_sum, smul_smul]
  have h1 : Tendsto (fun T : ℝ => ∑ j ∈ Finset.range m, ((T ^ (m + 1))⁻¹ * T ^ (j + 1)) • c j)
      atTop (𝓝 (∑ j ∈ Finset.range m, (0 : ℝ) • c j)) := by
    refine tendsto_finsetSum _ fun j hj => Tendsto.smul_const ?_ _
    have := tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (p := j + 1) (q := m + 1)
      (by have := Finset.mem_range.mp hj; omega)
    refine this.congr fun T => ?_
    rw [div_eq_inv_mul]
  have h2 : Tendsto (fun T : ℝ => ((T ^ (m + 1))⁻¹ * T ^ (m + 1)) • c m) atTop (𝓝 (c m)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [inv_mul_cancel₀ (pow_ne_zero _ hT.ne'), one_smul]
  have := h1.add h2
  simpa using this

theorem tendsto_inv_pow_smul_sum_of_lt {n n' : ℕ} (h : n' < n) (c : ℕ → E₂) :
    Tendsto (fun T : ℝ => (T ^ n)⁻¹ • ∑ j ∈ Finset.range n', T ^ (j + 1) • c j) atTop
      (𝓝 0) := by
  simp only [Finset.smul_sum, smul_smul]
  have h1 : Tendsto (fun T : ℝ => ∑ j ∈ Finset.range n', ((T ^ n)⁻¹ * T ^ (j + 1)) • c j)
      atTop (𝓝 (∑ j ∈ Finset.range n', (0 : ℝ) • c j)) := by
    refine tendsto_finsetSum _ fun j hj => Tendsto.smul_const ?_ _
    have := tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (p := j + 1) (q := n)
      (by have := Finset.mem_range.mp hj; omega)
    refine this.congr fun T => ?_
    rw [div_eq_inv_mul]
  simpa using h1

/-- **Proposition `app-m-prop:rate` (Rates).** Let `m ≥ 0`, and assume that

(a) the values `X_w(θ_*)` of the words of length at most `m` span `ev_{θ_*} Lie{X_k}`, and this
    space has dimension `K₀`;
(b) the values `F_w(b_*)` of the words of length greater than `m` in the frozen fields
    `F_k = Y_k(θ_*, ·)` span `E₂`.

Then, for all sufficiently large `T`, the Lie algebra generated by the fields
`Z^T_k = (X_k, T Y_k)` has dimension at least `K₀ + dim E₂` at the point `(θ_*, b_*)`. -/
theorem rate [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] {X : I → E₁ → E₁}
    {Y : I → E₁ × E₂ → E₂} (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hY : ∀ k, ContDiff ℝ ∞ (Y k))
    {m K₀ : ℕ} {θs : E₁} {bs : E₂}
    (ha : lieEval X θs
      ≤ Submodule.span ℝ {v | ∃ w : List I, w ≠ [] ∧ w.length ≤ m ∧ word X w θs = v})
    (haK : finrank ℝ (lieEval X θs) = K₀)
    (hb : Submodule.span ℝ {v | ∃ w : List I, m < w.length ∧ word (frozen Y θs) w bs = v} = ⊤) :
    ∀ᶠ T : ℝ in atTop, K₀ + finrank ℝ E₂ ≤ lieDim (rateField X Y T) (θs, bs) := by
  classical
  -- a basis of `ev Lie{X_k}` consisting of values of short words
  set S : Set E₁ := {v | ∃ w : List I, w ≠ [] ∧ w.length ≤ m ∧ word X w θs = v} with hS
  have hSle : Submodule.span ℝ S ≤ lieEval X θs := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, -, rfl⟩
    exact (lieSpan_word X hw).mem_lieEval θs
  have hSeq : Submodule.span ℝ S = lieEval X θs := le_antisymm hSle ha
  obtain ⟨β, hβsub, hβspan, hβli⟩ := exists_linearIndependent ℝ S
  have : Fintype β := hβli.setFinite.fintype
  have hβcard : Fintype.card β = K₀ := by
    have h1 := finrank_span_eq_card hβli
    rw [Subtype.range_coe, hβspan, hSeq, haK] at h1
    exact h1.symm
  choose wa hwa_ne hwa_len hwa using fun a : β => hβsub a.2
  -- a basis of `E₂` consisting of values of long words in the frozen fields
  set S' : Set E₂ := {v | ∃ w : List I, m < w.length ∧ word (frozen Y θs) w bs = v} with hS'
  obtain ⟨β', hβ'sub, hβ'span, hβ'li⟩ := exists_linearIndependent ℝ S'
  have : Fintype β' := hβ'li.setFinite.fintype
  have hβ'card : Fintype.card β' = finrank ℝ E₂ := by
    have h1 := finrank_span_eq_card hβ'li
    rw [Subtype.range_coe, hβ'span, hb, finrank_top] at h1
    exact h1.symm
  choose we hwe_len hwe using fun e : β' => hβ'sub e.2
  have hwe_ne : ∀ e, we e ≠ [] := fun e h => by have := hwe_len e; rw [h] at this; simp at this
  -- the coefficients `c_{ea}`
  have hmem : ∀ e : β', word X (we e) θs ∈ Submodule.span ℝ (range fun a : β => word X (wa a) θs) := by
    intro e
    have h1 : word X (we e) θs ∈ lieEval X θs := (lieSpan_word X (hwe_ne e)).mem_lieEval θs
    have h2 : (range fun a : β => word X (wa a) θs) = β := by
      have : (fun a : β => word X (wa a) θs) = fun a : β => (a : E₁) := funext hwa
      rw [this, Subtype.range_coe]
    rw [h2, hβspan, hSeq]
    exact h1
  choose c hc using fun e => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem e)
  -- the leading terms
  choose Ra hRa using fun a : β => word_rateField_apply hX hY (hwa_ne a) θs
  choose Re hRe using fun e : β' => word_rateField_apply hX hY (hwe_ne e) θs
  -- the vectors `V_e`, divided by `T^{n_e}`
  let u : ℝ → β' → E₁ × E₂ := fun T e => (T ^ (we e).length)⁻¹ •
    (word (rateField X Y T) (we e) (θs, bs)
      - ∑ a, c e a • word (rateField X Y T) (wa a) (θs, bs))
  have hu1 : ∀ T e, (u T e).1 = 0 := by
    intro T e
    simp only [u, hRa, hRe, Prod.smul_fst, Prod.fst_sub, Prod.fst_sum]
    rw [hc e, sub_self, smul_zero]
  have hu2 : Tendsto (fun T => fun e => (u T e).2) atTop (𝓝 fun e : β' => (e : E₂)) := by
    refine tendsto_pi_nhds.mpr fun e => ?_
    simp only [u, hRa, hRe, Prod.smul_snd, Prod.snd_sub, Prod.snd_sum, smul_sub, smul_add,
      Finset.smul_sum (s := Finset.univ)]
    have hne : 1 ≤ (we e).length := List.length_pos_iff.mpr (hwe_ne e)
    have t1 : Tendsto (fun T : ℝ => (T ^ (we e).length)⁻¹ •
        T ^ (we e).length • word (frozen Y θs) (we e) bs) atTop (𝓝 (e : E₂)) := by
      rw [hwe e]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hT.ne'), one_smul]
    have t2 : Tendsto (fun T : ℝ => (T ^ (we e).length)⁻¹ •
        ∑ j ∈ Finset.range ((we e).length - 1), T ^ (j + 1) • Re e j bs) atTop (𝓝 0) :=
      tendsto_inv_pow_smul_sum_of_lt (by omega) _
    have t3 : ∀ a : β, Tendsto (fun T : ℝ => (T ^ (we e).length)⁻¹ • c e a •
        (T ^ (wa a).length • word (frozen Y θs) (wa a) bs
          + ∑ j ∈ Finset.range ((wa a).length - 1), T ^ (j + 1) • Ra a j bs)) atTop (𝓝 0) := by
      intro a
      have hlt : (wa a).length < (we e).length := lt_of_le_of_lt (hwa_len a) (hwe_len e)
      have hna : 1 ≤ (wa a).length := List.length_pos_iff.mpr (hwa_ne a)
      have s1 : Tendsto (fun T : ℝ => (T ^ (we e).length)⁻¹ •
          ∑ j ∈ Finset.range (wa a).length, T ^ (j + 1) •
            (if j + 1 = (wa a).length then word (frozen Y θs) (wa a) bs else Ra a j bs))
          atTop (𝓝 0) := tendsto_inv_pow_smul_sum_of_lt hlt _
      have s2 := s1.const_smul (c e a)
      rw [smul_zero] at s2
      refine s2.congr fun T => ?_
      rw [smul_comm (c e a)]
      congr 2
      obtain ⟨q, hq⟩ : ∃ q, (wa a).length = q + 1 := ⟨(wa a).length - 1, by omega⟩
      rw [hq, Finset.sum_range_succ, Nat.add_sub_cancel, add_comm]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun j hj => by
          have := Finset.mem_range.mp hj
          have hne : j ≠ q := by omega
          simp [hne]
    have t4 := (t1.add t2).sub (tendsto_finsetSum Finset.univ fun a _ => t3 a)
    simp only [Finset.sum_const_zero, add_zero, sub_zero, smul_add] at t4
    exact t4
  have hli : ∀ᶠ T in atTop, LinearIndependent ℝ fun e : β' => (u T e).2 := by
    have h0 : LinearIndependent ℝ fun e : β' => (e : E₂) := hβ'li
    exact hu2.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)
  filter_upwards [hli] with T hT
  -- the `K₀ + dim E₂` independent vectors
  let z : β → E₁ × E₂ := fun a => word (rateField X Y T) (wa a) (θs, bs)
  have hz1 : ∀ a, (z a).1 = (a : E₁) := fun a => by simp only [z, hRa, hwa]
  have hzli : LinearIndependent ℝ z := by
    refine LinearIndependent.of_comp (LinearMap.fst ℝ E₁ E₂) ?_
    have : (LinearMap.fst ℝ E₁ E₂) ∘ z = fun a : β => (a : E₁) := funext hz1
    rw [this]; exact hβli
  have huli : LinearIndependent ℝ (u T) :=
    LinearIndependent.of_comp (LinearMap.snd ℝ E₁ E₂) hT
  have hdisj : Disjoint (Submodule.span ℝ (range z)) (Submodule.span ℝ (range (u T))) := by
    rw [Submodule.disjoint_def]
    intro x hxz hxu
    have hx1 : x.1 = 0 := by
      have : Submodule.span ℝ (range (u T)) ≤ LinearMap.ker (LinearMap.fst ℝ E₁ E₂) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨e, rfl⟩
        exact hu1 T e
      exact this hxu
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxz
    have h0 : ∑ a, α a • (a : E₁) = 0 := by
      rw [← hx1, Prod.fst_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [Prod.smul_fst, hz1]
    have hα := (Fintype.linearIndependent_iff.mp hβli) α h0
    simp [hα]
  have hall := hzli.sum_type huli hdisj
  have hspan : Submodule.span ℝ (range (Sum.elim z (u T))) ≤ lieEval (rateField X Y T) (θs, bs) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a | e, rfl⟩
    · exact (lieSpan_word _ (hwa_ne a)).mem_lieEval _
    · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun a _ => ?_))
      · exact (lieSpan_word _ (hwe_ne e)).mem_lieEval _
      · exact Submodule.smul_mem _ _ ((lieSpan_word _ (hwa_ne a)).mem_lieEval _)
  have hfin := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hall, Fintype.card_sum, hβcard, hβ'card] at hfin
  exact hfin

end ConservationLaws
