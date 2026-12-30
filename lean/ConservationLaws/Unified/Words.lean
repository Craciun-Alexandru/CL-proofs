/-
The words `(ad G_1)^l G_j` of the gradient fields of `φ_1 = y^r / r` and `φ_j = y^{r-1} z_j`.
Paper: Lemma `app-m-lem:words`.

On `ι → ℝ`, with a distinguished coordinate `y = v i₀` and another coordinate `z_j = v j`
(`i₀ ≠ j`), and an integer `r ≥ 2`, let

  `G_1 = y^{r-1} ∂_y`,  `G_j = (r-1) y^{r-2} z_j ∂_y + y^{r-1} ∂_{z_j}`.

The bracket is `VectorField.lieBracket`, `[V, W](x) = DW(x) V(x) - DV(x) W(x)`. Proved here:

* `iterate_ad_formG1`: `(ad G_1)^l G_j = α_l y^{(l+1)(r-2)} z_j ∂_y + β_l y^{(l+1)(r-2)+1} ∂_{z_j}`,
  where `α_0 = r - 1`, `α_{l+1} = (l(r-2) - 1) α_l`, `β_0 = 1`, `β_{l+1} = ((l+1)(r-2) + 1) β_l`;
* `betaSeq'_pos`, `alphaSeq_nonpos_of_odd`: `β_l > 0`, and `α_l ≤ 0` for odd `l`;
* `iterate_ad_formG1_apply_single`, `lieBracket_formGj_iterate_apply_single`,
  `alphaSeq_sub_lt_zero`: at `v_* = (y = 1, z = 0)`, `((ad G_1)^l G_j)(v_*) = β_l ∂_{z_j}` and
  `[G_j, (ad G_1)^l G_j](v_*) = (α_l - (r-1) β_l) ∂_y`, with `α_l - (r-1) β_l < 0` for odd `l`;
* `word_replicate_formG1`, `word_formG1_apply_single`: the same in terms of words.
-/
import ConservationLaws.FrozenLemmas

namespace ConservationLaws.Unified

open VectorField

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The field `a y^m z ∂_y + b y^{m+1} ∂_z`, with `y = v i₀`, `z = v j`. -/
noncomputable def shapeField (i₀ j : ι) (a b : ℝ) (m : ℕ) : (ι → ℝ) → (ι → ℝ) :=
  fun v => (a * v i₀ ^ m * v j) • Pi.single i₀ 1 + (b * v i₀ ^ (m + 1)) • Pi.single j 1

/-- The field `y^{n+1} ∂_y`. -/
noncomputable def powField (i₀ : ι) (n : ℕ) : (ι → ℝ) → (ι → ℝ) :=
  fun v => (v i₀ ^ (n + 1)) • Pi.single i₀ 1

/-- The coordinate `v ↦ v i` is linear. -/
theorem hasFDerivAt_coord (i : ι) (v : ι → ℝ) :
    HasFDerivAt (fun v : ι → ℝ => v i) (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ) v :=
  hasFDerivAt_apply i v

/-- The derivative of `a y^m z ∂_y + b y^{m+1} ∂_z`. -/
theorem fderiv_shapeField (i₀ j : ι) (a b : ℝ) (m : ℕ) (v w : ι → ℝ) :
    fderiv ℝ (shapeField i₀ j a b m) v w
      = (a * ((m : ℝ) * v i₀ ^ (m - 1) * w i₀ * v j + v i₀ ^ m * w j)) • Pi.single i₀ 1
        + (b * (((m : ℝ) + 1) * v i₀ ^ m * w i₀)) • Pi.single j 1 := by
  have h : HasFDerivAt (shapeField i₀ j a b m) _ v := ((((hasFDerivAt_coord i₀ v).pow m).const_mul a).mul (hasFDerivAt_coord j v)).smul_const
    (Pi.single i₀ 1 : ι → ℝ) |>.add
    ((((hasFDerivAt_coord i₀ v).pow (m + 1)).const_mul b).smul_const (Pi.single j 1 : ι → ℝ))
  rw [h.fderiv]
  ext k
  simp [Pi.single_apply]
  split_ifs <;> ring

/-- The derivative of `y^{n+1} ∂_y`. -/
theorem fderiv_powField (i₀ : ι) (n : ℕ) (v w : ι → ℝ) :
    fderiv ℝ (powField i₀ n) v w = (((n : ℝ) + 1) * v i₀ ^ n * w i₀) • Pi.single i₀ 1 := by
  have h : HasFDerivAt (powField i₀ n) _ v :=
    ((hasFDerivAt_coord i₀ v).pow (n + 1)).smul_const (Pi.single i₀ 1 : ι → ℝ)
  rw [h.fderiv]
  ext k
  simp [Pi.single_apply]

/-- `[y^{n+1} ∂_y, a y^m z ∂_y + b y^{m+1} ∂_z]
= a (m - n - 1) y^{m+n} z ∂_y + b (m + 1) y^{m+n+1} ∂_z`. -/
theorem lieBracket_powField_shapeField {i₀ j : ι} (hij : i₀ ≠ j) (n : ℕ) (a b : ℝ) (m : ℕ) :
    lieBracket ℝ (powField i₀ n) (shapeField i₀ j a b m)
      = shapeField i₀ j (a * ((m : ℝ) - n - 1)) (b * ((m : ℝ) + 1)) (m + n) := by
  funext v
  rw [lieBracket_eq]
  dsimp only
  rw [fderiv_shapeField, fderiv_powField]
  ext k
  rcases m with _ | m
  · simp [shapeField, powField, Pi.single_apply, hij, Ne.symm hij]
    split_ifs <;> ring
  · simp [shapeField, powField, Pi.single_apply, hij, Ne.symm hij]
    split_ifs <;> ring

/-- The bracket of two fields `a y^m z ∂_y + b y^{m+1} ∂_z` at the point `(y = 1, z = 0)`. -/
theorem lieBracket_shapeField_shapeField_apply {i₀ j : ι} (hij : i₀ ≠ j) (a b a' b' : ℝ)
    (m m' : ℕ) :
    lieBracket ℝ (shapeField i₀ j a b m) (shapeField i₀ j a' b' m') (Pi.single i₀ 1)
      = (b * a' - b' * a) • Pi.single i₀ 1 := by
  rw [lieBracket_eq]
  dsimp only
  rw [fderiv_shapeField, fderiv_shapeField]
  ext k
  simp [shapeField, Pi.single_apply, hij, Ne.symm hij]
  split_ifs <;> ring

/-- `G_1 = y^{r-1} ∂_y`, with `y = v i₀`. -/
noncomputable def formG1 (r : ℕ) (i₀ : ι) : (ι → ℝ) → (ι → ℝ) :=
  fun v => (v i₀ ^ (r - 1)) • Pi.single i₀ 1

/-- `G_j = (r-1) y^{r-2} z_j ∂_y + y^{r-1} ∂_{z_j}`, with `y = v i₀`, `z_j = v j`. -/
noncomputable def formGj (r : ℕ) (i₀ j : ι) : (ι → ℝ) → (ι → ℝ) :=
  fun v => (((r : ℝ) - 1) * v i₀ ^ (r - 2) * v j) • Pi.single i₀ 1
    + (v i₀ ^ (r - 1)) • Pi.single j 1

/-- The coefficients `α_0 = r - 1`, `α_{l+1} = (l(r-2) - 1) α_l`. -/
def alphaSeq (r : ℕ) : ℕ → ℝ
  | 0 => (r : ℝ) - 1
  | l + 1 => ((l : ℝ) * ((r : ℝ) - 2) - 1) * alphaSeq r l

/-- The coefficients `β_0 = 1`, `β_{l+1} = ((l+1)(r-2) + 1) β_l`. -/
def betaSeq' (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => (((l : ℝ) + 1) * ((r : ℝ) - 2) + 1) * betaSeq' r l

/-- `G_1` for `r = s + 2` is `y^{s+1} ∂_y`. -/
theorem formG1_eq (r : ℕ) (i₀ : ι) : formG1 (r + 2) i₀ = powField i₀ r := by
  funext v
  simp [formG1, powField]

/-- `G_j` for `r = s + 2` is `(s+1) y^s z_j ∂_y + y^{s+1} ∂_{z_j}`. -/
theorem formGj_eq (r : ℕ) (i₀ j : ι) :
    formGj (r + 2) i₀ j = shapeField i₀ j ((r : ℝ) + 1) 1 r := by
  funext v
  simp only [formGj, shapeField]
  push_cast
  congr 2
  · ring
  · simp

/-- `(ad G_1)^l G_j` for `r = s + 2`, as a field `a y^m z ∂_y + b y^{m+1} ∂_z`. -/
theorem iterate_ad_formG1_eq_shapeField {i₀ j : ι} (hij : i₀ ≠ j) (r l : ℕ) :
    (fun Z => lieBracket ℝ (formG1 (r + 2) i₀) Z)^[l] (formGj (r + 2) i₀ j)
      = shapeField i₀ j (alphaSeq (r + 2) l) (betaSeq' (r + 2) l) ((l + 1) * r) := by
  rw [formG1_eq, formGj_eq]
  induction l with
  | zero =>
    simp only [Function.iterate_zero, id, alphaSeq, betaSeq', zero_add, one_mul]
    congr 1
    push_cast
    ring
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, lieBracket_powField_shapeField hij]
    simp only [alphaSeq, betaSeq']
    push_cast
    congr 1
    · ring
    · ring
    · ring

/-- **Lemma `app-m-lem:words`, the formula**: for `r ≥ 2`,
`(ad G_1)^l G_j = α_l y^{(l+1)(r-2)} z_j ∂_y + β_l y^{(l+1)(r-2)+1} ∂_{z_j}`. -/
theorem iterate_ad_formG1 {r : ℕ} (hr : 2 ≤ r) {i₀ j : ι} (hij : i₀ ≠ j) (l : ℕ)
    (v : ι → ℝ) :
    (fun Z => lieBracket ℝ (formG1 r i₀) Z)^[l] (formGj r i₀ j) v
      = (alphaSeq r l * v i₀ ^ ((l + 1) * (r - 2)) * v j) • Pi.single i₀ 1
        + (betaSeq' r l * v i₀ ^ ((l + 1) * (r - 2) + 1)) • Pi.single j 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  rw [iterate_ad_formG1_eq_shapeField hij]
  simp [shapeField]

/-- `β_l > 0`. -/
theorem betaSeq'_pos {r : ℕ} (hr : 2 ≤ r) (l : ℕ) : 0 < betaSeq' r l := by
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  induction l with
  | zero => simp [betaSeq']
  | succ l ih =>
    rw [betaSeq']
    have : (0 : ℝ) ≤ ((l : ℝ) + 1) * ((r : ℝ) - 2) := by
      apply mul_nonneg <;> [positivity; linarith]
    positivity

/-- For `r = 2`, `α_l = (-1)^l`. -/
theorem alphaSeq_two (l : ℕ) : alphaSeq 2 l = (-1) ^ l := by
  induction l with
  | zero => norm_num [alphaSeq]
  | succ l ih => rw [alphaSeq, ih, pow_succ]; push_cast; ring

/-- For `r ≥ 3`, `α_l ≤ 0` for every `l ≥ 1`. -/
theorem alphaSeq_succ_nonpos {r : ℕ} (hr : 3 ≤ r) (l : ℕ) : alphaSeq r (l + 1) ≤ 0 := by
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  induction l with
  | zero => simp only [alphaSeq]; push_cast; nlinarith
  | succ l ih =>
    rw [alphaSeq]
    have : (0 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) * ((r : ℝ) - 2) - 1 := by
      push_cast
      nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    exact mul_nonpos_of_nonneg_of_nonpos this ih

/-- For odd `l`, `α_l ≤ 0` (`α_l = (-1)^l` for `r = 2`; for `r ≥ 3`, `α_1 = -(r-1)` and the
later factors `l(r-2) - 1` are nonnegative). -/
theorem alphaSeq_nonpos_of_odd {r : ℕ} (hr : 2 ≤ r) {l : ℕ} (hl : Odd l) :
    alphaSeq r l ≤ 0 := by
  rcases Nat.eq_or_lt_of_le hr with h | h
  · subst h
    rw [alphaSeq_two, hl.neg_one_pow]
    norm_num
  · obtain ⟨k, rfl⟩ := hl
    exact alphaSeq_succ_nonpos h (2 * k)

/-- **Lemma `app-m-lem:words`, the first value**: at `v_* = (y = 1, z = 0)`,
`((ad G_1)^l G_j)(v_*) = β_l ∂_{z_j}`. -/
theorem iterate_ad_formG1_apply_single {r : ℕ} (hr : 2 ≤ r) {i₀ j : ι} (hij : i₀ ≠ j)
    (l : ℕ) :
    (fun Z => lieBracket ℝ (formG1 r i₀) Z)^[l] (formGj r i₀ j) (Pi.single i₀ 1)
      = betaSeq' r l • Pi.single j 1 := by
  rw [iterate_ad_formG1 hr hij]
  simp [Ne.symm hij]

/-- **Lemma `app-m-lem:words`, the second value**: at `v_* = (y = 1, z = 0)`,
`[G_j, (ad G_1)^l G_j](v_*) = (α_l - (r-1) β_l) ∂_y`. -/
theorem lieBracket_formGj_iterate_apply_single {r : ℕ} (hr : 2 ≤ r) {i₀ j : ι}
    (hij : i₀ ≠ j) (l : ℕ) :
    lieBracket ℝ (formGj r i₀ j)
        ((fun Z => lieBracket ℝ (formG1 r i₀) Z)^[l] (formGj r i₀ j)) (Pi.single i₀ 1)
      = (alphaSeq r l - ((r : ℝ) - 1) * betaSeq' r l) • Pi.single i₀ 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  rw [iterate_ad_formG1_eq_shapeField hij, formGj_eq,
    lieBracket_shapeField_shapeField_apply hij]
  congr 1
  push_cast
  ring

/-- **Lemma `app-m-lem:words`, the sign**: for odd `l`, `α_l - (r-1) β_l < 0`. -/
theorem alphaSeq_sub_lt_zero {r : ℕ} (hr : 2 ≤ r) {l : ℕ} (hl : Odd l) :
    alphaSeq r l - ((r : ℝ) - 1) * betaSeq' r l < 0 := by
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have := alphaSeq_nonpos_of_odd hr hl
  have := betaSeq'_pos hr l
  have : 0 < ((r : ℝ) - 1) * betaSeq' r l := mul_pos (by linarith) this
  linarith

/-! ### The same statements in terms of words -/

/-- For a family `B` with `B false = G_1`, `B true = G_j`, the word `(false, …, false, true)`
with `l` letters `false` is `(ad G_1)^l G_j`. -/
theorem word_replicate_formG1 {r : ℕ} {i₀ j : ι} {B : Bool → (ι → ℝ) → (ι → ℝ)}
    (hB0 : B false = formG1 r i₀) (hB1 : B true = formGj r i₀ j) (l : ℕ) :
    word B (List.replicate l false ++ [true])
      = (fun Z => lieBracket ℝ (formG1 r i₀) Z)^[l] (formGj r i₀ j) := by
  rw [word_replicate_append, hB0, hB1]

/-- **Lemma `app-m-lem:words`, the values, for words**: at `v_* = (y = 1, z = 0)`, the word
`w_l = (ad G_1)^l G_j` takes the value `β_l ∂_{z_j}`, and `[G_j, w_l]` the value
`(α_l - (r-1) β_l) ∂_y`. -/
theorem word_formG1_apply_single {r : ℕ} (hr : 2 ≤ r) {i₀ j : ι} (hij : i₀ ≠ j)
    {B : Bool → (ι → ℝ) → (ι → ℝ)} (hB0 : B false = formG1 r i₀)
    (hB1 : B true = formGj r i₀ j) (l : ℕ) :
    word B (List.replicate l false ++ [true]) (Pi.single i₀ 1)
        = betaSeq' r l • Pi.single j 1 ∧
      word B (true :: (List.replicate l false ++ [true])) (Pi.single i₀ 1)
        = (alphaSeq r l - ((r : ℝ) - 1) * betaSeq' r l) • Pi.single i₀ 1 := by
  refine ⟨?_, ?_⟩
  · rw [word_replicate_formG1 hB0 hB1, iterate_ad_formG1_apply_single hr hij]
  · rw [word_cons B true (by simp), word_replicate_formG1 hB0 hB1, hB1,
      lieBracket_formGj_iterate_apply_single hr hij]

end ConservationLaws.Unified
