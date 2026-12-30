/-
The end of the proof of the lemma on the words `(ad G_1)^l G_j`: on `m` weighted copies of
`ℝ^n`, the evaluation of the Lie algebra at the point `(v_*, …, v_*)` is everything.
Paper: Appendix D, "End of the proof" (after Lemma `app-m-lem:words`).

Let `r ≥ 2`, let `ι` (of cardinality `n ≥ 2`) contain the index `i₀` of the coordinate `y`, and
let `G_{i₀} = G_1 = y^{r-1} ∂_y` and `G_j` (`j ≠ i₀`) be the fields of
`ConservationLaws.Unified.Words`. For distinct positive reals `t_1, …, t_m` consider on
`(ℝ^n)^m` the fields `F_j(y) = (t_i G_j(y_i))_i`.

* `word_weighted`: an `l`-fold word in the `F_j` is `(t_i^l W(y_i))_i`, where `W` is the same
  word in the `G_j`;
* `lieEval_formF_eq_top`: at `y_* = (v_*, …, v_*)`, `v_* = (y = 1, z = 0)`, the values of the
  words `(ad F_1)^l F_j` and `[F_j, (ad F_1)^l F_j]`, `l` odd, are the vectors
  `β_l (t_i^{l+1} e_j)_i` and `(α_l - (r-1) β_l) (t_i^{l+2} e_{i₀})_i`, with nonzero
  coefficients; the matrices `(t_i^{l+1})` and `(t_i^{l+2})` are Vandermonde matrices in the
  numbers `t_i²` with rows multiplied by `t_i²` and `t_i³`, so these vectors span `(ℝ^n)^m`.
-/
import ConservationLaws.Unified.Words
import ConservationLaws.Poly.Diagonal

namespace ConservationLaws.Unified

open VectorField
open scoped ContDiff

set_option linter.unusedSectionVars false

/-! ### Weighted copies of a family of fields -/

section weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type*} {m : ℕ}

/-- The fields `F_k(y) = (t_i G_k(y_i))_i` on `m` copies of `E`. -/
def weighted (t : Fin m → ℝ) (G : J → E → E) : J → (Fin m → E) → (Fin m → E) :=
  fun k y i => t i • G k (y i)

/-- **Words in weighted copies**: a word of length `l ≥ 1` in the fields `(t_i G_k(y_i))_i` is
`(t_i^l W(y_i))_i`, where `W` is the same word in the `G_k`. -/
theorem word_weighted (t : Fin m → ℝ) {G : J → E → E} (hG : ∀ k, ContDiff ℝ ∞ (G k))
    {w : List J} (hw : w ≠ []) :
    word (weighted t G) w = fun y i => t i ^ w.length • word G w (y i) := by
  suffices h : word (weighted t G) w = diagField fun i => t i ^ w.length • word G w by
    rw [h]; rfl
  induction w with
  | nil => exact absurd rfl hw
  | cons k w ih =>
    cases w with
    | nil =>
      funext y i
      simp [weighted, diagField]
    | cons k' w =>
      have hW := contDiff_word hG (k' :: w)
      have hk : weighted t G k = diagField fun i => t i • G k := rfl
      rw [word_cons_cons, ih (by simp), hk]
      refine (lieBracket_diagField (A := fun i => t i • G k)
        (B := fun i => t i ^ (k' :: w).length • word G (k' :: w))
        (fun i => ((hG k).const_smul (t i)).differentiable_top)
        (fun i => (hW.const_smul _).differentiable_top)).trans ?_
      rw [word_cons_cons]
      congr 1
      funext i
      rw [lieBracket_smul_left_fun _ (hG k).differentiable_top,
        lieBracket_smul_right_fun _ hW.differentiable_top, smul_smul]
      congr 1
      simp only [List.length_cons]
      ring

end weighted

/-! ### The fields `F_j` -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fields `G_j`: `G_{i₀} = G_1 = y^{r-1} ∂_y`, and `G_j` as in `formGj` for `j ≠ i₀`. -/
noncomputable def formG (r : ℕ) (i₀ : ι) (j : ι) : (ι → ℝ) → (ι → ℝ) :=
  if j = i₀ then formG1 r i₀ else formGj r i₀ j

/-- The fields `F_j(y) = (t_i G_j(y_i))_i` on `(ℝ^n)^m`. -/
noncomputable def formF (r : ℕ) (i₀ : ι) {m : ℕ} (t : Fin m → ℝ) (j : ι) :
    (Fin m → ι → ℝ) → (Fin m → ι → ℝ) := fun y i => t i • formG r i₀ j (y i)

theorem formF_eq_weighted (r : ℕ) (i₀ : ι) {m : ℕ} (t : Fin m → ℝ) :
    formF r i₀ t = weighted t (formG r i₀) := rfl

theorem contDiff_formG1 (r : ℕ) (i₀ : ι) : ContDiff ℝ ∞ (formG1 r i₀) := by
  unfold formG1
  exact ((contDiff_apply ℝ (fun _ : ι => ℝ) i₀).pow _).smul contDiff_const

theorem contDiff_formGj (r : ℕ) (i₀ j : ι) : ContDiff ℝ ∞ (formGj r i₀ j) := by
  unfold formGj
  exact ((contDiff_const.mul ((contDiff_apply ℝ (fun _ : ι => ℝ) i₀).pow _)).mul (contDiff_apply ℝ (fun _ : ι => ℝ) j)).smul
    contDiff_const |>.add (((contDiff_apply ℝ (fun _ : ι => ℝ) i₀).pow _).smul contDiff_const)

theorem contDiff_formG (r : ℕ) (i₀ j : ι) : ContDiff ℝ ∞ (formG r i₀ j) := by
  unfold formG
  split_ifs
  · exact contDiff_formG1 r i₀
  · exact contDiff_formGj r i₀ j

theorem formG_self (r : ℕ) (i₀ : ι) : formG r i₀ i₀ = formG1 r i₀ := by simp [formG]

theorem formG_of_ne {r : ℕ} {i₀ j : ι} (hij : i₀ ≠ j) : formG r i₀ j = formGj r i₀ j := by
  simp [formG, Ne.symm hij]

/-- The value at `y_* = (v_*, …, v_*)` of the word `(ad F_1)^l F_j`: `β_l (t_i^{l+1} e_j)_i`. -/
theorem word_formF_apply_single {r : ℕ} (hr : 2 ≤ r) {i₀ j : ι} (hij : i₀ ≠ j) {m : ℕ}
    (t : Fin m → ℝ) (l : ℕ) :
    word (formF r i₀ t) (List.replicate l i₀ ++ [j]) (fun _ => Pi.single i₀ 1)
      = fun i => (betaSeq' r l * t i ^ (l + 1)) • Pi.single j 1 := by
  rw [formF_eq_weighted, word_weighted t (contDiff_formG r i₀) (by simp)]
  funext i
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [word_replicate_append, formG_self, formG_of_ne hij,
    iterate_ad_formG1_apply_single hr hij, smul_smul]
  simp [mul_comm]

/-- The value at `y_* = (v_*, …, v_*)` of the word `[F_j, (ad F_1)^l F_j]`:
`(α_l - (r-1) β_l) (t_i^{l+2} e_{i₀})_i`. -/
theorem word_cons_formF_apply_single {r : ℕ} (hr : 2 ≤ r) {i₀ j : ι} (hij : i₀ ≠ j) {m : ℕ}
    (t : Fin m → ℝ) (l : ℕ) :
    word (formF r i₀ t) (j :: (List.replicate l i₀ ++ [j])) (fun _ => Pi.single i₀ 1)
      = fun i => ((alphaSeq r l - ((r : ℝ) - 1) * betaSeq' r l) * t i ^ (l + 2))
          • Pi.single i₀ 1 := by
  rw [formF_eq_weighted, word_weighted t (contDiff_formG r i₀) (by simp)]
  funext i
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [word_cons _ j (by simp), word_replicate_append, formG_self, formG_of_ne hij,
    lieBracket_formGj_iterate_apply_single hr hij, smul_smul]
  simp [mul_comm]

/-- The vectors `(a_i e_k)_i`, as a linear map of `a`. -/
noncomputable def blockMap {m : ℕ} (k : ι) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ι → ℝ) :=
  LinearMap.pi fun i => (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single k 1)

theorem blockMap_apply {m : ℕ} (k : ι) (a : Fin m → ℝ) :
    blockMap k a = fun i => a i • Pi.single k 1 := rfl

/-- **End of the proof of Lemma `app-m-lem:words`**: for `r ≥ 2`, `n ≥ 2` and distinct positive
`t_1, …, t_m`, the values at `y_* = (v_*, …, v_*)` of the Lie algebra generated by the fields
`F_j(y) = (t_i G_j(y_i))_i` span `(ℝ^n)^m`. -/
theorem lieEval_formF_eq_top {r : ℕ} (hr : 2 ≤ r) {i₀ : ι} (hn : ∃ j, j ≠ i₀) {m : ℕ}
    {t : Fin m → ℝ} (ht : Function.Injective t) (ht0 : ∀ i, 0 < t i) :
    lieEval (formF r i₀ t) (fun _ => Pi.single i₀ 1) = ⊤ := by
  set S := lieEval (formF r i₀ t) (fun _ => Pi.single i₀ 1)
  have hφ : Function.Injective fun i => t i ^ 2 := by
    intro a b h
    exact ht ((pow_left_inj₀ (ht0 a).le (ht0 b).le two_ne_zero).mp h)
  -- the block `e_k` for `k ≠ i₀`
  have hblock_ne : ∀ k, k ≠ i₀ → S.comap (blockMap k) = ⊤ := by
    intro k hk
    refine Diagonal.eq_top_of_vandermonde (fun i => t i ^ 2) (fun i => t i ^ 2) hφ
      (fun i => (pow_pos (ht0 i) 2).ne') _ fun s => ?_
    have hmem := (lieSpan_word (formF r i₀ t) (w := List.replicate (2 * s + 1) i₀ ++ [k])
      (by simp)).mem_lieEval (fun _ => Pi.single i₀ 1)
    rw [word_formF_apply_single hr (Ne.symm hk)] at hmem
    have := S.smul_mem (betaSeq' r (2 * s + 1))⁻¹ hmem
    rw [Submodule.mem_comap, blockMap_apply]
    convert this using 1
    funext i
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    field_simp [(betaSeq'_pos hr (2 * s + 1)).ne']
    ring
  -- the block `e_{i₀}`
  have hblock_self : S.comap (blockMap i₀) = ⊤ := by
    obtain ⟨j, hj⟩ := hn
    refine Diagonal.eq_top_of_vandermonde (fun i => t i ^ 2) (fun i => t i ^ 3) hφ
      (fun i => (pow_pos (ht0 i) 3).ne') _ fun s => ?_
    have hmem := (lieSpan_word (formF r i₀ t)
      (w := j :: (List.replicate (2 * s + 1) i₀ ++ [j])) (by simp)).mem_lieEval
      (fun _ => Pi.single i₀ 1)
    rw [word_cons_formF_apply_single hr (Ne.symm hj)] at hmem
    have hc := (alphaSeq_sub_lt_zero hr (l := 2 * s + 1) (by simp)).ne
    have := S.smul_mem (alphaSeq r (2 * s + 1) - ((r : ℝ) - 1) * betaSeq' r (2 * s + 1))⁻¹ hmem
    rw [Submodule.mem_comap, blockMap_apply]
    convert this using 1
    funext i
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    field_simp [hc]
    ring
  have hblock : ∀ k (a : Fin m → ℝ), blockMap k a ∈ S := by
    intro k a
    have h : S.comap (blockMap k) = ⊤ := by
      by_cases hk : k = i₀
      · subst hk; exact hblock_self
      · exact hblock_ne k hk
    have : a ∈ S.comap (blockMap k) := h ▸ Submodule.mem_top
    exact this
  rw [eq_top_iff]
  intro y _
  have hy : y = ∑ k, blockMap k (fun i => y i k) := by
    funext i k'
    simp [blockMap_apply, Finset.sum_apply, Pi.single_apply]
  rw [hy]
  exact Submodule.sum_mem _ fun k _ => hblock k _

end ConservationLaws.Unified
