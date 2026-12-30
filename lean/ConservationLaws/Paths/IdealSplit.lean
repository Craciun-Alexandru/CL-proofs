/-
The ideal `𝔞` of the tail algebra in the induction step of the chain lemma (Section `an-rad`,
lemma "Each scalar chain for this `M` has full generic Lie rank"; blueprint
blueprint `paths`, B4, "Notation", Lemma B4.1), for three smooth fields `S₀, S₁, S₂`
on the tail `ℝⁿ`:

* `agen S`: the fields `ad(S₁)^j S₀`, `ad(S₁)^j S₂`; `𝔞 = Lie{agen S}` is `ad(S₁)`-stable
  (`LieSpan.bracket_S1`);
* `ghat S = (liftF S₀, H0f + liftF S₁, liftF S₂)` on `ℝ^{n+1}`: the chain fields of the next
  length, with the factors `λ^{±1}` removed;
* `liftF 𝔞 ⊆ Lie{ghat S}` (`LieSpan.liftF_ghat`), `Lie{ghat S} ⊆ ℝ·ghat₁ + liftF 𝔞`
  (`LieSpan.ghat_split`), `Lie{S} ⊆ ℝ·S₁ + 𝔞` (`LieSpan.S_split`).
-/
import ConservationLaws.Paths.LiftField

namespace ConservationLaws

namespace Paths

open VectorField
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bilinear expansion of a bracket of two combinations. -/
theorem lieBracket_combo {V₁ V₂ W₁ W₂ : E → E} (hV₁ : Differentiable ℝ V₁)
    (hV₂ : Differentiable ℝ V₂) (hW₁ : Differentiable ℝ W₁) (hW₂ : Differentiable ℝ W₂)
    (a b : ℝ) :
    lieBracket ℝ (a • V₁ + V₂) (b • W₁ + W₂)
      = (a * b) • lieBracket ℝ V₁ W₁ + a • lieBracket ℝ V₁ W₂ + b • lieBracket ℝ V₂ W₁
        + lieBracket ℝ V₂ W₂ := by
  funext x
  have hW : DifferentiableAt ℝ (b • W₁ + W₂) x := ((hW₁ x).const_smul b).add (hW₂ x)
  rw [lieBracket_add_left ((hV₁ x).const_smul a) (hV₂ x), lieBracket_const_smul_left (hV₁ x),
    lieBracket_add_right ((hW₁ x).const_smul b) (hW₂ x),
    lieBracket_add_right ((hW₁ x).const_smul b) (hW₂ x),
    lieBracket_const_smul_right (hW₁ x), lieBracket_const_smul_right (hW₁ x)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
  abel

theorem LieSpan.zero {I : Type*} [Nonempty I] {B : I → E → E} : LieSpan B 0 := by
  have := (LieSpan.gen (B := B) (Classical.arbitrary I)).smul 0
  simpa using this

variable {n : ℕ} (S : Fin 3 → (Fin n → ℝ) → (Fin n → ℝ))

/-- The generators `ad(S₁)^j S₀` (`p = (false, j)`) and `ad(S₁)^j S₂` (`p = (true, j)`) of the
ideal `𝔞`. -/
noncomputable def agen (p : Bool × ℕ) : (Fin n → ℝ) → (Fin n → ℝ) :=
  (lieBracket ℝ (S 1))^[p.2] (S (if p.1 then 2 else 0))

/-- The fields `(liftF S₀, H0f + liftF S₁, liftF S₂)` on `ℝ^{n+1}`. -/
noncomputable def ghat : Fin 3 → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
  ![liftF (S 0), H0f + liftF (S 1), liftF (S 2)]

variable {S}

theorem contDiff_agen (hS : ∀ k, ContDiff ℝ ∞ (S k)) (p : Bool × ℕ) :
    ContDiff ℝ ∞ (agen S p) := by
  obtain ⟨t, j⟩ := p
  induction j with
  | zero => exact hS _
  | succ j ih =>
    simp only [agen, Function.iterate_succ_apply'] at ih ⊢
    exact (hS 1).lieBracket_vectorField ih (by simp)

theorem contDiff_ghat (hS : ∀ k, ContDiff ℝ ∞ (S k)) (k : Fin 3) : ContDiff ℝ ∞ (ghat S k) := by
  fin_cases k
  · exact contDiff_liftF (hS 0)
  · exact contDiff_H0f.add (contDiff_liftF (hS 1))
  · exact contDiff_liftF (hS 2)

theorem liftF_add (Y Z : (Fin n → ℝ) → (Fin n → ℝ)) : liftF (Y + Z) = liftF Y + liftF Z := by
  funext s; simp only [liftF_apply, Pi.add_apply, map_add]

theorem liftF_smul (c : ℝ) (Y : (Fin n → ℝ) → (Fin n → ℝ)) : liftF (c • Y) = c • liftF Y := by
  funext s; simp only [liftF_apply, Pi.smul_apply, map_smul]

theorem liftF_zero : liftF (0 : (Fin n → ℝ) → (Fin n → ℝ)) = 0 := by
  funext s; simp only [liftF_apply, Pi.zero_apply, map_zero]

/-- `𝔞` is stable under `ad(S₁)`. -/
theorem LieSpan.bracket_S1 (hS : ∀ k, ContDiff ℝ ∞ (S k)) {Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hZ : LieSpan (agen S) Z) : LieSpan (agen S) (lieBracket ℝ (S 1) Z) := by
  have hd : ∀ {Y}, LieSpan (agen S) Y → ContDiff ℝ ∞ Y := fun hY => hY.contDiff (contDiff_agen hS)
  induction hZ with
  | gen p =>
    have : lieBracket ℝ (S 1) (agen S p) = agen S (p.1, p.2 + 1) := by
      simp only [agen, Function.iterate_succ_apply']
    rw [this]; exact .gen _
  | add hY hZ ihY ihZ =>
    rw [lieBracket_add_right_fun (hd hY).differentiable_top (hd hZ).differentiable_top]
    exact ihY.add ihZ
  | smul c hY ih =>
    rw [lieBracket_smul_right_fun c (hd hY).differentiable_top]
    exact ih.smul c
  | @bracket Y Z hY hZ ihY ihZ =>
    have hJ := lieBracket_lieBracket_left (hS 1) (hd hY) (hd hZ)
    have e : lieBracket ℝ (S 1) (lieBracket ℝ Y Z)
        = lieBracket ℝ (lieBracket ℝ (S 1) Y) Z + lieBracket ℝ Y (lieBracket ℝ (S 1) Z) := by
      rw [hJ]; abel
    rw [e]
    exact (ihY.bracket hZ).add (hY.bracket ihZ)

/-- `liftF 𝔞 ⊆ Lie{ghat S}`. -/
theorem LieSpan.liftF_ghat (hS : ∀ k, ContDiff ℝ ∞ (S k)) {Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hZ : LieSpan (agen S) Z) : LieSpan (ghat S) (liftF Z) := by
  have hd : ∀ {Y}, LieSpan (agen S) Y → ContDiff ℝ ∞ Y := fun hY => hY.contDiff (contDiff_agen hS)
  induction hZ with
  | gen p =>
    obtain ⟨t, j⟩ := p
    induction j with
    | zero =>
      cases t
      · exact .gen 0
      · exact .gen 2
    | succ j ih =>
      have e : agen S (t, j + 1) = lieBracket ℝ (S 1) (agen S (t, j)) := by
        simp only [agen, Function.iterate_succ_apply']
      rw [e, ← lieBracket_G1_liftF ((hS 1).differentiable_top)
        (contDiff_agen hS _).differentiable_top]
      exact (LieSpan.gen 1).bracket ih
  | add _ _ ihY ihZ => rw [liftF_add]; exact ihY.add ihZ
  | smul c _ ih => rw [liftF_smul]; exact ih.smul c
  | bracket hY hZ ihY ihZ =>
    rw [← lieBracket_liftF (hd hY).differentiable_top (hd hZ).differentiable_top]
    exact ihY.bracket ihZ

/-- `Lie{ghat S} ⊆ ℝ·ghat₁ + liftF 𝔞`. -/
theorem LieSpan.ghat_split (hS : ∀ k, ContDiff ℝ ∞ (S k))
    {Y : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hY : LieSpan (ghat S) Y) :
    ∃ (c : ℝ) (Z : (Fin n → ℝ) → (Fin n → ℝ)), LieSpan (agen S) Z ∧ Y = c • ghat S 1 + liftF Z := by
  have hd : ∀ {Y}, LieSpan (agen S) Y → ContDiff ℝ ∞ Y := fun hY => hY.contDiff (contDiff_agen hS)
  have hG1 : Differentiable ℝ (ghat S 1) := (contDiff_ghat hS 1).differentiable_top
  induction hY with
  | gen k =>
    fin_cases k
    · exact ⟨0, agen S (false, 0), .gen _, by simp [ghat, agen]⟩
    · exact ⟨1, 0, LieSpan.zero, by simp [ghat, liftF_zero]⟩
    · exact ⟨0, agen S (true, 0), .gen _, by simp [ghat, agen]⟩
  | add _ _ ihY ihZ =>
    obtain ⟨c, Z, hZ, rfl⟩ := ihY
    obtain ⟨c', Z', hZ', rfl⟩ := ihZ
    refine ⟨c + c', Z + Z', hZ.add hZ', ?_⟩
    rw [liftF_add, add_smul]; abel
  | smul r _ ih =>
    obtain ⟨c, Z, hZ, rfl⟩ := ih
    exact ⟨r * c, r • Z, hZ.smul r, by rw [liftF_smul, smul_add, smul_smul]⟩
  | bracket _ _ ihY ihZ =>
    obtain ⟨c, Z, hZ, rfl⟩ := ihY
    obtain ⟨c', Z', hZ', rfl⟩ := ihZ
    have hl : ∀ {Y}, LieSpan (agen S) Y → Differentiable ℝ (liftF Y) := fun hY =>
      (contDiff_liftF (hd hY)).differentiable_top
    refine ⟨0, c • lieBracket ℝ (S 1) Z' + (-c') • lieBracket ℝ (S 1) Z + lieBracket ℝ Z Z',
      ((((LieSpan.bracket_S1 hS hZ').smul c).add ((LieSpan.bracket_S1 hS hZ).smul (-c'))).add (hZ.bracket hZ')),
      ?_⟩
    rw [lieBracket_combo hG1 (hl hZ) hG1 (hl hZ'), lieBracket_self,
      show ghat S 1 = H0f + liftF (S 1) from rfl,
      lieBracket_G1_liftF (hS 1).differentiable_top (hd hZ').differentiable_top,
      lieBracket_swap_fun (liftF Z),
      lieBracket_G1_liftF (hS 1).differentiable_top (hd hZ).differentiable_top,
      lieBracket_liftF (hd hZ).differentiable_top (hd hZ').differentiable_top,
      liftF_add, liftF_add, liftF_smul, liftF_smul]
    simp only [smul_zero, zero_smul, zero_add, smul_neg, neg_smul]

/-- `Lie{S} ⊆ ℝ·S₁ + 𝔞`. -/
theorem LieSpan.S_split (hS : ∀ k, ContDiff ℝ ∞ (S k)) {Y : (Fin n → ℝ) → (Fin n → ℝ)}
    (hY : LieSpan S Y) :
    ∃ (c : ℝ) (Z : (Fin n → ℝ) → (Fin n → ℝ)), LieSpan (agen S) Z ∧ Y = c • S 1 + Z := by
  have hd : ∀ {Y}, LieSpan (agen S) Y → ContDiff ℝ ∞ Y := fun hY => hY.contDiff (contDiff_agen hS)
  have hS1 : Differentiable ℝ (S 1) := (hS 1).differentiable_top
  induction hY with
  | gen k =>
    fin_cases k
    · exact ⟨0, agen S (false, 0), .gen _, by simp [agen]⟩
    · exact ⟨1, 0, LieSpan.zero, by simp⟩
    · exact ⟨0, agen S (true, 0), .gen _, by simp [agen]⟩
  | add _ _ ihY ihZ =>
    obtain ⟨c, Z, hZ, rfl⟩ := ihY
    obtain ⟨c', Z', hZ', rfl⟩ := ihZ
    exact ⟨c + c', Z + Z', hZ.add hZ', by rw [add_smul]; abel⟩
  | smul r _ ih =>
    obtain ⟨c, Z, hZ, rfl⟩ := ih
    exact ⟨r * c, r • Z, hZ.smul r, by rw [smul_add, smul_smul]⟩
  | bracket _ _ ihY ihZ =>
    obtain ⟨c, Z, hZ, rfl⟩ := ihY
    obtain ⟨c', Z', hZ', rfl⟩ := ihZ
    refine ⟨0, c • lieBracket ℝ (S 1) Z' + (-c') • lieBracket ℝ (S 1) Z + lieBracket ℝ Z Z',
      ((((LieSpan.bracket_S1 hS hZ').smul c).add ((LieSpan.bracket_S1 hS hZ).smul (-c'))).add (hZ.bracket hZ')),
      ?_⟩
    rw [lieBracket_combo hS1 (hd hZ).differentiable_top hS1 (hd hZ').differentiable_top,
      lieBracket_self, lieBracket_swap_fun Z (S 1)]
    simp only [smul_zero, zero_smul, zero_add, smul_neg, neg_smul]

end Paths

end ConservationLaws
