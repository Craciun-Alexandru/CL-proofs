/-
The layered sub-networks `N_ℓ` of the proof of Theorem `dag-thm:outskip`
(sections/appendix/h-dag.tex).

For `1 ≤ ℓ ≤ h - 1` let `A_ℓ` be the set of neurons of layer `ℓ` with an edge to the output
(`outSkip.rows`; for `ℓ = h - 1` the whole layer). The network
`N_ℓ = (d_0, …, d_{ℓ-1}, |A_ℓ|, 1)` (`outSkip.subWidth`) is embedded into `G` by `outSkip.emb`:
the layers `0, …, ℓ - 1` identically, the layer `ℓ` onto `A_ℓ`, and the output onto the output.
This embedding is not an induced subgraph (the output of `G` has further antecedents), but the
hidden neurons of `N_ℓ` receive all their edges from `N_ℓ`.
-/
import ConservationLaws.OutSkip

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ConservationLaws

open scoped Classical
open Finset

variable {h : ℕ}

namespace outSkip

/-- The layer `ℓ < h` as a layer of `G`. -/
def lay (ℓ : Fin h) : Fin (h + 1) := ⟨ℓ.val, by omega⟩

variable {d : Fin (h + 1) → ℕ} (A : LayeredVertex d → Prop) (hA : ∀ a, A a → a.1.val + 2 ≤ h)
  (hlast : d (Fin.last h) = 1)

/-- `A_ℓ`: the neurons of layer `ℓ` with an edge to the output. -/
noncomputable def rows (A : LayeredVertex d → Prop) (hA : ∀ a, A a → a.1.val + 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (ℓ : Fin h) : Finset (Fin (d (lay ℓ))) :=
  Finset.univ.filter fun k => (outSkip d A hA).adj ⟨lay ℓ, k⟩ (skipLayered.outV hlast)

/-- The widths `(d_0, …, d_{ℓ-1}, |A_ℓ|, 1)` of `N_ℓ`. -/
noncomputable def subWidth (A : LayeredVertex d → Prop) (hA : ∀ a, A a → a.1.val + 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (ℓ : Fin h) : Fin (ℓ.val + 2) → ℕ := fun j =>
  if hj : j.val < ℓ.val then d ⟨j.val, by omega⟩
  else if j.val = ℓ.val then (rows A hA hlast ℓ).card else 1

theorem subWidth_of_lt (ℓ : Fin h) {j : Fin (ℓ.val + 2)} (hj : j.val < ℓ.val) :
    subWidth A hA hlast ℓ j = d ⟨j.val, by omega⟩ := by
  simp only [subWidth, dif_pos hj]

theorem subWidth_of_eq (ℓ : Fin h) {j : Fin (ℓ.val + 2)} (hj : j.val = ℓ.val) :
    subWidth A hA hlast ℓ j = (rows A hA hlast ℓ).card := by
  simp only [subWidth, dif_neg (show ¬ j.val < ℓ.val by omega), if_pos hj]

theorem subWidth_of_gt (ℓ : Fin h) {j : Fin (ℓ.val + 2)} (hj : ℓ.val < j.val) :
    subWidth A hA hlast ℓ j = 1 := by
  simp only [subWidth, dif_neg (show ¬ j.val < ℓ.val by omega),
    if_neg (show ¬ j.val = ℓ.val by omega)]

theorem subWidth_pos (hd : ∀ ℓ, 0 < d ℓ) (ℓ : Fin h) (hne : (rows A hA hlast ℓ).Nonempty)
    (j : Fin (ℓ.val + 2)) : 0 < subWidth A hA hlast ℓ j := by
  rcases lt_trichotomy j.val ℓ.val with h1 | h1 | h1
  · rw [subWidth_of_lt A hA hlast ℓ h1]; exact hd _
  · rw [subWidth_of_eq A hA hlast ℓ h1]; exact hne.card_pos
  · rw [subWidth_of_gt A hA hlast ℓ h1]; exact Nat.one_pos

/-- The embedding of `N_ℓ` into `G`. -/
noncomputable def emb (A : LayeredVertex d → Prop) (hA : ∀ a, A a → a.1.val + 2 ≤ h)
    (hlast : d (Fin.last h) = 1) (ℓ : Fin h) (v : LayeredVertex (subWidth A hA hlast ℓ)) : LayeredVertex d :=
  if hj : v.1.val < ℓ.val then
    ⟨⟨v.1.val, by omega⟩, ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (subWidth_of_lt A hA hlast ℓ hj)⟩⟩
  else if hj' : v.1.val = ℓ.val then
    ⟨lay ℓ, ((rows A hA hlast ℓ).equivFin.symm
      ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (subWidth_of_eq A hA hlast ℓ hj')⟩).1⟩
  else skipLayered.outV hlast

variable {A hA hlast}

theorem emb_fst_of_le {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : v.1.val ≤ ℓ.val) : (emb A hA hlast ℓ v).1.val = v.1.val := by
  unfold emb
  split_ifs with h1 h2
  · rfl
  · simp [lay, h2]
  · omega

theorem emb_of_gt {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : ℓ.val < v.1.val) : emb A hA hlast ℓ v = skipLayered.outV hlast := by
  unfold emb
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem emb_fst_of_gt {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : ℓ.val < v.1.val) : (emb A hA hlast ℓ v).1.val = h := by
  rw [emb_of_gt hv]; simp [skipLayered.outV]

theorem emb_snd_of_lt {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : v.1.val < ℓ.val) : (emb A hA hlast ℓ v).2.val = v.2.val := by
  unfold emb
  rw [dif_pos hv]

theorem emb_of_eq {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : v.1.val = ℓ.val) :
    emb A hA hlast ℓ v = ⟨lay ℓ, ((rows A hA hlast ℓ).equivFin.symm
      ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (subWidth_of_eq A hA hlast ℓ hv)⟩).1⟩ := by
  unfold emb
  rw [dif_neg (by omega), dif_pos hv]

theorem adj_emb_out {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : v.1.val = ℓ.val) :
    (outSkip d A hA).adj (emb A hA hlast ℓ v) (skipLayered.outV hlast) := by
  rw [emb_of_eq hv]
  have := ((rows A hA hlast ℓ).equivFin.symm
    ⟨v.2.val, lt_of_lt_of_eq v.2.isLt (subWidth_of_eq A hA hlast ℓ hv)⟩).2
  exact (Finset.mem_filter.mp this).2

theorem snd_eq_zero_of_gt {ℓ : Fin h} {v : LayeredVertex (subWidth A hA hlast ℓ)}
    (hv : ℓ.val < v.1.val) : v.2.val = 0 := by
  have h1 := v.2.isLt
  have h2 := subWidth_of_gt A hA hlast ℓ hv
  omega

theorem emb_injective (ℓ : Fin h) : Function.Injective (emb A hA hlast ℓ) := by
  intro v w hvw
  have hl : v.1.val = w.1.val := by
    have e : (emb A hA hlast ℓ v).1.val = (emb A hA hlast ℓ w).1.val := by rw [hvw]
    have hv := v.1.isLt
    have hw := w.1.isLt
    have hℓ := ℓ.isLt
    by_cases h1 : v.1.val ≤ ℓ.val <;> by_cases h2 : w.1.val ≤ ℓ.val
    · rwa [emb_fst_of_le h1, emb_fst_of_le h2] at e
    · rw [emb_fst_of_le h1, emb_fst_of_gt (by omega)] at e; omega
    · rw [emb_fst_of_gt (by omega), emb_fst_of_le h2] at e; omega
    · omega
  refine layered.lv_ext (Fin.ext hl) ?_
  rcases lt_trichotomy v.1.val ℓ.val with h1 | h1 | h1
  · have e : (emb A hA hlast ℓ v).2.val = (emb A hA hlast ℓ w).2.val := by rw [hvw]
    rwa [emb_snd_of_lt h1, emb_snd_of_lt (by omega)] at e
  · rw [emb_of_eq h1, emb_of_eq (by omega)] at hvw
    have e := eq_of_heq (Sigma.mk.inj_iff.mp hvw).2
    have e2 := (rows A hA hlast ℓ).equivFin.symm.injective (Subtype.ext e)
    exact congrArg Fin.val e2
  · rw [snd_eq_zero_of_gt h1, snd_eq_zero_of_gt (by omega)]

/-- The output of `N_ℓ`. -/
noncomputable def outN (ℓ : Fin h) : LayeredVertex (subWidth A hA hlast ℓ) :=
  ⟨Fin.last (ℓ.val + 1), ⟨0, by rw [subWidth_of_gt A hA hlast ℓ (by simp)]; exact Nat.one_pos⟩⟩

theorem emb_outN (ℓ : Fin h) : emb A hA hlast ℓ (outN ℓ) = skipLayered.outV hlast :=
  emb_of_gt (by simp [outN])

/-- Every vertex of `G` in a layer below `ℓ`, and every vertex of `A_ℓ`, comes from `N_ℓ`. -/
theorem exists_emb_eq (ℓ : Fin h) (a : LayeredVertex d)
    (ha : a.1.val < ℓ.val ∨
      (a.1.val = ℓ.val ∧ (outSkip d A hA).adj a (skipLayered.outV hlast))) :
    ∃ a', emb A hA hlast ℓ a' = a ∧ a'.1.val = a.1.val := by
  rcases ha with ha | ⟨ha, hadj⟩
  · refine ⟨⟨⟨a.1.val, by omega⟩, ⟨a.2.val, ?_⟩⟩, ?_, rfl⟩
    · rw [subWidth_of_lt A hA hlast ℓ ha]; exact a.2.isLt
    · refine layered.lv_ext (Fin.ext ?_) ?_
      · rw [emb_fst_of_le (by simp only; omega)]
      · rw [emb_snd_of_lt (by simp only; omega)]
  · obtain ⟨ℓ', k⟩ := a
    simp only at ha
    have hℓ' : ℓ' = lay ℓ := Fin.ext ha
    subst hℓ'
    have hk : k ∈ rows A hA hlast ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    refine ⟨⟨⟨ℓ.val, by omega⟩, ⟨((rows A hA hlast ℓ).equivFin ⟨k, hk⟩).val, ?_⟩⟩, ?_, rfl⟩
    · rw [subWidth_of_eq A hA hlast ℓ rfl]; exact ((rows A hA hlast ℓ).equivFin ⟨k, hk⟩).isLt
    · rw [emb_of_eq rfl]
      have e2 : ∀ i : Fin (rows A hA hlast ℓ).card, i = (rows A hA hlast ℓ).equivFin ⟨k, hk⟩ →
          ((rows A hA hlast ℓ).equivFin.symm i).1 = k := by
        rintro i rfl; simp
      exact congrArg (Sigma.mk (lay ℓ)) (e2 _ (Fin.ext rfl))

end outSkip

end ConservationLaws
