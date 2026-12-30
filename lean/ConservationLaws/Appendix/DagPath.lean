/-
Modules of value zero are paths (remark after Definition `dag-def:module`,
sections/appendix/h-dag.tex).

For a private module `(B, u, t)`: `val(B) = 0` exactly when `B` is a path
`u → b_1 → ⋯ → b_L → t`, that is, `B = {b_1, …, b_L}` with distinct `b_i` and
`E(B) = {u → b_1, b_1 → b_2, …, b_{L-1} → b_L, b_L → t}`.

Proof of the nontrivial direction. Choose one antecedent `f(b)` of every `b ∈ B` and an
antecedent `b₀ ∈ B` of `t`. The edges `f(b) → b` and `b₀ → t` are `|B| + 1` distinct edges of
`E(B)`; if `val(B) = 0` they are all of `E(B)`. So every neuron of `B` has the single antecedent
`f(b)` and `b₀` is the only antecedent of `t` in `B`. Following a path from `b ∈ B` to `t` inside
`B` backwards shows `b = f^m(b₀)` with `lev(b) + m = lev(b₀)`. Hence `B` is the chain
`b₀, f(b₀), …, f^{L-1}(b₀)` with `L = lev(b₀)`, and `f(f^{L-1}(b₀)) = u`.
-/
import ConservationLaws.PrivateModule

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Appendix

namespace DagPath

open scoped Classical
open Finset Graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The edges of the path `u → b_0 → ⋯ → b_L → t`. -/
noncomputable def pathEdges (u t : V) {L : ℕ} (b : Fin (L + 1) → V) : Finset (V × V) :=
  insert (u, b 0) (insert (b (Fin.last L), t) (univ.image fun i : Fin L => (b i.castSucc, b i.succ)))

theorem card_pathEdges_le (u t : V) {L : ℕ} (b : Fin (L + 1) → V) :
    (pathEdges u t b).card ≤ L + 2 := by
  unfold pathEdges
  refine (card_insert_le _ _).trans ?_
  have h1 := card_insert_le (b (Fin.last L), t)
    (univ.image fun i : Fin L => (b i.castSucc, b i.succ))
  have h2 := card_image_le (s := (univ : Finset (Fin L)))
    (f := fun i : Fin L => (b i.castSucc, b i.succ))
  rw [card_univ, Fintype.card_fin] at h2
  omega

/-- **`val(B) = 0` exactly when `B` is a path `u → b_1 → ⋯ → b_L → t`** (remark after
Definition `dag-def:module`): `B` is the set of the distinct vertices `b_0, …, b_L` and `E(B)`
consists of the edges `u → b_0`, `b_i → b_{i+1}` and `b_L → t`. -/
theorem val_eq_zero_iff {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t) :
    G.val B = 0 ↔ ∃ (L : ℕ) (b : Fin (L + 1) → V), Function.Injective b ∧
      B = univ.image b ∧ G.moduleEdges B = pathEdges u t b := by
  constructor
  swap
  · rintro ⟨L, b, hinj, hB, hE⟩
    have h1 := M.card_add_one_add_val
    have hc : B.card = L + 1 := by
      rw [hB, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    rw [hE, hc] at h1
    have := card_pathEdges_le u t b
    omega
  intro hval
  -- one antecedent of every neuron of `B`, and one antecedent of `t` in `B`
  choose! f hf using fun b (hb : b ∈ B) => (M.hidden b hb).1
  obtain ⟨b₀, hb₀, hb₀t⟩ := M.exists_adj_exit
  set S := insert (b₀, t) (B.image fun b => (f b, b)) with hS
  have hinj : Set.InjOn (fun b => (f b, b)) (B : Set V) := fun b _ b' _ h =>
    (Prod.ext_iff.mp h).2
  have hnot : (b₀, t) ∉ B.image fun b => (f b, b) := by
    intro h
    obtain ⟨b, hb, hbe⟩ := mem_image.mp h
    have e : b = t := (Prod.ext_iff.mp hbe).2
    exact M.exit_notMem (e ▸ hb)
  have hsub : S ⊆ G.moduleEdges B := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact mem_moduleEdges.mpr ⟨hb₀t, Or.inl hb₀⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      exact mem_moduleEdges.mpr ⟨hf b hb, Or.inr hb⟩
  have hcardS : S.card = B.card + 1 := by
    rw [hS, card_insert_of_notMem hnot, card_image_of_injOn hinj]
  have hSE : S = G.moduleEdges B := by
    refine eq_of_subset_of_card_le hsub ?_
    have := M.card_add_one_add_val
    omega
  -- every neuron of `B` has the single antecedent `f b`
  have hant : ∀ c ∈ B, ∀ a, G.adj a c → a = f c := by
    intro c hc a hac
    have : (a, c) ∈ S := hSE ▸ mem_moduleEdges.mpr ⟨hac, Or.inr hc⟩
    rcases mem_insert.mp this with h | h
    · have e : c = t := (Prod.ext_iff.mp h).2
      exact absurd (e ▸ hc) M.exit_notMem
    · obtain ⟨b, -, hbe⟩ := mem_image.mp h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hbe
      simp only at h1 h2
      rw [← h1, h2]
  -- `b₀` is the only antecedent of `t` in `B`
  have hexit : ∀ b ∈ B, G.adj b t → b = b₀ := by
    intro b hb hbt
    have : (b, t) ∈ S := hSE ▸ mem_moduleEdges.mpr ⟨hbt, Or.inl hb⟩
    rcases mem_insert.mp this with h | h
    · exact (Prod.ext_iff.mp h).1
    · obtain ⟨c, hc, hce⟩ := mem_image.mp h
      have : c = t := (Prod.ext_iff.mp hce).2
      exact absurd (this ▸ hc) M.exit_notMem
  -- every neuron of `B` is `f^m b₀` with `lev b + m = lev b₀`
  have hchain : ∀ a ∈ B, ∃ m, f^[m] b₀ = a ∧ M.lev a + m = M.lev b₀ := by
    have key : ∀ a c n, G.PathThrough B a c n → c = t → a ∈ B →
        ∃ m, f^[m] b₀ = a ∧ M.lev a + m = M.lev b₀ := by
      intro a c n h
      induction h with
      | edge h =>
        rintro rfl ha
        exact ⟨0, (hexit _ ha h).symm, by rw [hexit _ ha h]; rfl⟩
      | @cons a b' c n h hb' _ ih =>
        rintro rfl ha
        obtain ⟨m, hm, hlev⟩ := ih rfl hb'
        have e : a = f b' := hant b' hb' a h
        refine ⟨m + 1, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hm, e]
        · have := M.lev_eq_of_adj hb' h
          omega
    intro a ha
    obtain ⟨m, hm⟩ := M.exists_path_to_exit ha
    exact key a t m hm rfl ha
  -- the iterates `f^k b₀` with `k < lev b₀` lie in `B` and have level `lev b₀ - k`
  have hlevels : ∀ k, k + 1 ≤ M.lev b₀ → f^[k] b₀ ∈ B ∧ M.lev (f^[k] b₀) = M.lev b₀ - k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hb₀, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hcB, hclev⟩ := ih (by omega)
      have hadj := hf _ hcB
      have h1 := M.lev_eq_of_adj hcB hadj
      rw [Function.iterate_succ_apply']
      have hfc : f (f^[k] b₀) ∈ B := by
        by_contra hn
        rw [M.lev_of_notMem hn] at h1
        omega
      exact ⟨hfc, by omega⟩
  have hN := M.one_le_lev hb₀
  set L := M.lev b₀ - 1 with hL
  let b : Fin (L + 1) → V := fun i => f^[L - i] b₀
  have hbB : ∀ i, b i ∈ B := fun i => (hlevels (L - i) (by omega)).1
  have hblev : ∀ i : Fin (L + 1), M.lev (b i) = i + 1 := fun i => by
    have := (hlevels (L - i) (by omega)).2
    have hi := i.isLt
    simp only [b]
    omega
  have hbinj : Function.Injective b := by
    intro i j h
    have := hblev i
    rw [h, hblev j] at this
    exact Fin.ext (by omega)
  have hBim : B = univ.image b := by
    ext c
    constructor
    · intro hc
      obtain ⟨m, hm, hlev⟩ := hchain c hc
      have h1 := M.one_le_lev hc
      refine mem_image.mpr ⟨⟨L - m, by omega⟩, mem_univ _, ?_⟩
      simp only [b]
      rw [← hm]
      congr 1
      omega
    · intro hc
      obtain ⟨i, -, rfl⟩ := mem_image.mp hc
      exact hbB i
  -- the antecedents along the chain
  have hf0 : f (b 0) = u := by
    rcases M.ant _ (hbB 0) _ (hf _ (hbB 0)) with h | h
    · have h1 := M.lev_eq_of_adj (hbB 0) (hf _ (hbB 0))
      have h2 := M.one_le_lev h
      have h3 := hblev 0
      simp only [Fin.val_zero] at h3
      omega
    · exact h
  have hfs : ∀ i : Fin L, f (b i.succ) = b i.castSucc := by
    intro i
    simp only [b]
    rw [← Function.iterate_succ_apply' f]
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc]
    have := i.isLt
    omega
  have hlast : b (Fin.last L) = b₀ := by
    simp only [b, Fin.val_last, Nat.sub_self, Function.iterate_zero, id_eq]
  refine ⟨L, b, hbinj, hBim, ?_⟩
  rw [← hSE, hS, hBim, image_image, pathEdges, hlast]
  ext e
  simp only [mem_image, mem_univ, true_and, Function.comp_apply, mem_insert]
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inr (Or.inl h)
    · cases i using Fin.cases with
      | zero => left; rw [hf0]
      | succ i => right; right; exact ⟨i, by rw [hfs]⟩
  · rintro (rfl | h | ⟨i, rfl⟩)
    · exact Or.inr ⟨0, by rw [hf0]⟩
    · exact Or.inl h
    · exact Or.inr ⟨i.succ, by rw [hfs]⟩

end DagPath

end Appendix

end ConservationLaws
