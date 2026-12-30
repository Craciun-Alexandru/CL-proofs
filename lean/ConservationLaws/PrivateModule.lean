/-
Private modules of a directed acyclic graph: definition and combinatorics.
Paper: Definition `dag-def:module`
(sections/appendix/h-dag.tex, subsection "Private modules"), the remarks after it, the level
function of Lemma `dag-lem:T`, and the number `m(G)`.

A private module is a nonempty set `B` of hidden neurons with an entry `u ∉ B` and an exit
`t ∉ B` such that
(i) every antecedent of a neuron of `B` lies in `B ∪ {u}` and every successor in `B ∪ {t}`;
(ii) all directed paths from `u` to `t` through `B` have the same number of inner vertices.

Directed paths are formalized by the inductive predicate `Graph.PathThrough B a c n`: there is
a directed path from `a` to `c` with exactly `n` inner vertices, all of which lie in `B`. In
(ii) only the paths with at least one inner vertex are meant: the edge `u → t` is allowed and
is not a path through `B`.

The analytic part (the polynomial `T`, Lemma `dag-lem:T`, Proposition `dag-prop:module`) is in
`ModuleLaw.lean`.
-/
import ConservationLaws.Network
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedSectionVars false

namespace ConservationLaws

open scoped Classical
open Finset

namespace Graph

variable {V : Type*} [Fintype V] (G : Graph V)

/-- The reversed edge relation of a finite acyclic graph is well-founded: one can argue by
induction from the outputs backwards. -/
theorem acyclic_flip : WellFounded (flip G.adj) := by
  have hwf : WellFounded (Relation.TransGen G.adj) := G.acyclic.transGen
  have h1 : IsTrans V (flip (Relation.TransGen G.adj)) :=
    ⟨fun a b c hab hbc => Relation.TransGen.trans hbc hab⟩
  have h2 : Std.Irrefl (flip (Relation.TransGen G.adj)) :=
    ⟨fun a h => hwf.asymmetric a a h h⟩
  have h3 : WellFounded (flip (Relation.TransGen G.adj)) :=
    Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (r := flip (Relation.TransGen G.adj))
    (fun {a b} (h : flip G.adj a b) => Relation.TransGen.single h) h3

/-! ### Paths through a set of vertices -/

/-- `G.PathThrough B a c n`: there is a directed path from `a` to `c` with exactly `n` inner
vertices, and all inner vertices lie in `B`. -/
inductive PathThrough (B : Finset V) : V → V → ℕ → Prop
  | edge {a c : V} : G.adj a c → PathThrough B a c 0
  | cons {a b c : V} {n : ℕ} : G.adj a b → b ∈ B → PathThrough B b c n → PathThrough B a c (n + 1)

variable {G}

theorem PathThrough.snoc {B : Finset V} {a b c : V} {n : ℕ} (h : G.PathThrough B a b n)
    (hb : b ∈ B) (hbc : G.adj b c) : G.PathThrough B a c (n + 1) := by
  induction h with
  | edge h => exact .cons h hb (.edge hbc)
  | cons h hb' _ ih => exact .cons h hb' (ih hb hbc)

theorem PathThrough.append {B : Finset V} {a b c : V} {n m : ℕ} (h : G.PathThrough B a b n)
    (hb : b ∈ B) (h2 : G.PathThrough B b c m) : G.PathThrough B a c (n + m + 1) := by
  induction h with
  | edge h =>
    have := PathThrough.cons h hb h2
    simpa using this
  | @cons a b' c' n' h hb' _ ih =>
    have := PathThrough.cons h hb' (ih hb h2)
    have e : n' + 1 + m + 1 = n' + m + 1 + 1 := by omega
    rw [e]
    exact this

theorem PathThrough.transGen {B : Finset V} {a c : V} {n : ℕ} (h : G.PathThrough B a c n) :
    Relation.TransGen G.adj a c := by
  induction h with
  | edge h => exact .single h
  | cons h _ _ ih => exact .head h ih

/-- The last inner vertex of a path which starts in `B`. -/
theorem PathThrough.exists_adj_of_mem {B : Finset V} {a c : V} {n : ℕ}
    (h : G.PathThrough B a c n) (ha : a ∈ B) : ∃ b ∈ B, G.adj b c := by
  induction h with
  | edge h => exact ⟨_, ha, h⟩
  | cons _ hb _ ih => exact ih hb

variable (G)

/-! ### Private modules -/

/-- **Private module** (Definition `dag-def:module`): a nonempty set `B` of
hidden neurons with an entry `u ∉ B` and an exit `t ∉ B` such that every antecedent of a
neuron of `B` lies in `B ∪ {u}`, every successor in `B ∪ {t}`, and all directed paths from `u`
to `t` through `B` (with at least one inner vertex, all inner vertices in `B`) have the same
number of inner vertices. -/
structure IsPrivateModule (B : Finset V) (u t : V) : Prop where
  nonempty : B.Nonempty
  hidden : ∀ b ∈ B, G.IsHidden b
  entry_notMem : u ∉ B
  exit_notMem : t ∉ B
  /-- (i), antecedents -/
  ant : ∀ b ∈ B, ∀ a, G.adj a b → a ∈ B ∨ a = u
  /-- (i), successors -/
  suc : ∀ b ∈ B, ∀ c, G.adj b c → c ∈ B ∨ c = t
  /-- (ii) -/
  paths : ∀ n n', 1 ≤ n → 1 ≤ n' → G.PathThrough B u t n → G.PathThrough B u t n' → n = n'

/-- `E(B)`: the set of the edges with at least one end in `B`, as pairs of vertices. -/
noncomputable def moduleEdges (B : Finset V) : Finset (V × V) :=
  univ.filter fun e => G.adj e.1 e.2 ∧ (e.1 ∈ B ∨ e.2 ∈ B)

/-- **The value** `val(B) = |E(B)| - |B| - 1` of a module (Definition `dag-def:module`). As a
natural number; `IsPrivateModule.card_add_one_add_val` shows that nothing is truncated. -/
noncomputable def val (B : Finset V) : ℕ := (G.moduleEdges B).card - B.card - 1

variable {G}

theorem mem_moduleEdges {B : Finset V} {e : V × V} :
    e ∈ G.moduleEdges B ↔ G.adj e.1 e.2 ∧ (e.1 ∈ B ∨ e.2 ∈ B) := by
  simp [moduleEdges]

namespace IsPrivateModule

variable {B : Finset V} {u t : V} (M : G.IsPrivateModule B u t)
include M

/-- From every neuron of the module there is a path to the exit inside the module. -/
theorem exists_path_to_exit {b : V} (hb : b ∈ B) : ∃ m, G.PathThrough B b t m := by
  induction b using G.acyclic_flip.induction with
  | _ b ih =>
    obtain ⟨c, hc⟩ := (M.hidden b hb).2
    rcases M.suc b hb c hc with hcB | rfl
    · obtain ⟨m, hm⟩ := ih c hc hcB
      exact ⟨m + 1, .cons hc hcB hm⟩
    · exact ⟨0, .edge hc⟩

/-- To every neuron of the module there is a path from the entry inside the module. -/
theorem exists_path_from_entry {b : V} (hb : b ∈ B) : ∃ n, G.PathThrough B u b n := by
  induction b using G.acyclic.induction with
  | _ b ih =>
    obtain ⟨a, ha⟩ := (M.hidden b hb).1
    rcases M.ant b hb a ha with haB | rfl
    · obtain ⟨n, hn⟩ := ih a ha haB
      exact ⟨n + 1, hn.snoc haB ha⟩
    · exact ⟨0, .edge ha⟩

/-- Some neuron of the module is an antecedent of the exit. -/
theorem exists_adj_exit : ∃ b ∈ B, G.adj b t := by
  obtain ⟨b, hb⟩ := M.nonempty
  obtain ⟨m, hm⟩ := M.exists_path_to_exit hb
  exact hm.exists_adj_of_mem hb

/-- There is a path from the entry to the exit through the module. -/
theorem exists_path : ∃ n, 1 ≤ n ∧ G.PathThrough B u t n := by
  obtain ⟨b, hb⟩ := M.nonempty
  obtain ⟨n, hn⟩ := M.exists_path_from_entry hb
  obtain ⟨m, hm⟩ := M.exists_path_to_exit hb
  exact ⟨n + m + 1, by omega, hn.append hb hm⟩

/-- The entry and the exit of a module are different vertices. -/
theorem entry_ne_exit : u ≠ t := by
  rintro rfl
  obtain ⟨n, -, hn⟩ := M.exists_path
  exact G.acyclic.transGen.asymmetric u u hn.transGen hn.transGen

/-- The entry has an outgoing edge: it is an input or a hidden neuron. -/
theorem entry_not_isOutput : ¬ G.IsOutput u := by
  obtain ⟨n, -, hn⟩ := M.exists_path
  intro h
  cases hn with
  | edge h' => exact h.2 _ h'
  | cons h' _ _ => exact h.2 _ h'

/-- The exit has an incoming edge: it is a hidden neuron or an output. -/
theorem exit_not_isInput : ¬ G.IsInput t := by
  obtain ⟨b, -, hb⟩ := M.exists_adj_exit
  exact G.not_isInput_of_adj hb

/-- **The first neuron of a module has the entry as its only antecedent** (remark after
Definition `dag-def:module`). -/
theorem exists_forall_adj_eq_entry : ∃ b ∈ B, ∀ a, G.adj a b → a = u := by
  obtain ⟨b, hb, hmin⟩ := G.acyclic.has_min (B : Set V) M.nonempty
  refine ⟨b, hb, fun a ha => ?_⟩
  rcases M.ant b hb a ha with haB | rfl
  · exact absurd ha (hmin a haB)
  · rfl

/-! ### The depth and the levels -/

/-- **The depth `L`** of a module: the common number of inner vertices of the paths from the
entry to the exit through the module. -/
noncomputable def depth : ℕ := Classical.choose M.exists_path

theorem one_le_depth : 1 ≤ M.depth := (Classical.choose_spec M.exists_path).1

theorem depth_eq {n : ℕ} (hn : 1 ≤ n) (h : G.PathThrough B u t n) : n = M.depth :=
  M.paths n _ hn M.one_le_depth h (Classical.choose_spec M.exists_path).2

/-- All paths from the entry to a neuron `b` of the module have the same length. -/
theorem path_from_entry_unique {b : V} (hb : b ∈ B) {n n' : ℕ} (h : G.PathThrough B u b n)
    (h' : G.PathThrough B u b n') : n = n' := by
  obtain ⟨m, hm⟩ := M.exists_path_to_exit hb
  have := M.paths _ _ (by omega) (by omega) (h.append hb hm) (h'.append hb hm)
  omega

/-- **The level** `lev(b) ∈ {1, …, L}` of a neuron of the module (Lemma `dag-lem:T`): the
number of edges of any path from `u` to `b` inside the module. Outside of the module, in
particular at the entry, the level is `0`. -/
noncomputable def lev (v : V) : ℕ :=
  if h : v ∈ B then Classical.choose (M.exists_path_from_entry h) + 1 else 0

theorem lev_of_notMem {v : V} (hv : v ∉ B) : M.lev v = 0 := by simp [lev, hv]

theorem lev_entry : M.lev u = 0 := M.lev_of_notMem M.entry_notMem

theorem lev_eq {b : V} (hb : b ∈ B) {n : ℕ} (h : G.PathThrough B u b n) : M.lev b = n + 1 := by
  simp only [lev, hb, ↓reduceDIte]
  rw [M.path_from_entry_unique hb (Classical.choose_spec (M.exists_path_from_entry hb)) h]

/-- All antecedents of a neuron of level `ℓ` have level `ℓ - 1` (the entry has level `0`). -/
theorem lev_eq_of_adj {a b : V} (hb : b ∈ B) (hab : G.adj a b) : M.lev b = M.lev a + 1 := by
  rcases M.ant b hb a hab with haB | rfl
  · obtain ⟨n, hn⟩ := M.exists_path_from_entry haB
    rw [M.lev_eq haB hn, M.lev_eq hb (hn.snoc haB hab)]
  · rw [M.lev_entry, M.lev_eq hb (.edge hab)]

theorem one_le_lev {b : V} (hb : b ∈ B) : 1 ≤ M.lev b := by
  obtain ⟨n, hn⟩ := M.exists_path_from_entry hb
  rw [M.lev_eq hb hn]; omega

/-- All antecedents of the exit in the module have level `L`. -/
theorem lev_eq_depth {b : V} (hb : b ∈ B) (hbt : G.adj b t) : M.lev b = M.depth := by
  obtain ⟨n, hn⟩ := M.exists_path_from_entry hb
  rw [M.lev_eq hb hn]
  exact M.depth_eq (by omega) (hn.snoc hb hbt)

theorem lev_le_depth {b : V} (hb : b ∈ B) : M.lev b ≤ M.depth := by
  obtain ⟨n, hn⟩ := M.exists_path_from_entry hb
  obtain ⟨m, hm⟩ := M.exists_path_to_exit hb
  rw [M.lev_eq hb hn, ← M.depth_eq (by omega) (hn.append hb hm)]
  omega

/-! ### The value -/

/-- **`val(B) ≥ 0`** (Definition `dag-def:module`): a module has at least `|B| + 1` edges, one
edge into every neuron of `B` and one edge into the exit. -/
theorem card_add_one_le : B.card + 1 ≤ (G.moduleEdges B).card := by
  choose! f hf using fun b (hb : b ∈ B) => (M.hidden b hb).1
  obtain ⟨b₀, hb₀, hb₀t⟩ := M.exists_adj_exit
  have hinj : Set.InjOn (fun b => (f b, b)) (B : Set V) := fun b _ b' _ h => (Prod.ext_iff.mp h).2
  have hnot : (b₀, t) ∉ B.image fun b => (f b, b) := by
    intro h
    obtain ⟨b, hb, hbe⟩ := mem_image.mp h
    have e : b = t := (Prod.ext_iff.mp hbe).2
    exact M.exit_notMem (e ▸ hb)
  have hsub : insert (b₀, t) (B.image fun b => (f b, b)) ⊆ G.moduleEdges B := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact mem_moduleEdges.mpr ⟨hb₀t, Or.inl hb₀⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      exact mem_moduleEdges.mpr ⟨hf b hb, Or.inr hb⟩
  have := card_le_card hsub
  rwa [card_insert_of_notMem hnot, card_image_of_injOn hinj] at this

/-- `|E(B)| = |B| + 1 + val(B)`. -/
theorem card_add_one_add_val : B.card + 1 + G.val B = (G.moduleEdges B).card := by
  have := M.card_add_one_le
  unfold val
  omega

end IsPrivateModule

/-- **A graph in which every hidden neuron has at least two antecedents has no private
module** (remark after Definition `dag-def:module`). -/
theorem not_isPrivateModule_of_two_antecedents
    (h : ∀ v, G.IsHidden v → ∃ a a', a ≠ a' ∧ G.adj a v ∧ G.adj a' v) (B : Finset V) (u t : V) :
    ¬ G.IsPrivateModule B u t := by
  intro M
  obtain ⟨b, hb, hbu⟩ := M.exists_forall_adj_eq_entry
  obtain ⟨a, a', hne, ha, ha'⟩ := h b (M.hidden b hb)
  exact hne ((hbu a ha).trans (hbu a' ha').symm)

/-- A module with one neuron has the value `0`: it is the path `u → b → t`. -/
theorem IsPrivateModule.val_singleton {b u t : V} (M : G.IsPrivateModule {b} u t) :
    G.val {b} = 0 := by
  have hsub : G.moduleEdges {b} ⊆ {(u, b), (b, t)} := by
    intro e he
    obtain ⟨hadj, hor⟩ := mem_moduleEdges.mp he
    simp only [mem_singleton] at hor
    obtain ⟨e1, e2⟩ := e
    rcases hor with rfl | rfl
    · rcases M.suc _ (mem_singleton_self _) e2 hadj with h | rfl
      · rw [mem_singleton] at h; subst h; exact absurd hadj (G.irrefl _)
      · simp
    · rcases M.ant _ (mem_singleton_self _) e1 hadj with h | rfl
      · rw [mem_singleton] at h; subst h; exact absurd hadj (G.irrefl _)
      · simp
  have h1 := card_le_card hsub
  have h2 : ({(u, b), (b, t)} : Finset (V × V)).card ≤ 2 := card_le_two
  have h3 := M.card_add_one_add_val
  rw [card_singleton] at h3
  omega

/-- **The simplest module with value `1`** (remark after Definition `dag-def:module`): two hidden
neurons `b₁ ≠ b₂` with the single antecedent `u` and the single successor `t` form a private
module of value `1`. -/
theorem isPrivateModule_pair {b₁ b₂ u t : V} (h12 : b₁ ≠ b₂)
    (hu1 : G.adj u b₁) (hu2 : G.adj u b₂) (h1t : G.adj b₁ t) (h2t : G.adj b₂ t)
    (hant1 : ∀ a, G.adj a b₁ → a = u) (hant2 : ∀ a, G.adj a b₂ → a = u)
    (hsuc1 : ∀ c, G.adj b₁ c → c = t) (hsuc2 : ∀ c, G.adj b₂ c → c = t) :
    G.IsPrivateModule {b₁, b₂} u t ∧ G.val {b₁, b₂} = 1 := by
  have hub1 : u ≠ b₁ := fun h => G.irrefl _ (h ▸ hu1)
  have hub2 : u ≠ b₂ := fun h => G.irrefl _ (h ▸ hu2)
  have htb1 : t ≠ b₁ := fun h => G.irrefl _ (h ▸ h1t)
  have htb2 : t ≠ b₂ := fun h => G.irrefl _ (h ▸ h2t)
  have hmem : ∀ b, b ∈ ({b₁, b₂} : Finset V) ↔ b = b₁ ∨ b = b₂ := fun b => by simp
  have hutne : u ≠ t := fun h => G.acyclic.transGen.asymmetric u u
    (.head hu1 (.single (h ▸ h1t))) (.head hu1 (.single (h ▸ h1t)))
  have M : G.IsPrivateModule {b₁, b₂} u t :=
    { nonempty := ⟨b₁, by simp⟩
      hidden := fun b hb => by
        rcases (hmem b).mp hb with rfl | rfl
        · exact ⟨⟨u, hu1⟩, t, h1t⟩
        · exact ⟨⟨u, hu2⟩, t, h2t⟩
      entry_notMem := fun h => by
        rcases (hmem u).mp h with h | h
        · exact hub1 h
        · exact hub2 h
      exit_notMem := fun h => by
        rcases (hmem t).mp h with h | h
        · exact htb1 h
        · exact htb2 h
      ant := fun b hb a ha => by
        rcases (hmem b).mp hb with rfl | rfl
        · exact Or.inr (hant1 a ha)
        · exact Or.inr (hant2 a ha)
      suc := fun b hb c hc => by
        rcases (hmem b).mp hb with rfl | rfl
        · exact Or.inr (hsuc1 c hc)
        · exact Or.inr (hsuc2 c hc)
      paths := by
        have key : ∀ n, 1 ≤ n → G.PathThrough {b₁, b₂} u t n → n = 1 := by
          intro n hn h
          cases h with
          | edge _ => omega
          | @cons _ b _ n' hab hb h' =>
            cases h' with
            | edge _ => rfl
            | @cons _ c _ n'' hbc hc _ =>
              exfalso
              have hct : c = t := by
                rcases (hmem b).mp hb with rfl | rfl
                · exact hsuc1 c hbc
                · exact hsuc2 c hbc
              subst hct
              rcases (hmem c).mp hc with h | h
              · exact htb1 h
              · exact htb2 h
        intro n n' hn hn' h h'
        rw [key n hn h, key n' hn' h'] }
  refine ⟨M, ?_⟩
  have hE : G.moduleEdges {b₁, b₂} = {(u, b₁), (u, b₂), (b₁, t), (b₂, t)} := by
    ext ⟨e1, e2⟩
    rw [mem_moduleEdges]
    simp only [hmem, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hadj, (rfl | rfl) | (rfl | rfl)⟩
      · have := hsuc1 e2 hadj; subst this; simp
      · have := hsuc2 e2 hadj; subst this; simp
      · have := hant1 e1 hadj; subst this; simp
      · have := hant2 e1 hadj; subst this; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hu1, Or.inr (Or.inl rfl)⟩
      · exact ⟨hu2, Or.inr (Or.inr rfl)⟩
      · exact ⟨h1t, Or.inl (Or.inl rfl)⟩
      · exact ⟨h2t, Or.inl (Or.inr rfl)⟩
  have hcard : ({(u, b₁), (u, b₂), (b₁, t), (b₂, t)} : Finset (V × V)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [h12]
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
      exact ⟨fun h _ => hub1 h, fun h _ => hub2 h⟩
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
      exact ⟨fun _ h => h12 h, fun h _ => hub1 h, fun h _ => hub2 h⟩
  have h3 := M.card_add_one_add_val
  rw [hE, hcard, card_pair h12] at h3
  omega

/-! ### Families of modules and the number `m(G)` -/

/-- Two sets of vertices which share no edge (`E(B) ∩ E(B') = ∅`) and consist of vertices with
an incoming edge share no vertex. So "the modules pairwise share no neuron and no edge" is the
same as "the sets `E(B_i)` are pairwise disjoint". -/
theorem disjoint_of_disjoint_moduleEdges {B B' : Finset V} (hB : ∀ b ∈ B, G.IsHidden b)
    (h : Disjoint (G.moduleEdges B) (G.moduleEdges B')) : Disjoint B B' := by
  rw [Finset.disjoint_left]
  intro b hb hb'
  obtain ⟨a, ha⟩ := (hB b hb).1
  have h1 : (a, b) ∈ G.moduleEdges B := mem_moduleEdges.mpr ⟨ha, Or.inr hb⟩
  have h2 : (a, b) ∈ G.moduleEdges B' := mem_moduleEdges.mpr ⟨ha, Or.inr hb'⟩
  exact Finset.disjoint_left.mp h h1 h2

variable (G)

/-- A family of private modules which pairwise share no edge (and hence no neuron). A module is
a triple `(B, u, t)`. -/
def IsModuleFamily (F : Finset (Finset V × V × V)) : Prop :=
  (∀ M ∈ F, G.IsPrivateModule M.1 M.2.1 M.2.2) ∧
    ∀ M ∈ F, ∀ M' ∈ F, M ≠ M' → Disjoint (G.moduleEdges M.1) (G.moduleEdges M'.1)

/-- **The number `m(G)`**: the largest value of `∑_i val(B_i)` over all families of private
modules which pairwise share no neuron and no edge (`sec:dag`, after Definition
`dag-def:module`). -/
noncomputable def moduleNumber : ℕ :=
  (univ.filter fun F : Finset (Finset V × V × V) => G.IsModuleFamily F).sup
    fun F => ∑ M ∈ F, G.val M.1

variable {G}

theorem sum_val_le_moduleNumber {F : Finset (Finset V × V × V)} (hF : G.IsModuleFamily F) :
    ∑ M ∈ F, G.val M.1 ≤ G.moduleNumber :=
  Finset.le_sup (f := fun F : Finset (Finset V × V × V) => ∑ M ∈ F, G.val M.1)
    (mem_filter.mpr ⟨mem_univ _, hF⟩)

/-- The maximum in the definition of `m(G)` is attained. -/
theorem exists_isModuleFamily_eq_moduleNumber :
    ∃ F : Finset (Finset V × V × V), G.IsModuleFamily F ∧ ∑ M ∈ F, G.val M.1 = G.moduleNumber := by
  have hne : (univ.filter fun F : Finset (Finset V × V × V) => G.IsModuleFamily F).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [IsModuleFamily]⟩⟩
  obtain ⟨F, hF, hF'⟩ := Finset.exists_mem_eq_sup _ hne
    (fun F : Finset (Finset V × V × V) => ∑ M ∈ F, G.val M.1)
  exact ⟨F, (mem_filter.mp hF).2, hF'.symm⟩

/-- A single private module is a family: `val(B) ≤ m(G)`. -/
theorem IsPrivateModule.val_le_moduleNumber {B : Finset V} {u t : V}
    (M : G.IsPrivateModule B u t) : G.val B ≤ G.moduleNumber := by
  have hF : G.IsModuleFamily {(B, u, t)} := by
    refine ⟨fun M' hM' => ?_, fun M' hM' M'' hM'' hne => ?_⟩
    · rw [mem_singleton] at hM'; subst hM'; exact M
    · rw [mem_singleton] at hM' hM''; exact absurd (hM'.trans hM''.symm) hne
  simpa using sum_val_le_moduleNumber hF

/-- **If every hidden neuron has at least two antecedents, then `m(G) = 0`.** -/
theorem moduleNumber_eq_zero_of_two_antecedents
    (h : ∀ v, G.IsHidden v → ∃ a a', a ≠ a' ∧ G.adj a v ∧ G.adj a' v) : G.moduleNumber = 0 := by
  obtain ⟨F, hF, hF'⟩ := G.exists_isModuleFamily_eq_moduleNumber
  rw [← hF']
  refine Finset.sum_eq_zero fun M hM => ?_
  exact absurd (hF.1 M hM) (not_isPrivateModule_of_two_antecedents h _ _ _)

end Graph

end ConservationLaws
