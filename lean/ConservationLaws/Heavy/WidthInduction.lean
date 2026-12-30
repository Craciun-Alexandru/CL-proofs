/-
The width induction inside one depth (blueprint `polynomial-heavy` §7, the nodes `M[h, m]`).

Blueprint `polynomial-heavy`, §6 and §7 ("The induction DAG", "Two
subtleties"); paper `appendix/c2-analytic.tex`, Section `an-onepower`, "One neuron" and "Adding a
neuron".

Fix `n ≥ 2`, `c ≠ 0` and a rest `F(Z; y)` (`Z ∈ ℝ^{d₂}`). The node `M[h, m]` for this rest is
`MStmt n c F m`: for **every** column coefficient `d ≠ 0`, the column model
`⟨n, c, d, F⟩` with `m` neurons has `FR`, `(11-rat)[k]` for **every** constant field `k ⊇ ℝ`, and,
if `n = 2`, `(12-rat)[k]` for every `k`. (§7, "Two subtleties": the step `m → m + 1` uses the old
node at the coefficient `D₀ = √(c² + d²)` and over the constant field `k(Z')`; both are covered
because `MStmt` quantifies over all `d ≠ 0` and all `k`.)

* `MStmt_one`: the base `m = 1` from the one-neuron theorems (`OneNeuron.fr_one`, `r11rat`,
  `r12rat`, §6.2–6.4), from FAST, NZ (strong form) of `F` over every `k`, and from MIX of `F` at the
  multipliers `(1, d²)` in its real form (`MixReal F`); the form over `k` needed by `r11rat`,
  `r12rat` is derived here by FR→ALG (`fieldFullRank_anField`).
* `MStmt_succ`: `M[h, m] ⇒ M[h, m + 1]` (§6.5, §6.6), with the remaining steps of §6.6 as the
  named hypotheses `PropagationHyp11`, `PropagationHyp12`.
* `FR_noCol_of_MStmt`: `M[h, m]` at `d = c` gives `FR` of the model without column with `m + 1`
  neurons (§6.5, `d = 0`).
* `FR_noCol_of_pieces`: `FR` of the model without column for every `m ≥ 2`.

The column coefficient of the old model of the step without column is `c` (possibly negative,
`AddNeuronNoCol`), which is why `MStmt` quantifies over `d ≠ 0` rather than `d > 0`.
-/
import ConservationLaws.Heavy.Propagate
import ConservationLaws.Heavy.AddNeuronNoCol
import ConservationLaws.Heavy.Forms
import ConservationLaws.Heavy.OneNeuronFR
import ConservationLaws.Heavy.OneNeuron12

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Heavy

namespace Width

open MvPolynomial Finset AnVar Model Model.ColModel

/-! ### MIX over `k` from MIX over `ℝ` (FR→ALG) -/

section mix

variable {ιZ ιY : Type} [Fintype ιZ] [DecidableEq ιZ] [Fintype ιY] [DecidableEq ιY]

/-- The shift commutes with the change of scalars `ℝ → k`. -/
theorem map_shiftAt (k : Type) [Field k] [Algebra ℝ k] (s : ℝ) (G : MvPolynomial (ιZ ⊕ ιY) ℝ) :
    map (algebraMap ℝ k) (shiftAt ℝ s G) =
      shiftAt k (algebraMap ℝ k s) (map (algebraMap ℝ k) G) := by
  have : (map (algebraMap ℝ k) : MvPolynomial (AnVar ιZ ιY) ℝ →+* _).comp
        (shiftAt (ιZ := ιZ) (ιY := ιY) ℝ s).toRingHom =
      (shiftAt (ιZ := ιZ) (ιY := ιY) k (algebraMap ℝ k s)).toRingHom.comp
        (map (algebraMap ℝ k) : MvPolynomial (ιZ ⊕ ιY) ℝ →+* _) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [shiftAt, MvPolynomial.algebraMap_eq]
    · rcases i with m | l <;> simp [shiftAt]
  exact RingHom.congr_fun this G

/-- The AN-fields over `k` at a real `s` are the AN-fields over `ℝ`, mapped to `k`. -/
theorem mapField_anField (k : Type) [Field k] [Algebra ℝ k] (F : MvPolynomial (ιZ ⊕ ιY) ℝ)
    (δ s : ℝ) :
    mapField k (anField F 1 (δ ^ 2) s) =
      anField (map (algebraMap ℝ k) F) 1 (algebraMap ℝ k δ ^ 2) (algebraMap ℝ k s) := by
  funext v
  rcases v with m | m | l <;>
    simp [mapField, anField, map_shiftAt, Jg, Fy, pderiv_map]

/-- `FieldLieSpan` is monotone under reindexing of the family. -/
theorem fieldLieSpan_comp {σ : Type*} [Fintype σ] [DecidableEq σ] {k : Type*} [Field k] {J J' : Type*}
    {X : J → σ → FractionRing (MvPolynomial σ k)} (f : J' → J) {Z : σ → FractionRing (MvPolynomial σ k)}
    (h : FieldLieSpan (fun a => X (f a)) Z) : FieldLieSpan X Z := by
  induction h with
  | gen a => exact FieldLieSpan.gen _
  | add _ _ ihY ihZ => exact ihY.add ihZ
  | smul c _ ih => exact ih.smul c
  | bracket _ _ ihY ihZ => exact ihY.bracket ihZ

/-- **MIX over `k` from MIX over `ℝ`** (FR→ALG): if the real AN-fields `Y_s` (`s ∈ ℝ`,
multipliers `(1, δ²)`) have full rank at a real point, then the AN-fields over `k` (`s ∈ k`)
have full rank over `k`. -/
theorem fieldFullRank_anField (F : MvPolynomial (ιZ ⊕ ιY) ℝ) (δ : ℝ)
    (h : ∃ b₀ : AnVar ιZ ιY → ℝ, lieDim (fun s : ℝ => polyEval (anField F 1 (δ ^ 2) s)) b₀ =
      Fintype.card (AnVar ιZ ιY))
    (k : Type) [Field k] [Algebra ℝ k] :
    FieldFullRank fun s : k =>
      polyField (anField (map (algebraMap ℝ k) F) 1 (algebraMap ℝ k δ ^ 2) s) := by
  obtain ⟨b₀, hb⟩ := h
  obtain ⟨Z, hZ, hdet⟩ := fieldFullRank_of_lieDim_eq hb k
  refine ⟨Z, fun a => fieldLieSpan_comp (algebraMap ℝ k) ?_, hdet⟩
  simpa only [mapField_anField] using hZ a

end mix

/-! ### The node `M[h, m]` -/

variable {d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The column model `⟨n, c, d, F⟩` with `m` neurons. -/
def colM (m n : ℕ) (c d : ℝ) (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ) : ColModel m d₂ Y :=
  ⟨n, c, d, F⟩

/-- **The node `M[h, m]`** (blueprint `polynomial-heavy` §7) for the fixed rest `F`: for every `d ≠ 0`,
`FR_h(m, d)`, `(11-rat)[k]` for every field `k ⊇ ℝ`, and, if `n = 2`, `(12-rat)[k]` for every
`k`. -/
def MStmt (n : ℕ) (c : ℝ) (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ) (m : ℕ) : Prop :=
  ∀ d : ℝ, d ≠ 0 →
    (colM m n c d F).core.FR ∧
    (∀ (k : Type) [Field k] [Algebra ℝ k], (colM m n c d F).R11rat k) ∧
    (n = 2 → ∀ (k : Type) [Field k] [Algebra ℝ k], (colM m n c d F).R12rat k)

/-- **The remaining step of §6.6 for (11)**, for all models, proved in
`Heavy/Propagate*` (equations (P) of §6.6). Quantified over all `m`, `d₂`, `Y`, models `N` with
`n ≥ 2`, `c ≠ 0`, `d ≠ 0`, and all constant fields `k`. -/
def PropagationHyp11 : Prop :=
  ∀ {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (N : ColModel (m + 1) d₂ Y)
    (k : Type) [Field k] [Algebra ℝ k], 2 ≤ N.n → N.c ≠ 0 → N.d ≠ 0 → N.PropagationStep11 k

/-- **The remaining step of §6.6 for (12)** (`n = 2`), for all models and all constant fields. -/
def PropagationHyp12 : Prop :=
  ∀ {m d₂ : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y] (N : ColModel (m + 1) d₂ Y)
    (k : Type) [Field k] [Algebra ℝ k], N.n = 2 → N.c ≠ 0 → N.d ≠ 0 → N.PropagationStep12 k

/-- **MIX of the rest `F` at the multipliers `(1, d²)`, real form** (blueprint `polynomial-heavy` §4.3,
`MIX(h − 1; 1, d²)`; the hypothesis `hY` of `OneNeuron.fr_one`): for every `d ≠ 0` the AN-fields
`Y_s` of `F` have full rank at some real point. -/
def MixReal (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ) : Prop :=
  ∀ d : ℝ, d ≠ 0 → ∃ b₀ : AnVar (Fin d₂) Y → ℝ,
    lieDim (fun s : ℝ => polyEval (anField F 1 (d ^ 2) s)) b₀ = Fintype.card (AnVar (Fin d₂) Y)

/-- **FAST and NZ of the rest `F` over every field `k ⊇ ℝ`** (blueprint `polynomial-heavy` §3.4), in the
form consumed by `OneNeuron.r11rat`, `r12rat`: FAST, `J_m(D; y) ≠ 0`, and the strong NZ (the
`J_m(D; y)` are linearly independent over `k`). -/
def FastNZ (F : MvPolynomial (Fin d₂ ⊕ Y) ℝ) : Prop :=
  ∀ (k : Type) [Field k] [Algebra ℝ k],
    Fast (map (algebraMap ℝ k) F) ∧
    (∀ m, shiftAt k 0 (Jg (map (algebraMap ℝ k) F) m) ≠ 0) ∧
    (∀ l : Fin d₂ → k, l ≠ 0 → ∑ m, C (l m) * shiftAt k 0 (Jg (map (algebraMap ℝ k) F) m) ≠ 0)

variable {n : ℕ} {c : ℝ} {F : MvPolynomial (Fin d₂ ⊕ Y) ℝ}

theorem map_real (G : MvPolynomial (Fin d₂ ⊕ Y) ℝ) : map (algebraMap ℝ ℝ) G = G := by
  simp [MvPolynomial.map_id]

/-- **The base `M[h, 1]`** (§6.2–6.4): from FAST, NZ and MIX of the rest (`d₂ ≥ 1`). -/
theorem MStmt_one (hn : 2 ≤ n) (hc : c ≠ 0) (hd₂ : 0 < d₂) (hF : FastNZ F) (hmix : MixReal F) :
    MStmt n c F 1 := by
  intro d hd
  have hX : ∀ (k : Type) [Field k] [Algebra ℝ k], FieldFullRank fun s : k =>
      polyField (anField (map (algebraMap ℝ k) F) 1 (algebraMap ℝ k d ^ 2) s) :=
    fun k _ _ => fieldFullRank_anField F d (hmix d hd) k
  refine ⟨?_, fun k _ _ => ?_, fun h2 k _ _ => ?_⟩
  · obtain ⟨hfast, hJ, -⟩ := hF ℝ
    rw [map_real] at hfast hJ
    exact OneNeuron.fr_one (colM 1 n c d F) (by simp [colM]; omega) hc hd hfast
      ⟨⟨0, hd₂⟩, hJ _⟩ (hmix d hd)
  · obtain ⟨hfast, hJ, -⟩ := hF k
    exact OneNeuron.r11rat (colM 1 n c d F) hn hc hd hfast ⟨⟨0, hd₂⟩, hJ _⟩ (hX k)
  · obtain ⟨hfast, hJ, hlin⟩ := hF k
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℝ k).injective
    exact OneNeuron.r12rat (colM 1 n c d F) h2 hc hd hfast ⟨⟨0, hd₂⟩, hJ _⟩ hlin (hX k)

/-- **The step `M[h, m] ⇒ M[h, m + 1]`** (§6.5 and §6.6). The old model of the new model
`⟨n, c, d, F⟩` is `⟨n, c, D₀, F⟩`, `D₀ = √(c² + d²) > 0`, used over `ℝ` (full rank) and over
`k(Z')` (propagation). -/
theorem MStmt_succ (hn : 2 ≤ n) (hc : c ≠ 0) (hP11 : PropagationHyp11) (hP12 : PropagationHyp12)
    {m : ℕ} (hm : MStmt n c F m) : MStmt n c F (m + 1) := by
  intro d hd
  set N : ColModel (m + 1) d₂ Y := colM (m + 1) n c d F
  have hD0 : N.D0 ≠ 0 := (N.D0_pos hd).ne'
  obtain ⟨hFRo, h11o, h12o⟩ := hm N.D0 hD0
  change N.old.core.FR at hFRo
  change ∀ (k : Type) [Field k] [Algebra ℝ k], N.old.R11rat k at h11o
  change n = 2 → ∀ (k : Type) [Field k] [Algebra ℝ k], N.old.R12rat k at h12o
  have hloc : N.old.R11loc := N.old.R11loc_of_R11rat hFRo (h11o ℝ)
  have hFR : N.core.FR := by
    rcases lt_or_eq_of_le hn with hlt | heq
    · exact N.FR_succ_of_R11loc hlt hc hd hFRo hloc
    · exact N.FR_succ_of_R12rat heq.symm hc hd hFRo hloc (h12o heq.symm ℝ)
  have h11 : ∀ (k : Type) [Field k] [Algebra ℝ k], N.R11rat k := fun k _ _ =>
    N.R11rat_succ k hd (hP11 N k hn hc hd) hFRo (h11o _) hFR
  refine ⟨hFR, h11, fun h2 k _ _ => ?_⟩
  exact N.R12rat_succ k hd (hP12 N k h2 hc hd) hFRo (h11o _) (h12o h2 _) hFR (h11 k)

/-- **§6.5 with `d = 0`**: `M[h, m]` at the coefficient `d = c` gives `FR` of the model without
column with `m + 1` neurons. -/
theorem FR_noCol_of_MStmt (hn : 2 ≤ n) (hc : c ≠ 0) {m : ℕ} (hm : MStmt n c F m) :
    (noColCore (m := m + 1) (d₂ := d₂) n c F).FR := by
  obtain ⟨hFR, h11, -⟩ := hm c hc
  change (noColOld (m := m) n c F).core.FR at hFR
  change ∀ (k : Type) [Field k] [Algebra ℝ k], (noColOld (m := m) n c F).R11rat k at h11
  have hloc := (noColOld (m := m) n c F).R11loc_of_R11rat hFR (h11 ℝ)
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact FR_noCol_succ_of_R11loc n c F hlt hFR hloc
  · exact FR_noCol_succ_two n c F heq.symm hc hFR hloc

/-- **`M[h, m]` for all `m ≥ 1`**, from the base and the steps. -/
theorem MStmt_of_pieces (hn : 2 ≤ n) (hc : c ≠ 0) (hd₂ : 0 < d₂) (hF : FastNZ F)
    (hmix : MixReal F) (hP11 : PropagationHyp11) (hP12 : PropagationHyp12) :
    ∀ m, MStmt n c F (m + 1) := by
  intro m
  induction m with
  | zero => exact MStmt_one hn hc hd₂ hF hmix
  | succ m ih => exact MStmt_succ hn hc hP11 hP12 ih

/-- **`FR` of the model without column with `m ≥ 2` neurons** (the class-C network with first
width `m`, §5.1), from FAST, NZ, MIX of the rest and the propagation steps. -/
theorem FR_noCol_of_pieces (hn : 2 ≤ n) (hc : c ≠ 0) (hd₂ : 0 < d₂) (hF : FastNZ F)
    (hmix : MixReal F) (hP11 : PropagationHyp11) (hP12 : PropagationHyp12)
    (m : ℕ) (hm : 2 ≤ m) : (noColCore (m := m) (d₂ := d₂) n c F).FR := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  exact FR_noCol_of_MStmt hn hc (MStmt_of_pieces hn hc hd₂ hF hmix hP11 hP12 m')

end Width

end Heavy

end ConservationLaws
