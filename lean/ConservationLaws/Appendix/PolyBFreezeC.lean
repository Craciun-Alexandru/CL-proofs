/-
Lemma `app-bias-lem:freeze` (fast and slow variables), part (c).
Paper: Appendix E (`appendix/e-polynomial.tex`), Section `app-bias-sec`.

"(c) Let `Y_1, …, Y_s` be smooth vector fields on an open subset of `ℝ^M` with values
`Y_l(y) ∈ E(y)`, and let the Lie algebra that they generate have dimension `ϱ` at some point. Then
for all small `ε > 0` the rank of the fields `(P_t, ε² Q_t)` on `ℝ^m × ℝ^M` is at least `m + ϱ`."

* `PolyBFreeze.freeze_c`: part (c). The open set `U` is one on which the fields
  `V_i = (∂_{v_i}, g_i)` exist for every `y`; `E(y)` is taken at `v = 0` (by part (a), it does not
  depend on `v`). The proof is the paper's: choose `y₀` at which the `ϱ` words are independent
  and `dim E` is locally constant, and apply the two-scale estimate
  `TwoScale.eventually_le_lieDim_zField`.
-/
import ConservationLaws.Appendix.PolyBFreeze
import ConservationLaws.ForMathlib.Krylov
import ConservationLaws.Lift.Select

set_option linter.unusedSectionVars false

namespace ConservationLaws.Appendix.PolyBFreeze

open Set Module VectorField Filter
open scoped Topology ContDiff

variable {I : Type*} {m M : ℕ} {P : I → (Fin m → ℝ) × (Fin M → ℝ) → (Fin m → ℝ)}
  {Q : I → (Fin m → ℝ) × (Fin M → ℝ) → (Fin M → ℝ)}

/-- The fast parts of `ev_{(v, 0)} 𝔏_y` exhaust `ℝ^m` when `𝔏_y` contains the fields
`(∂_{v_i}, g_i)`. -/
theorem fast_of_frame {y : Fin M → ℝ} {gf : Fin m → (Fin m → ℝ) → (Fin M → ℝ)}
    (hV : ∀ i, LieSpan (TwoScale.auxField P Q y) fun p => (Pi.single i 1, gf i p.1))
    (v : Fin m → ℝ) (a : Fin m → ℝ) :
    ∃ η : Fin M → ℝ, (a, η) ∈ lieEval (TwoScale.auxField P Q y) (v, 0) := by
  refine ⟨∑ i, a i • gf i v, ?_⟩
  have h : ∑ i, a i • ((Pi.single i 1 : Fin m → ℝ), gf i v) ∈
      lieEval (TwoScale.auxField P Q y) (v, 0) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hV i).mem_lieEval (v, 0))
  convert h using 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.smul_fst]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  · simp only [Prod.snd_sum, Prod.smul_snd]

/-- **Lemma `app-bias-lem:freeze` (c).** Let `P_t(v, y) ∈ ℝ^m`, `Q_t(v, y) ∈ ℝ^M` be smooth (in the
paper: polynomial), and let `U ⊆ ℝ^M` be open such that for every `y ∈ U` the Lie algebra `𝔏_y`
of the fields `(P_t(·, y), Q_t(·, y))` contains fields `(∂_{v_i}, g_i)`, `1 ≤ i ≤ m`. Let
`Y_1, …, Y_s` (here a family `Tf`) be smooth fields on `ℝ^M` with `Y_l(y) ∈ E(y)` for `y ∈ U`, and
let the Lie algebra that they generate have dimension at least `ϱ` at some point of `U`. Then there
is a point `p` of `ℝ^m × ℝ^M` such that for all small `ε > 0` the values at `p` of the Lie algebra
of the fields `(P_t, ε² Q_t)` have dimension at least `m + ϱ`. -/
theorem freeze_c [Nonempty I] (hP : ∀ k, ContDiff ℝ ∞ (P k)) (hQ : ∀ k, ContDiff ℝ ∞ (Q k))
    {U : Set (Fin M → ℝ)} (hU : IsOpen U)
    (hfr : ∀ y ∈ U, ∃ gf : Fin m → (Fin m → ℝ) → (Fin M → ℝ),
      ∀ i, LieSpan (TwoScale.auxField P Q y) fun p => (Pi.single i 1, gf i p.1))
    {J : Type*} {Tf : J → (Fin M → ℝ) → (Fin M → ℝ)} (hT : ∀ l, ContDiff ℝ ∞ (Tf l))
    (hTE : ∀ y ∈ U, ∀ l, Tf l y ∈ TwoScale.vertSp P Q 0 y)
    {ϱ : ℕ} (hϱ : ∃ y ∈ U, ϱ ≤ lieDim Tf y) :
    ∃ p : (Fin m → ℝ) × (Fin M → ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      m + ϱ ≤ lieDim (TwoScale.zField P Q (ε ^ 2)) p := by
  classical
  obtain ⟨y₁, hy₁U, hy₁⟩ := hϱ
  set S := U ∩ {y | ϱ ≤ lieDim Tf y} with hSdef
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyU, hyk⟩
    filter_upwards [hU.mem_nhds hyU, eventually_lieDim_ge hT y] with p hp1 hp2
    exact ⟨hp1, le_trans hyk hp2⟩
  -- a point of `S` at which `dim ev_{(0,0)} 𝔏_y` is maximal on `S`
  set fdim : (Fin M → ℝ) → ℕ := fun y => lieDim (TwoScale.auxField P Q y) (0, 0) with hfdim
  have hfD : ∀ y, fdim y ≤ finrank ℝ ((Fin m → ℝ) × (Fin M → ℝ)) :=
    fun y => Submodule.finrank_le _
  obtain ⟨y₀, hy₀S, hy₀⟩ := Nat.findGreatest_spec (P := fun k => ∃ y ∈ S, fdim y = k)
    (hfD y₁) ⟨y₁, ⟨hy₁U, hy₁⟩, rfl⟩
  have hmax : ∀ y ∈ S, fdim y ≤ fdim y₀ := fun y hy => by
    rw [hy₀]; exact Nat.le_findGreatest (hfD y) ⟨y, hy, rfl⟩
  have hW : ∀ k, ContDiff ℝ ∞ fun p : (Fin M → ℝ) × ((Fin m → ℝ) × (Fin M → ℝ)) =>
      TwoScale.auxField P Q p.1 k p.2 := by
    intro k
    have hl : ContDiff ℝ ∞ fun p : (Fin M → ℝ) × ((Fin m → ℝ) × (Fin M → ℝ)) => (p.2.1, p.1) :=
      (contDiff_fst.comp contDiff_snd).prodMk contDiff_fst
    exact ((hP k).comp hl).prodMk ((hQ k).comp hl)
  have hlsc := eventually_lieDim_le hW y₀ ((0 : Fin m → ℝ), (0 : Fin M → ℝ))
  have hdimf : ∀ y ∈ S, fdim y = m + finrank ℝ (TwoScale.vertSp P Q 0 y) := by
    intro y hy
    obtain ⟨gf, hgf⟩ := hfr y hy.1
    have h := finrank_eq_add_of_fst_surj _ (fast_of_frame hgf 0)
    rw [Module.finrank_fin_fun] at h
    exact h
  have hdim : ∀ᶠ y in 𝓝 y₀, finrank ℝ (TwoScale.vertSp P Q 0 y) =
      finrank ℝ (TwoScale.vertSp P Q 0 y₀) := by
    filter_upwards [hlsc, hS.mem_nhds hy₀S] with y h1 h2
    have h3 := hmax y h2
    have e1 := hdimf y h2
    have e2 := hdimf y₀ hy₀S
    simp only [hfdim] at h1 h3 e1 e2
    omega
  have hTE' : ∀ᶠ y in 𝓝 y₀, ∀ l, Tf l y ∈ TwoScale.vertSp P Q 0 y := by
    filter_upwards [hU.mem_nhds hy₀S.1] with y hy
    exact hTE y hy
  obtain ⟨gf₀, hgf₀⟩ := hfr y₀ hy₀S.1
  have hmain := TwoScale.eventually_le_lieDim_zField hP hQ (fast_of_frame hgf₀ 0) hdim hT hTE'
  refine ⟨(0, y₀), ?_⟩
  have hsq : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_pow 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  filter_upwards [hsq.eventually hmain, self_mem_nhdsWithin] with ε h hε
  have h' := h (pow_ne_zero 2 (ne_of_gt hε))
  rw [Module.finrank_fin_fun] at h'
  exact le_trans (Nat.add_le_add_left hy₀S.2 m) h'

end ConservationLaws.Appendix.PolyBFreeze
