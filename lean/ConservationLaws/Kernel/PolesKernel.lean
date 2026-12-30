/-
Theorem `app-thm:kernel` (d) (sections/appendix/c-no-laws.tex, Section `app-sec:kernel`) by the
paper's proof by poles: let `σ` be rational, analytic on `ℝ` and not a polynomial. Then every
layered network has a parameter with `N(θ) = 0`, with and without biases.

* `Poles.exists_scales`: lengths of the rows `s_{n,k} = 1 + k ε` satisfying `Poles.Scales`
  exist: for `k ≠ k'` and poles `ρ, ρ'` of `σ`, the equation `(1 + k' ε) ρ = (1 + k ε) ρ'` has at
  most one solution `ε` (the poles are not real, in particular not zero), so all but finitely
  many `ε > 0` are admissible. This is the genericity of the first paragraph of the proof: the
  rows have the direction `(1, …, 1)`, which avoids the cancellation of leading coefficients at
  the poles of the previous layer, and their lengths avoid finitely many values.
* `Poles.kernel_θ0_poles` (in `Kernel/PolesNet.lean`): scalar input, the kernel vanishes at the
  parameter `Dilation.θ0` with these lengths; the biases are zero, and the statement holds for
  the network with biases (`wb = True`) and without (`wb = False`), since the descent treats the
  bias variations as the constant terms `ḃ`, which are absent without biases.
* `layered.exists_kernel_eq_bot_rat_poles`: the statement of `layered.exists_kernel_eq_bot_rat`,
  for all widths, through the reduction to scalar input and output
  (`layered.exists_kernel_eq_bot_of_scalar`, "Restrict to one input axis and one output at a
  time").
-/
import ConservationLaws.Kernel.PolesNet

namespace ConservationLaws

namespace Poles

open Polynomial _root_.ConservationLaws.Dilation

noncomputable section

variable {σ : ℝ → ℝ} (D : RatData σ)

theorem root_ne_zero {ρ : ℂ} (hρ : (qC D).IsRoot ρ) : ρ ≠ 0 := by
  rintro rfl
  have := qC_eval_ofReal_ne D 0
  rw [Complex.ofReal_zero] at this
  exact this hρ

/-- **Admissible lengths of the rows exist** (`s_{n,k} = 1 + k ε` for all but finitely many
`ε > 0`). -/
theorem exists_scales (dn : ℕ → ℕ) (M : ℕ) (hM : ∀ n, dn n ≤ M) (hdn : ∀ n, 0 < dn n) :
    ∃ s : ℕ → ℕ → ℝ, Scales D dn s := by
  classical
  set R := (qC D).roots.toFinset
  set T : Finset ℂ := ((Finset.range M ×ˢ Finset.range M) ×ˢ (R ×ˢ R)).image
    fun z => (z.2.2 - z.2.1) / ((z.1.2 : ℂ) * z.2.1 - (z.1.1 : ℂ) * z.2.2)
  have hB : {ε : ℝ | (ε : ℂ) ∈ T}.Finite :=
    T.finite_toSet.preimage Complex.ofReal_injective.injOn
  obtain ⟨ε, hε0, hεT⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff hB).nonempty
  have hε0 : 0 < ε := hε0
  refine ⟨fun _ k => 1 + k * ε, fun n k => by positivity, ?_, hdn⟩
  intro n k hk k' hk' hne ρ ρ' hρ hρ' heq
  push_cast at heq
  have hρ0 := root_ne_zero D hρ
  set e : ℂ := (k' : ℂ) * ρ - (k : ℂ) * ρ'
  by_cases he : e = 0
  · have h1 : ρ - ρ' = 0 := by linear_combination heq - (ε : ℂ) * he
    have h2 : ((k' : ℂ) - k) * ρ = 0 := by
      have he' : (k' : ℂ) * ρ - (k : ℂ) * ρ' = 0 := he
      have : ρ' = ρ := (sub_eq_zero.mp h1).symm
      rw [this] at he'
      linear_combination he'
    have h3 : (k' : ℂ) - k ≠ 0 := by
      have : (k' : ℂ) ≠ k := by exact_mod_cast (Ne.symm hne)
      exact sub_ne_zero.mpr this
    exact (mul_ne_zero h3 hρ0) h2
  · apply hεT
    show (ε : ℂ) ∈ T
    refine Finset.mem_image.mpr ⟨((k, k'), (ρ, ρ')), ?_, ?_⟩
    · have hM1 := hM (n + 1)
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (show k < M by omega), Finset.mem_range.mpr (show k' < M by omega)⟩,
        Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (qC_ne_zero D)).mpr hρ),
          Multiset.mem_toFinset.mpr ((mem_roots (qC_ne_zero D)).mpr hρ')⟩⟩
    · show (ρ' - ρ) / e = (ε : ℂ)
      rw [div_eq_iff he]
      linear_combination -heq

end

end Poles

namespace layered

open _root_.ConservationLaws.Dilation
open scoped Classical

variable {h : ℕ}

theorem dn_le (d : Fin (h + 1) → ℕ) (n : ℕ) : dn d n ≤ ∑ ℓ, d ℓ + 1 := by
  unfold dn
  split_ifs with hn
  · exact le_trans (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨n, hn⟩ : Fin (h + 1)))) (Nat.le_succ _)
  · omega

/-- **Theorem `app-thm:kernel` (d), scalar input, by poles.** -/
theorem exists_kernel_eq_bot_rat_poles_scalar {σ : ℝ → ℝ} (D : RatData σ) (wb : Prop)
    (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (hh : 0 < h) :
    ∃ θ : (layered d wb).Param, ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨s, hS⟩ := Poles.exists_scales D (dn d) _ (dn_le d) (dn_pos hd)
  exact ⟨θ0 d wb s, Poles.kernel_θ0_poles hS hd hd0 hh⟩

/-- **Theorem `app-thm:kernel` (d), one parameter, by poles.** Let `σ` be rational without real
poles and not a polynomial. Every layered network `(d_0, …, d_h)` with `h ≥ 1`, with biases
(`wb = True`) or without (`wb = False`), has a parameter with `N(θ) = 0`. The same statement
as `layered.exists_kernel_eq_bot_rat`, by the paper's proof. -/
theorem exists_kernel_eq_bot_rat_poles {σ : ℝ → ℝ} (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (wb : Prop) (d : Fin (h + 1) → ℕ) (hd : ∀ ℓ, 0 < d ℓ)
    (hh : 0 < h) : ∃ θ : (layered d wb).Param, ((layered d wb).family σ ∅).kernel θ = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  obtain ⟨θ', hθ'⟩ := exists_kernel_eq_bot_rat_poles_scalar D wb (sc d) (sc_pos hd) (sc_zero d) hh
  exact exists_kernel_eq_bot_of_scalar d hd hh wb D.analytic θ' hθ'

end layered

end ConservationLaws
