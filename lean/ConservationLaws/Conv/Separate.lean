/-
Independence and separation in the proof of Theorem `thm:conv` (b), (c).

* `indep_of_kernel_eq_bot`, `indep_of_kernel_le_span`: the constants and the activations
  `a^n_j` of one layer of the comparison network `f̂` are linearly independent as functions of the
  input. A relation `∑_j α_j a^n_j = c` is a change of the row of one neuron of the layer `n + 1`
  which does not change the network (`graph_mem_kernel_of_rows`), so it lies in the kernel of
  `f̂`. If this kernel is zero, `α = 0`. If it is spanned by the vectors `ζ_v` of
  `σ = c e^{γ z}`, the bias entries of the change force the coefficients of the neurons of the
  layer `n` to vanish, and then `α = 0` as well.
* `sep_special`: if the bias variation `β_n` of a neuron is constant in the input, then the
  kernel entries of this neuron at the offsets other than the base offset vanish, and the bias
  change is this constant. At a special parameter the term of the offset `τ` reads only the
  input at the position `ψ_n(φ_n(0, τ))`, and these positions are distinct.
-/
import ConservationLaws.Conv.Compare

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset

namespace ReadArch

variable {R : ReadArch}

/-! ### Independence of the constants and the activations of a layer of `f̂` -/

variable (R) in
/-- The change of the row of the neuron `d₀` of the layer `n + 1` of `f̂` by the weights `α`
and the bias `-c`. -/
noncomputable def rowMove {n : ℕ} (hn : n ≤ R.L) (d₀ : Fin (R.C (n + 1)))
    (α : Fin (R.C n) → ℝ) (c : ℝ) : R.net.Param :=
  Graph.paramOf
    (fun a v => if v = R.vx (n + 1) (by omega) d₀ ∧ a.1.val = n then
      (if h : a.2.val < R.C n then α ⟨a.2.val, h⟩ else 0) else 0)
    (fun v => if v = R.vx (n + 1) (by omega) d₀ then -c else 0)

theorem weight_rowMove {n : ℕ} (hn : n ≤ R.L) (d₀ : Fin (R.C (n + 1)))
    (α : Fin (R.C n) → ℝ) (c : ℝ) (j : Fin (R.C n)) :
    Graph.weight (R.rowMove hn d₀ α c) (R.vx n (by omega) j) (R.vx (n + 1) (by omega) d₀)
      = α j := by
  have hadj : R.net.adj (R.vx n (by omega) j) (R.vx (n + 1) (by omega) d₀) := rfl
  rw [rowMove, Graph.weight_paramOf, if_pos hadj]
  simp [j.isLt]

theorem vx_ne_succ {n : ℕ} (hn : n + 1 < R.L + 1 + 1) (j : Fin (R.C n))
    (k : Fin (R.C (n + 1))) : R.vx n (by omega) j ≠ R.vx (n + 1) hn k := by
  intro h
  have := congrArg (fun v : LayeredVertex R.dd => v.1.val) h
  simp at this

theorem rows_rowMove (hC : ∀ n ≤ R.L + 1, 0 < R.C n) {σ : ℝ → ℝ} {ϑ : R.net.Param} {n : ℕ}
    (hn : n ≤ R.L) (d₀ : Fin (R.C (n + 1))) (α : Fin (R.C n) → ℝ) (c : ℝ)
    (h : ∀ y, ∑ j, α j * R.net.act σ ϑ y (R.vx n (by omega) j) = c) :
    ∀ y v, ∑ a, Graph.weight (R.rowMove hn d₀ α c) a v * R.net.act σ ϑ y a
      + Graph.bias (R.rowMove hn d₀ α c) v = 0 := by
  intro y v
  by_cases hv : v = R.vx (n + 1) (by omega) d₀
  · subst hv
    rw [sum_weight_into _ (by omega) d₀ (fun a => R.net.act σ ϑ y a)]
    simp only [weight_rowMove, h y]
    rw [rowMove, Graph.bias_paramOf, if_pos (biased_vx hC (by omega) d₀)]
    simp
  · have hw : ∀ a, Graph.weight (R.rowMove hn d₀ α c) a v = 0 := by
      intro a
      rw [rowMove, Graph.weight_paramOf]
      simp [hv]
    rw [rowMove, Graph.bias_paramOf] at *
    simp [hw, hv]

/-- **Independence, if `N̂(ϑ) = 0`.** -/
theorem indep_of_kernel_eq_bot {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) {ϑ : R.net.Param}
    (h0 : (R.net.family σ ∅).kernel ϑ = ⊥) {n : ℕ} (hn : n ≤ R.L) (α : Fin (R.C n) → ℝ)
    (c : ℝ) (h : ∀ y, ∑ j, α j * R.net.act σ ϑ y (R.vx n (by omega) j) = c) : α = 0 := by
  set d₀ : Fin (R.C (n + 1)) := ⟨0, hC (n + 1) (by omega)⟩
  have hm := graph_mem_kernel_of_rows hσ ϑ (R.rowMove hn d₀ α c)
    (rows_rowMove hC hn d₀ α c h)
  rw [h0, Submodule.mem_bot] at hm
  funext j
  have := weight_rowMove hn d₀ α c j
  rw [hm, Graph.weight_zero] at this
  exact this.symm

/-- **Independence, if `N̂(ϑ)` is contained in the span of the `ζ_v`** (`(p, q, r) = (0, 1, γ)`),
as for `σ = c e^{γ z}`. -/
theorem indep_of_kernel_le_span {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) {ϑ : R.net.Param} {γ : ℝ}
    (h0 : (R.net.family σ ∅).kernel ϑ
      ≤ Submodule.span ℝ (Set.range fun v : R.net.Hidden => Graph.zeta 0 1 γ v.1 ϑ))
    {n : ℕ} (hn : n ≤ R.L) (α : Fin (R.C n) → ℝ)
    (c : ℝ) (h : ∀ y, ∑ j, α j * R.net.act σ ϑ y (R.vx n (by omega) j) = c) : α = 0 := by
  set d₀ : Fin (R.C (n + 1)) := ⟨0, hC (n + 1) (by omega)⟩
  have hm := h0 (graph_mem_kernel_of_rows hσ ϑ (R.rowMove hn d₀ α c)
    (rows_rowMove hC hn d₀ α c h))
  obtain ⟨s, hs0, hsw, hsb⟩ := exists_coeff_of_mem_span hm
  have hsn : ∀ j : Fin (R.C n), s (R.vx n (by omega) j) = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact hs0 _ fun hh => by have := ((isHidden_vx hC _ j).mp hh).1; omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hb := hsb (R.vx (m + 1) (by omega) j)
      rw [if_pos (biased_vx hC (by omega) j), mul_one, rowMove, Graph.bias_paramOf,
        if_pos (biased_vx hC (by omega) j), if_neg (vx_ne_succ (by omega) j d₀)] at hb
      exact hb.symm
  funext j
  have hw := hsw (R.vx n (by omega) j) (R.vx (n + 1) (by omega) d₀)
  rw [weight_rowMove, hsn j] at hw
  simpa using hw

/-! ### Separation of the offsets -/

variable {wb : Prop} {σ : ℝ → ℝ} {θ : R.toArch.Param wb} {ϑ : R.net.Param}

/-- **Separation of the offsets** (case (b) of the proof: "The terms of `β^l_c` with different
`j` depend on different entries of the input. Therefore `β^l = 0` implies `ḃ^l = 0` and
`K̇^l[j] = 0`"). At a special parameter: if `β_n` of the neuron `d` is a constant `cst` for all
inputs, and the terms `K[τ] ȧ(φ(0, τ))` vanish, then `K'_n[d, d', τ] = 0` for `τ ≠ 0` and
`b'_n[d] = cst`. -/
theorem sep_special (hR : R.Good) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hsp : Special θ ϑ)
    {n : ℕ} (hn : n ≤ R.L) (d : Fin (R.C (n + 1))) (θ' : R.toArch.Param wb) (cst : ℝ)
    (hβ : ∀ x, β σ θ θ' x n d = cst)
    (htail : ∀ x d' τ, τ ≠ R.t0 n →
      Arch.kern θ n d d' τ * dact σ θ θ' x n d' (R.φ n (R.o (n + 1), τ)) = 0)
    (hind : ∀ (α : Fin (R.C n) → ℝ) c,
      (∀ y, ∑ j, α j * R.net.act σ ϑ y (R.vx n (by omega) j) = c) → α = 0) :
    (∀ d' τ, τ ≠ R.t0 n → Arch.kern θ' n d d' τ = 0) ∧ Arch.bias θ' n d = cst := by
  set E := (univ : Finset (R.T n)).erase (R.t0 n) with hE
  set p : R.T n → R.S 0 := fun τ => R.ψ n (R.φ n (R.o (n + 1), τ)) with hp
  set G : R.T n → (R.net.Input → ℝ) → ℝ := fun τ y =>
    ∑ d' : Fin (R.C n), Arch.kern θ' n d d' τ * R.net.act σ ϑ y (R.vx n (by omega) d')
    with hG
  have hform : ∀ x, β σ θ θ' x n d = Arch.bias θ' n d + ∑ τ ∈ E, G τ (R.col x (p τ)) := by
    intro x
    unfold β
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr rfl fun d' _ => ?_
    rw [htail x d' τ (Finset.ne_of_mem_erase hτ), add_zero, act_special hC hsp x n hn d' _]
  set xy : R.T n → (R.net.Input → ℝ) → R.toArch.Input :=
    fun τ₀ y c q => if q = p τ₀ then y (R.inp c) else 0 with hxy
  have hcol0 : ∀ τ₀ y, R.col (xy τ₀ y) (p τ₀) = y := by
    intro τ₀ y
    funext v
    obtain ⟨c, rfl⟩ := inp_chan hC v
    rw [col_inp]
    simp [hxy]
  have hcol1 : ∀ τ₀ y τ, τ ≠ τ₀ → R.col (xy τ₀ y) (p τ) = 0 := by
    intro τ₀ y τ hne
    funext v
    obtain ⟨c, rfl⟩ := inp_chan hC v
    rw [col_inp]
    have : p τ ≠ p τ₀ := fun h => hne (hR.inj n h)
    simp [hxy, this]
  have hzero : ∀ τ ∈ E, ∀ d', Arch.kern θ' n d d' τ = 0 := by
    intro τ₀ hτ₀
    have hc : ∀ y, G τ₀ y = cst - Arch.bias θ' n d - ∑ τ ∈ E.erase τ₀, G τ 0 := by
      intro y
      have h1 := hβ (xy τ₀ y)
      rw [hform, ← Finset.add_sum_erase E _ hτ₀, hcol0] at h1
      have h2 : ∑ τ ∈ E.erase τ₀, G τ (R.col (xy τ₀ y) (p τ)) = ∑ τ ∈ E.erase τ₀, G τ 0 :=
        Finset.sum_congr rfl fun τ hτ => by rw [hcol1 τ₀ y τ (Finset.ne_of_mem_erase hτ)]
      rw [h2] at h1
      linarith
    have := hind (fun d' => Arch.kern θ' n d d' τ₀) _ hc
    exact fun d' => congrFun this d'
  have hker : ∀ d' τ, τ ≠ R.t0 n → Arch.kern θ' n d d' τ = 0 := fun d' τ hτ =>
    hzero τ (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩) d'
  refine ⟨hker, ?_⟩
  have h1 := hform 0
  have h2 : ∑ τ ∈ E, G τ (R.col 0 (p τ)) = 0 :=
    Finset.sum_eq_zero fun τ hτ => Finset.sum_eq_zero fun d' _ => by
      rw [hzero τ hτ d', zero_mul]
  rw [h2, add_zero, hβ] at h1
  exact h1.symm

end ReadArch

end Conv

end ConservationLaws
