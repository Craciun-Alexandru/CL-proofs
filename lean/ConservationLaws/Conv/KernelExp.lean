/-
Theorem `thm:conv` (c) for reading architectures: for `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, with biases
the kernel `N(θ)` is spanned by the vectors `ζ_{m,c}(θ)` of the channel laws
(`(p, q, r) = (0, 1, γ)`, Proposition `prop:shared`) for generic `θ`, so the channel laws are
complete; without biases `N(θ) = 0` for generic `θ`.

The proof follows case (c) of the proof of the paper. At a special parameter `θ` for a parameter
`ϑ` of the comparison network with zero biases and nonzero weights, at which the kernel of the
comparison network is spanned by its vectors `ζ_v`:

* the variation `ξ(θ', x)` of an element `θ' ∈ N(θ)` is a combination `∑ s_v(x) ζ_v(ϑ)`, whose
  weight entries `-γ s_v(x) Ŵ` at the edges out of `v` are the kernel entries of `θ'` at the base
  offset; since the weights are nonzero, `s_v` does not depend on `x`;
* the bias variations `β` are then constant, and the separation of the offsets gives the kernel
  entries at the other offsets of the hidden weight layers and the biases;
* the difference of `θ'` and the combination of the channel vectors `ζ_{m,c}(θ)` with the
  coefficients `s` lies in `N(θ)` and vanishes on the hidden weight layers and at the base offset
  of the last one; the comparison once more and the separation for the last layer show that it
  vanishes.

* `mem_span_of_special_exp`, `kernel_eq_span_exp_of_special`, `kernel_eq_bot_exp_of_special`.
* `kernel_eq_span_generic_exp` (with biases), `kernel_eq_bot_generic_exp` (without biases),
  `IsLaw.exists_eq_comp_Lambda_exp` (completeness of the channel laws).
-/
import ConservationLaws.Conv.KernelZero
import ConservationLaws.Kernel.Exp

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Module

namespace Arch

variable {N : Arch} {wb : Prop}

theorem kern_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (z : ι → N.Param wb) (n : ℕ)
    (d : Fin (N.C (n + 1))) (d' : Fin (N.C n)) (τ : N.T n) :
    kern (∑ i ∈ s, c i • z i) n d d' τ = ∑ i ∈ s, c i * kern (z i) n d d' τ := by
  unfold kern
  split_ifs <;> simp

theorem bias_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (z : ι → N.Param wb) (n : ℕ)
    (d : Fin (N.C (n + 1))) :
    bias (∑ i ∈ s, c i • z i) n d = ∑ i ∈ s, c i * bias (z i) n d := by
  unfold bias
  split_ifs <;> simp

theorem kern_sub (θ θ' : N.Param wb) (n : ℕ) (d : Fin (N.C (n + 1))) (d' : Fin (N.C n))
    (τ : N.T n) : kern (θ - θ') n d d' τ = kern θ n d d' τ - kern θ' n d d' τ := by
  unfold kern
  split_ifs <;> simp

theorem bias_sub (θ θ' : N.Param wb) (n : ℕ) (d : Fin (N.C (n + 1))) :
    bias (θ - θ') n d = bias θ n d - bias θ' n d := by
  unfold bias
  split_ifs <;> simp

/-- The kernel entries of a combination of the channel vectors with `p = 0`: only the outgoing
kernel of the channel moves. -/
theorem kern_sum_zeta (γ : ℝ) (c : N.Hidden → ℝ) (θ : N.Param wb) {n : ℕ} (hn : n ≤ N.L)
    (d : Fin (N.C (n + 1))) (d' : Fin (N.C n)) (τ : N.T n) :
    kern (∑ h : N.Hidden, c h • zeta 0 1 γ h.1.1 h.2 θ) n d d' τ
      = if h : 0 < n then -(c ⟨⟨n - 1, by omega⟩, ⟨d'.val, by
          have := d'.isLt; rwa [show n - 1 + 1 = n by omega]⟩⟩ * (γ * kern θ n d d' τ)) else 0 := by
  rw [kern_sum_smul]
  simp only [kern_zeta, zero_mul, ite_self, zero_add]
  split_ifs with hpos
  · rw [Finset.sum_eq_single ⟨⟨n - 1, by have := hn; have := hpos; omega⟩, ⟨d'.val, by
      have := d'.isLt; rwa [show n - 1 + 1 = n by omega]⟩⟩]
    · simp only
      split_ifs with hh
      · ring
      · exact absurd ⟨by omega, trivial⟩ hh
    · intro h _ hne
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      apply hne
      obtain ⟨⟨m, hm⟩, j⟩ := h
      simp only at h1 h2
      obtain rfl : m = n - 1 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext h2.symm))
    · simp
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨h1, -⟩
    omega

theorem bias_sum_zeta (γ : ℝ) (c : N.Hidden → ℝ) (θ : N.Param wb) {n : ℕ} (hn : n < N.L)
    (d : Fin (N.C (n + 1))) :
    bias (∑ h : N.Hidden, c h • zeta 0 1 γ h.1.1 h.2 θ) n d
      = if wb then c ⟨⟨n, hn⟩, d⟩ else 0 := by
  rw [bias_sum_smul, Finset.sum_eq_single ⟨⟨n, hn⟩, d⟩]
  · rw [bias_zeta 0 1 γ (by omega)]
    simp
  · intro h _ hne
    rw [bias_zeta 0 1 γ (by have := h.1.2; omega), if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    apply hne
    obtain ⟨⟨m, hm⟩, j⟩ := h
    simp only at h1 h2
    subst h1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h2.symm))
  · simp

end Arch

namespace ReadArch

variable {R : ReadArch} {wb : Prop} {σ : ℝ → ℝ}

theorem vx_congr {n m : ℕ} (h : n = m) (hn : n < R.L + 1 + 1) (hm : m < R.L + 1 + 1)
    (j : Fin (R.C n)) (j' : Fin (R.C m)) (hj : j.val = j'.val) : R.vx n hn j = R.vx m hm j' := by
  subst h
  obtain rfl : j = j' := Fin.ext hj
  rfl

/-- **The last step**: an element of `N(θ)` at a special `θ` which vanishes on the hidden weight
layers and at the base offset of the last one, and whose bias variation of the outputs vanishes,
is zero. -/
theorem eq_zero_of_hidden (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    {θ : R.toArch.Param wb} {ϑ : R.net.Param} (hsp : Special θ ϑ) {θ' : R.toArch.Param wb}
    (hhid : ∀ m < R.L, (∀ d d' τ, Arch.kern θ' m d d' τ = 0) ∧ ∀ d, Arch.bias θ' m d = 0)
    (ht0 : ∀ k j, Arch.kern θ' R.L k j (R.t0 R.L) = 0)
    (hβ : ∀ x d, β σ θ θ' x R.L d = 0)
    (hind : ∀ (α : Fin (R.C R.L) → ℝ) c,
      (∀ y, ∑ j, α j * R.net.act σ ϑ y (R.vx R.L (by omega) j) = c) → α = 0) :
    θ' = 0 := by
  have hlast := fun d => sep_special hR hC hsp le_rfl d θ' 0 (hβ · d)
    (fun x d' τ _ => by rw [dact_eq_zero_of θ θ' x R.L hhid, mul_zero]) hind
  refine Arch.eq_zero_of_kern_bias (fun n d d' τ => ?_) (fun n d => ?_)
  · rcases lt_trichotomy n R.L with h | rfl | h
    · exact (hhid n h).1 d d' τ
    · by_cases hτ : τ = R.t0 R.L
      · subst hτ; exact ht0 d d'
      · exact (hlast d).1 d' τ hτ
    · exact Arch.kern_of_lt (by show R.L + 1 ≤ n; omega) d d' τ
  · rcases lt_trichotomy n R.L with h | rfl | h
    · exact (hhid n h).2 d
    · exact (hlast d).2
    · exact Arch.bias_of_lt (by show R.L + 1 ≤ n; omega) d

/-- **Theorem `thm:conv` (c), at a special parameter.** Let `σ` have property (H) with
`(0, 1, γ)`, `γ ≠ 0`, let `θ` be special for `ϑ`, let the weights of `ϑ` be nonzero, and let the
kernel of the comparison network at `ϑ` be contained in the span of its vectors `ζ_v`. Then every
`θ' ∈ N(θ)` is a combination of the channel vectors `ζ_{m,c}(θ)`, and `θ' = 0` for a network
without biases. -/
theorem mem_span_of_special_exp (hσ : Differentiable ℝ σ) {γ : ℝ} (hγ : γ ≠ 0)
    (hH : PropertyH σ 0 1 γ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    {θ : R.toArch.Param wb} {ϑ : R.net.Param} (hsp : Special θ ϑ)
    (hw : ∀ n (hn : n ≤ R.L) j k, R.wt ϑ hn j k ≠ 0)
    (h0 : (R.net.family σ ∅).kernel ϑ
      ≤ Submodule.span ℝ (Set.range fun v : R.net.Hidden => Graph.zeta 0 1 γ v.1 ϑ))
    {θ' : R.toArch.Param wb} (hθ' : θ' ∈ (R.toArch.family wb σ ∅).kernel θ) :
    θ' ∈ Submodule.span ℝ (Set.range fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 θ)
      ∧ (¬ wb → θ' = 0) := by
  have hind := fun n (hn : n ≤ R.L) => indep_of_kernel_le_span hσ hC h0 hn
  -- the coefficients of the variations `ξ`
  have hcoef : ∀ θ'' : R.toArch.Param wb, θ'' ∈ (R.toArch.family wb σ ∅).kernel θ →
      ∃ s : R.toArch.Input → LayeredVertex R.dd → ℝ,
        (∀ x v, ¬ R.net.IsHidden v → s x v = 0) ∧
        (∀ x n (hn : n ≤ R.L) k j, Arch.kern θ'' n k j (R.t0 n)
          = -(s x (R.vx n (by omega) j) * (γ * R.wt ϑ hn j k))) ∧
        ∀ x n (hn : n ≤ R.L) d, β σ θ θ'' x n d = s x (R.vx (n + 1) (by omega) d) := by
    intro θ'' h''
    choose s hs0 hsw hsb using fun x => exists_coeff_of_mem_span (h0 (ξ_mem_kernel hσ hC hR hsp h'' x))
    refine ⟨s, hs0, fun x n hn k j => ?_, fun x n hn d => ?_⟩
    · rw [← weight_ξ (σ := σ) (θ := θ) θ'' x hn j k, hsw]; rfl
    · rw [← bias_ξ hC θ'' x hn d, hsb, if_pos (biased_vx hC (by omega) d), mul_one]
  obtain ⟨s, hs0, hsw, hsb⟩ := hcoef θ' hθ'
  -- the coefficients do not depend on the input
  have hconst : ∀ x m (hm : m ≤ R.L) j, s x (R.vx m (by omega) j) = s 0 (R.vx m (by omega) j) := by
    intro x m hm j
    have k0 : Fin (R.C (m + 1)) := ⟨0, hC (m + 1) (by omega)⟩
    have h1 := hsw x m hm k0 j
    rw [hsw 0 m hm k0 j, neg_inj] at h1
    exact (mul_right_cancel₀ (mul_ne_zero hγ (hw m hm j k0)) h1).symm
  have hout : ∀ x d, β σ θ θ' x R.L d = 0 := by
    intro x d
    rw [hsb x R.L le_rfl d]
    exact hs0 x _ fun hh => by have := ((isHidden_vx hC _ d).mp hh).2; omega
  -- the hidden weight layers
  have hsep : ∀ n (hn : n < R.L) d, (∀ d' τ, τ ≠ R.t0 n → Arch.kern θ' n d d' τ = 0)
      ∧ Arch.bias θ' n d = s 0 (R.vx (n + 1) (by omega) d) := by
    intro n hn d
    refine sep_special hR hC hsp hn.le d θ' _ (fun x => ?_)
      (fun x d' τ hτ => by rw [hsp.hid n hn, if_neg hτ, zero_mul]) (hind n hn.le)
    rw [hsb x n hn.le d, hconst x (n + 1) (by omega) d]
  set c : R.toArch.Hidden → ℝ := fun h =>
    s 0 (R.vx (h.1.1 + 1) (Nat.succ_lt_succ (Nat.lt_succ_of_lt h.1.2)) h.2) with hc
  set Z := ∑ h : R.toArch.Hidden, c h • Arch.zeta 0 1 γ h.1.1 h.2 θ with hZ
  have hZspan : Z ∈ Submodule.span ℝ
      (Set.range fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 θ) :=
    Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  -- without biases the coefficients vanish
  have hc0 : ¬ wb → ∀ h, c h = 0 := by
    intro hwb h
    have := (hsep h.1.1 h.1.2 h.2).2
    rw [Arch.bias_of_not θ' hwb] at this
    exact this.symm
  have hZker : Z ∈ (R.toArch.family wb σ ∅).kernel θ := by
    by_cases hwb : wb
    · exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _
        (Arch.zeta_mem_kernel hH (fun z _ => hσ z) h.1.2 h.2 (Or.inl hwb) θ)
    · have : Z = 0 := by
        rw [hZ]
        exact Finset.sum_eq_zero fun h _ => by rw [hc0 hwb h, zero_smul]
      rw [this]; exact Submodule.zero_mem _
  set θ'' := θ' - Z with hθ''
  have h'' : θ'' ∈ (R.toArch.family wb σ ∅).kernel θ := Submodule.sub_mem _ hθ' hZker
  -- `θ''` vanishes at the base offsets
  have ht0 : ∀ n (hn : n ≤ R.L) d d', Arch.kern θ'' n d d' (R.t0 n) = 0 := by
    intro n hn d d'
    rw [hθ'', Arch.kern_sub, hZ, Arch.kern_sum_zeta γ c θ hn, hsw 0 n hn d d']
    split_ifs with hpos
    · rw [hsp.base hn d d']
      simp only [hc]
      rw [vx_congr (show n - 1 + 1 = n by omega) (by omega) (by omega) _ d' rfl]
      ring
    · obtain rfl : n = 0 := by omega
      rw [hs0 0 _ fun hh => by have := ((isHidden_vx hC _ d').mp hh).1; omega]
      ring
  have hhid : ∀ m < R.L, (∀ d d' τ, Arch.kern θ'' m d d' τ = 0) ∧
      ∀ d, Arch.bias θ'' m d = 0 := by
    intro m hm
    refine ⟨fun d d' τ => ?_, fun d => ?_⟩
    · by_cases hτ : τ = R.t0 m
      · subst hτ; exact ht0 m hm.le d d'
      · rw [hθ'', Arch.kern_sub, hZ, Arch.kern_sum_zeta γ c θ hm.le, (hsep m hm d).1 d' τ hτ,
          hsp.hid m hm, if_neg hτ]
        simp
    · rw [hθ'', Arch.bias_sub, hZ, Arch.bias_sum_zeta γ c θ hm]
      by_cases hwb : wb
      · rw [if_pos hwb, (hsep m hm d).2]
        exact sub_self _
      · rw [if_neg hwb, Arch.bias_of_not θ' hwb, sub_zero]
  obtain ⟨s'', hs0'', -, hsb''⟩ := hcoef θ'' h''
  have hout'' : ∀ x d, β σ θ θ'' x R.L d = 0 := by
    intro x d
    rw [hsb'' x R.L le_rfl d]
    exact hs0'' x _ fun hh => by have := ((isHidden_vx hC _ d).mp hh).2; omega
  have hzero : θ'' = 0 := eq_zero_of_hidden hC hR hsp hhid (ht0 R.L le_rfl) hout''
    (hind R.L le_rfl)
  have hθZ : θ' = Z := by rw [← sub_eq_zero]; exact hzero
  refine ⟨hθZ ▸ hZspan, fun hwb => ?_⟩
  rw [hθZ, hZ]
  exact Finset.sum_eq_zero fun h _ => by rw [hc0 hwb h, zero_smul]

/-! ### The comparison network for `σ = c e^{γ z}` -/

section graph

variable {V : Type*} [Fintype V] {G : Graph V}

/-- The parameter of Theorem `app-thm:kernel` (b) (`Graph.exists_kernel_eq_biasedZetaSpan_exp`)
has zero biases and nonzero weights. -/
theorem graph_exists_zeroBias_kernel_exp {c γ : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    ∃ ϑ : G.Param, (∀ v, Graph.bias ϑ v = 0) ∧ (∀ a v, G.adj a v → Graph.weight ϑ a v ≠ 0) ∧
      (G.family (fun z => c * Real.exp (γ * z)) ∅).kernel ϑ = G.biasedZetaSpan γ ϑ := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hσ : AnalyticOnNhd ℝ σ Set.univ := Graph.analyticOnNhd_exp c γ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨κ, hκ⟩ := G.exists_isTopNumbering
  have hQ1 : ¬ (fun α y : ℝ → ℝ => ∀ ξ ∈ Set.Icc (0 : ℝ) 1, α ξ + γ * y ξ = 0)
      (fun _ => 1) 0 := fun h => by
    have := h 0 ⟨le_rfl, zero_le_one⟩
    simp at this
  obtain ⟨s, hs0, hs⟩ := Graph.exists_scaledParam_sepAt hσ hκ hQ1 (Graph.rowSep_exp hc hγ)
  refine ⟨G.scaledParam s, Graph.bias_scaledParam s, fun a v hav => ?_,
    le_antisymm ?_ (Graph.biasedZetaSpan_le_kernel_exp c hγ _)⟩
  · rw [Graph.weight_scaledParam, if_pos hav]; exact hs0 v
  · refine Graph.kernel_le_span_zeta_of_sepAt hσd hκ (Graph.curveIndep_momentCurve hκ.1) hγ
      (fun a t hat _ => ?_) hs
    rw [Graph.weight_scaledParam, if_pos hat]
    exact hs0 t

theorem graph_biasedZetaSpan_le (γ : ℝ) (ϑ : G.Param) :
    G.biasedZetaSpan γ ϑ
      ≤ Submodule.span ℝ (Set.range fun v : G.Hidden => Graph.zeta 0 1 γ v.1 ϑ) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨⟨v.1, v.2.1⟩, rfl⟩

end graph

variable {c γ : ℝ}

/-- **Theorem `thm:conv` (c), one parameter, with biases**: there is a parameter at which `N(θ)`
is the span of the channel vectors `ζ_{m,c}(θ)`. -/
theorem exists_kernel_eq_span_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good) :
    ∃ θ : R.toArch.Param True,
      (R.toArch.family True (fun z => c * Real.exp (γ * z)) ∅).kernel θ
        = Submodule.span ℝ (Set.range fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 θ) := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z)
  have hσd : Differentiable ℝ σ :=
    fun z => (Graph.analyticOnNhd_exp c γ z (Set.mem_univ _)).differentiableAt
  obtain ⟨ϑ, hb, hw, h0⟩ := graph_exists_zeroBias_kernel_exp (G := R.net) hc hγ
  refine ⟨mkSpecial True ϑ, le_antisymm (fun θ' hθ' => (mem_span_of_special_exp hσd hγ
    (propertyH_exp c hγ) hC hR (special_mkSpecial hb) (fun n hn j k => hw _ _ rfl)
    (h0.le.trans (graph_biasedZetaSpan_le γ ϑ)) hθ').1) ?_⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h, rfl⟩
  exact Arch.zeta_mem_kernel (propertyH_exp c hγ) (fun z _ => hσd z) h.1.2 h.2
    (Or.inl trivial) _

/-- **Theorem `thm:conv` (c), one parameter, without biases**: there is a parameter with
`N(θ) = 0`. -/
theorem exists_kernel_eq_bot_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good) :
    ∃ θ : R.toArch.Param False,
      (R.toArch.family False (fun z => c * Real.exp (γ * z)) ∅).kernel θ = ⊥ := by
  have hσd : Differentiable ℝ (fun z => c * Real.exp (γ * z)) :=
    fun z => (Graph.analyticOnNhd_exp c γ z (Set.mem_univ _)).differentiableAt
  obtain ⟨ϑ, hb, hw, h0⟩ := graph_exists_zeroBias_kernel_exp (G := R.net) hc hγ
  refine ⟨mkSpecial False ϑ, (Submodule.eq_bot_iff _).mpr fun θ' hθ' =>
    (mem_span_of_special_exp hσd hγ (propertyH_exp c hγ) hC hR (special_mkSpecial hb)
      (fun n hn j k => hw _ _ rfl) (h0.le.trans (graph_biasedZetaSpan_le γ ϑ)) hθ').2 id⟩

/-- The channel vectors `ζ_{m,c}(θ)` with `(p, q, r) = (0, 1, γ)` of a network with biases are
linearly independent at every `θ`. -/
theorem linearIndependent_zeta_exp (γ : ℝ) (θ : R.toArch.Param True) :
    LinearIndependent ℝ fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 θ :=
  Arch.linearIndependent_zeta 0 1 γ θ fun _ => Or.inr ⟨trivial, by simp⟩

/-- **Theorem `thm:conv` (c), with biases.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`, a reading
architecture with the properties `Good` and positive numbers of channels, with biases: there is
a real-analytic `g ≢ 0` on the parameter space such that wherever `g(θ) ≠ 0`, `N(θ)` is the span
of the vectors `ζ_{m,c}(θ)` of the hidden channels, and its dimension is the number of hidden
channels. -/
theorem kernel_eq_span_generic_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good) :
    ∃ g : R.toArch.Param True → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 →
        (R.toArch.family True (fun z => c * Real.exp (γ * z)) ∅).kernel θ
            = Submodule.span ℝ (Set.range fun h : R.toArch.Hidden =>
              Arch.zeta 0 1 γ h.1.1 h.2 θ) ∧
          finrank ℝ ((R.toArch.family True (fun z => c * Real.exp (γ * z)) ∅).kernel θ)
            = Fintype.card R.toArch.Hidden := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hσ : AnalyticOnNhd ℝ σ Set.univ := Graph.analyticOnNhd_exp c γ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_span_exp (R := R) hc hγ hC hR
  have hn : finrank ℝ ((R.toArch.family True σ ∅).kernel θ₀) ≤ Fintype.card R.toArch.Hidden := by
    rw [h0, finrank_span_eq_card (linearIndependent_zeta_exp γ θ₀)]
  obtain ⟨g, hg, hg0, hgK⟩ := (R.toArch.family True σ ∅).exists_analytic_finrank_kernel_le
    dom_all (analyticOnNhd_field hσ) hn
  refine ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ => ?_⟩
  have hle : Submodule.span ℝ (Set.range fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 θ)
      ≤ (R.toArch.family True σ ∅).kernel θ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact Arch.zeta_mem_kernel (propertyH_exp c hγ) (fun z _ => hσd z) h.1.2 h.2
      (Or.inl trivial) _
  have hfr := finrank_span_eq_card (linearIndependent_zeta_exp γ θ)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hfr]; exact hgK θ hθ)
  exact ⟨heq.symm, by rw [← heq, hfr]⟩

/-- **Theorem `thm:conv` (c), without biases.** For `σ(z) = c e^{γ z}`, `c, γ ≠ 0`: there is a
real-analytic `g ≢ 0` on the parameter space of the network without biases such that `N(θ) = 0`
wherever `g(θ) ≠ 0`. -/
theorem kernel_eq_bot_generic_exp (hc : c ≠ 0) (hγ : γ ≠ 0) (hC : ∀ n ≤ R.L + 1, 0 < R.C n)
    (hR : R.Good) :
    ∃ g : R.toArch.Param False → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θ, g θ ≠ 0) ∧
      ∀ θ, g θ ≠ 0 → (R.toArch.family False (fun z => c * Real.exp (γ * z)) ∅).kernel θ = ⊥ := by
  have hσ : AnalyticOnNhd ℝ (fun z => c * Real.exp (γ * z)) Set.univ :=
    Graph.analyticOnNhd_exp c γ
  obtain ⟨θ₀, h0⟩ := exists_kernel_eq_bot_exp (R := R) hc hγ hC hR
  have hn : finrank ℝ ((R.toArch.family False (fun z => c * Real.exp (γ * z)) ∅).kernel θ₀)
      ≤ 0 := by rw [h0, finrank_bot]
  obtain ⟨g, hg, hg0, hgn⟩ :=
    (R.toArch.family False (fun z => c * Real.exp (γ * z)) ∅).exists_analytic_finrank_kernel_le
      dom_all (analyticOnNhd_field hσ) hn
  exact ⟨g, hg, ⟨θ₀, hg0⟩, fun θ hθ =>
    Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgn θ hθ))⟩

/-- **The channel laws are complete** (Theorem `thm:conv` (c) with biases, by
Theorem `app-thm:M`): for `σ(z) = c e^{γ z}` with biases, every conservation law on an open set
`U` is, near every point of `U`, a `C¹` function of the channel laws
`Λ_{m,c} = b^{m+1}_c - (γ/2) |K_{m+1}[:, c, :]|²`. -/
theorem IsLaw.exists_eq_comp_Lambda_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) {U : Set (R.toArch.Param True)}
    {H : R.toArch.Param True → ℝ}
    (hH : (R.toArch.family True (fun z => c * Real.exp (γ * z)) ∅).IsLaw U H)
    {θ₀ : R.toArch.Param True} (hθ₀ : θ₀ ∈ U) :
    ∃ N ∈ 𝓝 θ₀, ∃ W : Set (R.toArch.Hidden → ℝ), IsOpen W ∧
      ∃ Ψ : (R.toArch.Hidden → ℝ) → ℝ, ContDiffOn ℝ 1 Ψ W ∧
        ∀ θ ∈ N, (fun h : R.toArch.Hidden => Arch.Lambda 0 1 γ h.1.1 h.2 θ) ∈ W ∧
          H θ = Ψ fun h : R.toArch.Hidden => Arch.Lambda 0 1 γ h.1.1 h.2 θ := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hσd : Differentiable ℝ σ :=
    fun z => (Graph.analyticOnNhd_exp c γ z (Set.mem_univ _)).differentiableAt
  obtain ⟨g, hg, ⟨θ₁, hθ₁⟩, hgK⟩ := kernel_eq_span_generic_exp (R := R) hc hγ hC hR
  have hdense : Dense {θ | g θ ≠ 0} := Family.dense_ne_zero_of_analytic hg hθ₁
  set m := Fintype.card R.toArch.Hidden with hm
  let e : R.toArch.Hidden ≃ Fin m := Fintype.equivFin R.toArch.Hidden
  let Hs : Fin m → R.toArch.Param True → ℝ := fun j =>
    Arch.Lambda 0 1 γ (e.symm j).1.1 (e.symm j).2
  have hlaw : ∀ j, (R.toArch.family True σ ∅).IsLaw U (Hs j) := fun j =>
    (Arch.isLaw_Lambda (propertyH_exp c hγ) (fun z _ => hσd z) (e.symm j).1.2 (e.symm j).2
      (Or.inl trivial)).mono hH.isOpen (Set.subset_univ U)
  have hgrad : ∀ θ, (fun j => ∇ (Hs j) θ)
      = fun j => Arch.zeta 0 1 γ (e.symm j).1.1 (e.symm j).2 θ := fun θ =>
    funext fun j => Arch.gradient_Lambda 0 1 γ (e.symm j).1.2 (e.symm j).2 θ
  have hli : ∀ θ ∈ U, LinearIndependent ℝ fun j => ∇ (Hs j) θ := fun θ _ => by
    rw [hgrad]
    exact (linearIndependent_zeta_exp γ θ).comp _ e.symm.injective
  have hrange : ∀ θ, (Set.range fun j => ∇ (Hs j) θ)
      = Set.range fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 θ := by
    intro θ
    rw [hgrad]
    ext w
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨e h, congrArg (fun h' : R.toArch.Hidden => Arch.zeta 0 1 γ h'.1.1 h'.2 θ)
        (e.symm_apply_apply h)⟩
  obtain ⟨N, hN', W, hW, Ψ, hΨ, hall⟩ :=
    Family.IsLaw.exists_eq_comp_of_kernel_eq_span hlaw hli (S := {θ | g θ ≠ 0})
      (fun θ _ => hdense.closure_eq ▸ Set.mem_univ θ)
      (fun θ hθ _ => by rw [hrange]; exact (hgK θ hθ).1) hH hθ₀
  let L : (R.toArch.Hidden → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm j)
  refine ⟨N, hN', L ⁻¹' W, hW.preimage L.continuous, fun y => Ψ (L y),
    hΨ.comp L.contDiff.contDiffOn (fun y hy => hy), fun θ hθ => ?_⟩
  exact hall θ hθ

end ReadArch

end Conv

end ConservationLaws
