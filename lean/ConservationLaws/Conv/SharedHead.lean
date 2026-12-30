/-
Theorem `thm:conv` (b), (c) for a last layer with weights shared by all positions.

The network with a shared last layer `f_i = c_i + ∑_{c, π} V_{ic} a^L_c(π)` is the network of the
reading architecture at the parameter `embF θs` whose last kernel is `K_L[i, c, τ] = V_{ic}` for
all offsets `τ` (`ReadArch.embF`): its family is the restriction `sfamily` of the family of the
reading architecture to the linear subspace of these parameters. The kernel of the restricted
family at `θs` is the preimage of the kernel at `embF θs` (Lemma `app-s-lem:sub`).

The parameter of the proof is again special (`Special` allows any last kernel at the offsets
other than the base offset), with `V = Ŵ_{L+1}` at all positions: so `N(embF θs) = 0`, resp.
`N(embF θs) = span ζ_{m,c}(embF θs)`, at this parameter, and the vectors `ζ_{m,c}(embF θs)` lie
in the subspace (their last kernel does not depend on the offset). The genericity is proved in
the parameter space of the shared network.

* `sfamily`, `zetaS`; `kernel_eq_bot_generic_shared_indep3`, `kernel_eq_bot_generic_shared_rat`,
  `kernel_eq_span_generic_shared_exp`, `kernel_eq_bot_generic_shared_exp`.
-/
import ConservationLaws.Conv.KernelExp
import ConservationLaws.Conv.KernelRat

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Conv

open scoped RealInnerProductSpace Gradient Topology Classical
open Finset Module

namespace ReadArch

variable (R : ReadArch) (wb : Prop)

/-- The kernel entries of the shared network: those of the hidden weight layers, and one matrix
`V` for the last weight layer. -/
abbrev SWIdx : Type :=
  (Σ n : Fin R.L, Fin (R.C (n + 1)) × Fin (R.C n) × R.T n) ⊕ (Fin (R.C (R.L + 1)) × Fin (R.C R.L))

/-- The parameters of the shared network. -/
abbrev SParam : Type := EuclideanSpace ℝ (R.SWIdx ⊕ R.toArch.BIdx wb)

variable {R wb}

/-- The shared last kernel, read with natural-number indices. -/
noncomputable def lastN (θs : R.SParam wb) (k j : ℕ) : ℝ :=
  if h : k < R.C (R.L + 1) ∧ j < R.C R.L then θs (Sum.inl (Sum.inr (⟨k, h.1⟩, ⟨j, h.2⟩))) else 0

/-- **The parameter of the reading architecture of a shared network**: the last kernel is `V`
at every offset. -/
noncomputable def embF (θs : R.SParam wb) : R.toArch.Param wb :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl ⟨n, d, d', τ⟩ =>
      if h : n.val < R.L then θs (Sum.inl (Sum.inl ⟨⟨n.val, h⟩, d, d', τ⟩))
      else lastN θs d.val d'.val
    | Sum.inr b => θs (Sum.inr b)

/-- The restriction to the shared parameters: the last kernel at the base offset. -/
noncomputable def res (θ : R.toArch.Param wb) : R.SParam wb :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl (Sum.inl ⟨n, d, d', τ⟩) => θ (Sum.inl ⟨⟨n.val, Nat.lt_succ_of_lt n.isLt⟩, d, d', τ⟩)
    | Sum.inl (Sum.inr (d, d')) => θ (Sum.inl ⟨⟨R.L, Nat.lt_succ_self R.L⟩, d, d', R.t0 R.L⟩)
    | Sum.inr b => θ (Sum.inr b)

/-- `embF` as a continuous linear map. -/
noncomputable def embL : R.SParam wb →L[ℝ] R.toArch.Param wb :=
  LinearMap.toContinuousLinearMap
    { toFun := embF
      map_add' := fun a b => by
        ext i
        rcases i with ⟨n, d, d', τ⟩ | b'
        · simp only [embF, lastN, PiLp.add_apply]
          split_ifs <;> simp
        · simp [embF]
      map_smul' := fun c a => by
        ext i
        rcases i with ⟨n, d, d', τ⟩ | b'
        · simp only [embF, lastN, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp
        · simp [embF] }

@[simp] theorem embL_apply (θs : R.SParam wb) : embL θs = embF θs := rfl

theorem res_embF (θs : R.SParam wb) : res (embF θs) = θs := by
  ext i
  rcases i with (⟨n, d, d', τ⟩ | ⟨d, d'⟩) | b
  · simp [res, embF, n.isLt]
  · simp [res, embF, lastN, d.isLt, d'.isLt]
  · simp [res, embF]

theorem embF_injective : Function.Injective (embF (R := R) (wb := wb)) := fun a b h => by
  rw [← res_embF a, h, res_embF]

theorem kern_embF_lt (θs : R.SParam wb) {n : ℕ} (hn : n < R.L) (d : Fin (R.C (n + 1)))
    (d' : Fin (R.C n)) (τ : R.T n) :
    Arch.kern (embF θs) n d d' τ = θs (Sum.inl (Sum.inl ⟨⟨n, hn⟩, d, d', τ⟩)) := by
  simp [Arch.kern, embF, hn, show n < R.L + 1 by omega]

theorem kern_embF_last (θs : R.SParam wb) (d : Fin (R.C (R.L + 1))) (d' : Fin (R.C R.L))
    (τ : R.T R.L) : Arch.kern (embF θs) R.L d d' τ = θs (Sum.inl (Sum.inr (d, d'))) := by
  simp [Arch.kern, embF, lastN, d.isLt, d'.isLt]

theorem bias_embF (θs : R.SParam wb) (n : ℕ) (d : Fin (R.C (n + 1))) :
    Arch.bias (embF θs) n d
      = if h : n < R.L + 1 ∧ wb then θs (Sum.inr ⟨⟨⟨n, h.1⟩, d⟩, h.2⟩) else 0 := by
  unfold Arch.bias
  split_ifs <;> simp [embF]

/-- Two parameters with the same kernel entries and biases are equal. -/
theorem _root_.ConservationLaws.Conv.Arch.ext_kern_bias {N : Arch} {θ θ' : N.Param wb}
    (hk : ∀ n d d' τ, Arch.kern θ n d d' τ = Arch.kern θ' n d d' τ)
    (hb : ∀ n d, Arch.bias θ n d = Arch.bias θ' n d) : θ = θ' := by
  rw [← sub_eq_zero]
  exact Arch.eq_zero_of_kern_bias (fun n d d' τ => by rw [Arch.kern_sub, hk, sub_self])
    (fun n d => by rw [Arch.bias_sub, hb, sub_self])

/-- A parameter whose last kernel does not depend on the offset is in the image of `embF`. -/
theorem embF_res {θ : R.toArch.Param wb}
    (hθ : ∀ d d' τ, Arch.kern θ R.L d d' τ = Arch.kern θ R.L d d' (R.t0 R.L)) :
    embF (res θ) = θ := by
  refine Arch.ext_kern_bias (fun n d d' τ => ?_) (fun n d => ?_)
  · rcases lt_trichotomy n R.L with h | rfl | h
    · rw [kern_embF_lt _ h]
      simp [res, Arch.kern, show n < R.L + 1 by omega]
    · rw [kern_embF_last, hθ]
      simp [res, Arch.kern]
    · rw [Arch.kern_of_lt (by show R.L + 1 ≤ n; omega), Arch.kern_of_lt (by show R.L + 1 ≤ n; omega)]
  · rw [bias_embF]
    unfold Arch.bias
    split_ifs <;> simp [res]

variable (σ : ℝ → ℝ)

variable (R wb) in
/-- **The convolutional network with a shared last layer** `f_i = c_i + ∑_{c, π} V_{ic} a^L_c(π)`,
as a family on its own parameter space. -/
noncomputable def sfamily : Family (R.SParam wb) R.toArch.Input R.toArch.Output :=
  (R.toArch.family wb σ ∅).comap embF

variable {σ}

theorem mem_kernel_sfamily_iff (hσ : Differentiable ℝ σ) {θs v : R.SParam wb} :
    v ∈ (sfamily R wb σ).kernel θs ↔ embF v ∈ (R.toArch.family wb σ ∅).kernel (embF θs) := by
  have hd : HasFDerivAt (embF (R := R) (wb := wb)) (embL : R.SParam wb →L[ℝ] _) θs :=
    embL.hasFDerivAt
  rw [sfamily, Family.mem_kernel_comap_iff _ hd.differentiableAt
    (fun x _ o => Arch.differentiableAt_pre (fun z _ => hσ z)
      (fun _ _ _ _ => Set.notMem_empty _) R.L le_rfl o.1 o.2), hd.fderiv]
  rfl

theorem sdom_all (θs : R.SParam wb) (x : R.toArch.Input) : x ∈ (sfamily R wb σ).dom θs :=
  fun _ _ _ _ => Set.notMem_empty _

theorem analyticOnNhd_sfield (hσ : AnalyticOnNhd ℝ σ Set.univ) (x : R.toArch.Input)
    (o : R.toArch.Output) :
    AnalyticOnNhd ℝ (fun θs => (sfamily R wb σ).field θs x o) Set.univ :=
  analyticOnNhd_gradient fun θs _ =>
    (analyticAt_pre hσ x (embL θs) R.L o.1 o.2).comp (embL.analyticAt θs)

/-! ### The parameter of the proof -/

variable (wb) in
/-- The shared parameter of the proof: the hidden kernels of `mkSpecial`, and `V = Ŵ_{L+1}`. -/
noncomputable def mkSharedSpecial (ϑ : R.net.Param) : R.SParam wb :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl (Sum.inl ⟨n, d, d', τ⟩) =>
      if τ = R.t0 n then R.wt ϑ (n := n.val) (by omega) d' d else 0
    | Sum.inl (Sum.inr (d, d')) => R.wt ϑ (n := R.L) le_rfl d' d
    | Sum.inr _ => 0

theorem special_embF_mkSharedSpecial {ϑ : R.net.Param} (hϑ : ∀ v, Graph.bias ϑ v = 0) :
    Special (embF (mkSharedSpecial wb ϑ)) ϑ where
  hid n hn d d' τ := by rw [kern_embF_lt _ hn]; simp [mkSharedSpecial]
  last d d' := by rw [kern_embF_last]; simp [mkSharedSpecial]
  bias n _ d := by
    rw [hϑ, bias_embF]
    split_ifs <;> simp [mkSharedSpecial]

/-! ### Case (b) -/

/-- **Theorem `thm:conv` (b) for a shared last layer**, generic form: if the comparison network
has a parameter with zero biases at which its kernel (with biases) vanishes, then the kernel of
the shared network vanishes outside of the zero set of a real-analytic `g ≢ 0`. -/
theorem kernel_eq_bot_generic_shared_of (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good)
    (hex : ∃ ϑ : R.net.Param, (∀ v, Graph.bias ϑ v = 0) ∧ (R.net.family σ ∅).kernel ϑ = ⊥) :
    ∃ g : R.SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (sfamily R wb σ).kernel θs = ⊥ := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨ϑ, hϑ, h0⟩ := hex
  set θs₀ := mkSharedSpecial wb ϑ
  have h1 : (R.toArch.family wb σ ∅).kernel (embF θs₀) = ⊥ :=
    kernel_eq_bot_of_special hσd hC hR (special_embF_mkSharedSpecial hϑ) h0
  have h2 : (sfamily R wb σ).kernel θs₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have := (mem_kernel_sfamily_iff hσd).mp hv
    rw [h1, Submodule.mem_bot] at this
    exact embF_injective (this.trans (map_zero (embL (R := R) (wb := wb))).symm)
  have hn : finrank ℝ ((sfamily R wb σ).kernel θs₀) ≤ 0 := by rw [h2, finrank_bot]
  obtain ⟨g, hg, hg0, hgn⟩ := (sfamily R wb σ).exists_analytic_finrank_kernel_le sdom_all
    (analyticOnNhd_sfield hσ) hn
  exact ⟨g, hg, ⟨θs₀, hg0⟩, fun θs hθs =>
    Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgn θs hθs))⟩

/-- **Theorem `thm:conv` (b) for a shared last layer, `1, σ, σ'` independent over the
polynomials.** -/
theorem kernel_eq_bot_generic_shared_indep3 (hσ : AnalyticOnNhd ℝ σ Set.univ)
    (hind : Dilation.Indep3 σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) :
    ∃ g : R.SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (sfamily R wb σ).kernel θs = ⊥ := by
  obtain ⟨ϑ, h1, -, h2⟩ := graph_exists_zeroBias_kernel_eq_bot_indep3 (G := R.net) hσ hind
  exact kernel_eq_bot_generic_shared_of hσ hC hR ⟨ϑ, h1, h2⟩

/-- **Theorem `thm:conv` (b) for a shared last layer, `σ` rational without real poles and not a
polynomial.** -/
theorem kernel_eq_bot_generic_shared_rat (hr : AnalyticStatement.IsRat σ)
    (hp : ¬ AnalyticStatement.IsPoly σ) (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) :
    ∃ g : R.SParam wb → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (sfamily R wb σ).kernel θs = ⊥ := by
  obtain ⟨D⟩ := Dilation.exists_ratData hr hp
  exact kernel_eq_bot_generic_shared_of D.analytic hC hR
    (layered_exists_zeroBias_kernel_eq_bot_rat hr hp R.dd (hd_of hC) (Nat.succ_pos _))

/-! ### Case (c) -/

/-- **The channel vectors of the shared network**: the restriction of `ζ_{m,c}(embF θs)`
(`(p, q, r) = (0, 1, γ)`). Its entries are `1` at the bias of the channel and `-γ` times the
outgoing kernel (for the last hidden level: `-γ V[·, c]`). -/
noncomputable def zetaS (γ : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) : R.SParam wb :=
  res (Arch.zeta 0 1 γ h.1.1 h.2 (embF θs))

theorem embF_zetaS (γ : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    embF (zetaS γ h θs) = Arch.zeta 0 1 γ h.1.1 h.2 (embF θs) := by
  refine embF_res fun d d' τ => ?_
  rw [Arch.kern_zeta, Arch.kern_zeta, kern_embF_last, kern_embF_last]

theorem zetaS_mem_kernel {c γ : ℝ} (hγ : γ ≠ 0) (h : R.toArch.Hidden) (θs : R.SParam True) :
    zetaS γ h θs ∈ (sfamily R True (fun z => c * Real.exp (γ * z))).kernel θs := by
  have hσd : Differentiable ℝ (fun z => c * Real.exp (γ * z)) :=
    fun z => (Graph.analyticOnNhd_exp c γ z (Set.mem_univ _)).differentiableAt
  rw [mem_kernel_sfamily_iff hσd, embF_zetaS]
  exact Arch.zeta_mem_kernel (propertyH_exp c hγ) (fun z _ => hσd z) h.1.2 h.2
    (Or.inl trivial) _

theorem linearIndependent_zetaS (γ : ℝ) (θs : R.SParam True) :
    LinearIndependent ℝ fun h : R.toArch.Hidden => zetaS γ h θs := by
  have hli := linearIndependent_zeta_exp (R := R) γ (embF θs)
  have e : (fun h : R.toArch.Hidden => Arch.zeta 0 1 γ h.1.1 h.2 (embF θs))
      = (embL : R.SParam True →L[ℝ] R.toArch.Param True) ∘ fun h => zetaS γ h θs := by
    funext h; simp [embF_zetaS]
  rw [e] at hli
  exact LinearIndependent.of_comp _ hli

variable {c γ : ℝ}

/-- **Theorem `thm:conv` (c) for a shared last layer, with biases.** For `σ(z) = c e^{γ z}`,
`c, γ ≠ 0`: there is a real-analytic `g ≢ 0` on the parameter space of the shared network such
that wherever `g(θs) ≠ 0`, `N(θs)` is spanned by the channel vectors `zetaS γ h θs` of the hidden
channels `h`, and its dimension is the number of hidden channels. -/
theorem kernel_eq_span_generic_shared_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) :
    ∃ g : R.SParam True → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 →
        (sfamily R True (fun z => c * Real.exp (γ * z))).kernel θs
            = Submodule.span ℝ (Set.range fun h : R.toArch.Hidden => zetaS γ h θs) ∧
          finrank ℝ ((sfamily R True (fun z => c * Real.exp (γ * z))).kernel θs)
            = Fintype.card R.toArch.Hidden := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hσ : AnalyticOnNhd ℝ σ Set.univ := Graph.analyticOnNhd_exp c γ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨ϑ, hb, hw, h0⟩ := graph_exists_zeroBias_kernel_exp (G := R.net) hc hγ
  set θs₀ := mkSharedSpecial True ϑ
  have hle : ∀ θs, Submodule.span ℝ (Set.range fun h : R.toArch.Hidden => zetaS γ h θs)
      ≤ (sfamily R True σ).kernel θs := fun θs => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact zetaS_mem_kernel hγ h θs
  have h1 : (sfamily R True σ).kernel θs₀
      = Submodule.span ℝ (Set.range fun h : R.toArch.Hidden => zetaS γ h θs₀) := by
    refine le_antisymm (fun v hv => ?_) (hle θs₀)
    have hv' := (mem_kernel_sfamily_iff hσd).mp hv
    have hm := (mem_span_of_special_exp hσd hγ (propertyH_exp c hγ) hC hR
      (special_embF_mkSharedSpecial hb) (fun n hn j k => hw _ _ rfl)
      (h0.le.trans (graph_biasedZetaSpan_le γ ϑ)) hv').1
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    have hv'' : v = ∑ h, cf h • zetaS γ h θs₀ := embF_injective (by
      have e : embF (∑ h, cf h • zetaS γ h θs₀) = ∑ h, cf h • embF (zetaS γ h θs₀) := by
        rw [← embL_apply, map_sum]
        simp only [map_smul, embL_apply]
      rw [e]
      simp only [embF_zetaS]
      exact hcf.symm)
    rw [hv'']
    exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  have hfr := fun θs => finrank_span_eq_card (linearIndependent_zetaS (R := R) γ θs)
  have hn : finrank ℝ ((sfamily R True σ).kernel θs₀) ≤ Fintype.card R.toArch.Hidden := by
    rw [h1, hfr]
  obtain ⟨g, hg, hg0, hgK⟩ := (sfamily R True σ).exists_analytic_finrank_kernel_le sdom_all
    (analyticOnNhd_sfield hσ) hn
  refine ⟨g, hg, ⟨θs₀, hg0⟩, fun θs hθs => ?_⟩
  have heq := Submodule.eq_of_le_of_finrank_le (hle θs) (by rw [hfr]; exact hgK θs hθs)
  exact ⟨heq.symm, by rw [← heq, hfr]⟩

/-- **Theorem `thm:conv` (c) for a shared last layer, without biases**: `N(θs) = 0` for generic
`θs`. -/
theorem kernel_eq_bot_generic_shared_exp (hc : c ≠ 0) (hγ : γ ≠ 0)
    (hC : ∀ n ≤ R.L + 1, 0 < R.C n) (hR : R.Good) :
    ∃ g : R.SParam False → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → (sfamily R False (fun z => c * Real.exp (γ * z))).kernel θs = ⊥ := by
  set σ : ℝ → ℝ := fun z => c * Real.exp (γ * z) with hσdef
  have hσ : AnalyticOnNhd ℝ σ Set.univ := Graph.analyticOnNhd_exp c γ
  have hσd : Differentiable ℝ σ := fun z => (hσ z (Set.mem_univ _)).differentiableAt
  obtain ⟨ϑ, hb, hw, h0⟩ := graph_exists_zeroBias_kernel_exp (G := R.net) hc hγ
  set θs₀ := mkSharedSpecial False ϑ
  have h2 : (sfamily R False σ).kernel θs₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' := (mem_kernel_sfamily_iff hσd).mp hv
    have := (mem_span_of_special_exp hσd hγ (propertyH_exp c hγ) hC hR
      (special_embF_mkSharedSpecial hb) (fun n hn j k => hw _ _ rfl)
      (h0.le.trans (graph_biasedZetaSpan_le γ ϑ)) hv').2 id
    exact embF_injective (this.trans (map_zero (embL (R := R) (wb := False))).symm)
  have hn : finrank ℝ ((sfamily R False σ).kernel θs₀) ≤ 0 := by rw [h2, finrank_bot]
  obtain ⟨g, hg, hg0, hgn⟩ := (sfamily R False σ).exists_analytic_finrank_kernel_le sdom_all
    (analyticOnNhd_sfield hσ) hn
  exact ⟨g, hg, ⟨θs₀, hg0⟩, fun θs hθs =>
    Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hgn θs hθs))⟩

end ReadArch

end Conv

end ConservationLaws
