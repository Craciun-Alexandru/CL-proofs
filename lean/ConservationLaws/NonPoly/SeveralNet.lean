/-
Lemma `na-lem:several` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`) at the
network level.

The paper's statement: "let `k ≥ 2` and let layer `k - 1` have at least two neurons. If `Q` is a
real polynomial with `Q(a₁) a₂ ∈ V_k` on an open set of parameters, then `Q(σ)` is a
polynomial." Here `V_k` is `lowSpace σ θ (m + 1)` (the constants, the activations of the layer
`m + 1 = k - 1` and the spaces `σ'(u_l) V(u_l)`), and `a₁ = σ(u_{i₁})`, `a₂ = σ(u_{i₂})` for two
neurons `i₁ ≠ i₂` of the layer `m + 1`.

The proof reduces to `several_rowsI` (the two-row form of `Several.lean`, here for `σ` not
rational instead of transcendental): at a parameter `θ₀` where `u_{i₁}` and `u_{i₂}` are not
constant, the rows of `u_{i₁}` and `u_{i₂}` are scaled by `t` and `s`
(`u_{i₁} = t g₁`, `u_{i₂} = s g₂`), and the space `V_k` at the scaled parameter is contained in
`W₀ + ℝ σ(t g₁) + σ'(t g₁) V + ℝ σ(s g₂) + σ'(s g₂) V` with `V = V_{m+1}` at `θ₀` and `W₀` the
span of the constants and the terms of the other neurons (`lowSpace_le_split`), neither of
which depends on `t` or `s`.
-/
import ConservationLaws.NonPoly.LawSplit

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial _root_.ConservationLaws.Dilation

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### The two-row form for `σ` not rational -/

/-- The target space `ℝ P₂(s g₂) + P₁(s g₂) V`. -/
noncomputable def tgtSpaceI {σ : ℝ → ℝ} (A : RelData σ) (g₂ : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ))
    (s : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun x => A.P2.eval (s * g₂ x)}
    ⊔ V.map (LinearMap.mulLeft ℝ (fun x => A.P1.eval (s * g₂ x)))

instance tgtSpaceII_finite {σ : ℝ → ℝ} (A : RelData σ) (g₂ : ℝ → ℝ) (V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ V] (s : ℝ) : Module.Finite ℝ (tgtSpaceI A g₂ V s) := by
  unfold tgtSpaceI
  infer_instance

/-- **Lemma `na-lem:several` for two rows** (with the repairs described in the module
docstring). Let `P₂ σ' + P₁ σ + P₀ = 0` (`RelData`, equation `na-eq:R`), let `g₁, g₂` be
analytic near `[0, 1]` and not constant there, and let `W₀, V` be finite-dimensional spaces of
functions analytic near `[0, 1]`. Suppose that for all `(t, s)` in a box
`Q(σ(t g₁)) σ(s g₂) = w + α₁ σ(t g₁) + σ'(t g₁) y₁ + α₂ σ(s g₂) + σ'(s g₂) y₂` on `[0, 1]`
with `w ∈ W₀`, `y₁, y₂ ∈ V` and constants `α₁, α₂`. Then `Q ∘ σ` is a polynomial. -/
theorem several_rowsI {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (A : RelData σ) (Q : ℝ[X])
    {g₁ g₂ : ℝ → ℝ} (hg₁ : g₁ ∈ An (Icc (0 : ℝ) 1))
    (hg₁c : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g₁ x = c) (hg₂ : g₂ ∈ An (Icc (0 : ℝ) 1))
    (hg₂c : ¬ ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, g₂ x = c) (W₀ V : Submodule ℝ (ℝ → ℝ))
    [Module.Finite ℝ W₀] [Module.Finite ℝ V] (hW₀ : W₀ ≤ An (Icc (0 : ℝ) 1))
    (hV : V ≤ An (Icc (0 : ℝ) 1)) {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂) (hs : s₁ < s₂)
    (hmem : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Ioo s₁ s₂, ∃ w ∈ W₀, ∃ y₁ ∈ V, ∃ y₂ ∈ V, ∃ α₁ α₂ : ℝ,
      ∀ x ∈ Icc (0 : ℝ) 1, Q.eval (σ (t * g₁ x)) * σ (s * g₂ x)
        = w x + α₁ * σ (t * g₁ x) + deriv σ (t * g₁ x) * y₁ x + α₂ * σ (s * g₂ x)
          + deriv σ (s * g₂ x) * y₂ x) :
    ∃ T : ℝ[X], ∀ z, Q.eval (σ z) = T.eval z := by
  -- the scales `t_n → t₁` of the row of `u₁`
  set tn : ℕ → ℝ := fun n => t₁ + (t₂ - t₁) / ((n : ℝ) + 2) with htn
  have htn_mem : ∀ n, tn n ∈ Ioo t₁ t₂ := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 < (t₂ - t₁) / ((n : ℝ) + 2) := div_pos (by linarith) hpos
    have h2 : (t₂ - t₁) / ((n : ℝ) + 2) < t₂ - t₁ := by
      rw [div_lt_iff₀ hpos]
      have : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
      nlinarith
    exact ⟨by simp only [htn]; linarith, by simp only [htn]; linarith⟩
  have htn_tendsto : Tendsto tn atTop (𝓝[≠] t₁) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (t₂ - t₁) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (t₂ - t₁)).comp
          (tendsto_add_atTop_nat 2)
        refine this.congr fun n => ?_
        simp
      simpa using (tendsto_const_nhds (x := t₁)).add h0
    · exact ne_of_gt (htn_mem n).1
  -- the good scales of the row of `u₂`
  set Pn : ℕ → ℝ → Prop := fun n s => ∀ α ∈ coefSpace σ Q g₁ W₀ V (tn n),
    ∀ y ∈ coefSpace σ Q g₁ W₀ V (tn n), ∀ v ∈ coefSpace σ Q g₁ W₀ V (tn n),
      (∀ x ∈ Icc (0 : ℝ) 1, α x * σ (s * g₂ x) + y x * deriv σ (s * g₂ x) + v x = 0) →
      ∀ x ∈ Icc (0 : ℝ) 1, y x * A.P1.eval (s * g₂ x) = α x * A.P2.eval (s * g₂ x)
  have hPn : ∀ n s', ∀ᶠ s in 𝓝[≠] s', Pn n s := fun n s' =>
    sepRelI_dense hσ A hg₂ hg₂c _ (coefSpace_le_An hσ Q hg₁ hW₀ hV (tn n)) s'
  have hJ : (Ioo s₁ s₂ ∩ {0}ᶜ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : Ioo s₁ s₂ ⊆ {0} := fun r hr => by
      by_contra h0
      exact (hne ▸ (⟨hr, h0⟩ : r ∈ Ioo s₁ s₂ ∩ {0}ᶜ) : r ∈ (∅ : Set ℝ))
    exact (Ioo_infinite hs) ((finite_singleton 0).subset hsub)
  obtain ⟨s₀, ⟨hs₀, hs₀0⟩, hgood⟩ :=
    exists_common_good hPn (isOpen_Ioo.inter isOpen_compl_singleton) hJ
  -- the membership along the row of `u₁`
  have hmemT : ∀ n, MemOn (tgtSpaceI A g₂ V s₀) (Icc (0 : ℝ) 1)
      (fun x => Q.eval (σ (tn n * g₁ x)) * A.P2.eval (s₀ * g₂ x)) := by
    intro n
    obtain ⟨w, hw, y₁, hy₁, y₂, hy₂, α₁, α₂, hrel⟩ := hmem (tn n) (htn_mem n) s₀ hs₀
    have hα : (fun x => Q.eval (σ (tn n * g₁ x))) - α₂ • (fun _ => (1 : ℝ))
        ∈ coefSpace σ Q g₁ W₀ V (tn n) := by
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _)))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    have hy : -y₂ ∈ coefSpace σ Q g₁ W₀ V (tn n) :=
      Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hy₂)))))
    have hv : -(w + α₁ • (fun x => σ (tn n * g₁ x)) + (fun x => deriv σ (tn n * g₁ x)) * y₁)
        ∈ coefSpace σ Q g₁ W₀ V (tn n) := by
      refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
          (Submodule.mem_sup_left (Submodule.mem_sup_left hw))))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right
          (Submodule.mem_span_singleton_self _)))
      · exact Submodule.mem_sup_right ⟨y₁, hy₁, rfl⟩
    have hconc := hgood n _ hα _ hy _ hv (fun x hx => by
      have := hrel x hx
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, Pi.mul_apply,
        smul_eq_mul, mul_one]
      linear_combination this)
    refine ⟨α₂ • (fun x => A.P2.eval (s₀ * g₂ x)) - (fun x => A.P1.eval (s₀ * g₂ x)) * y₂,
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right ⟨y₂, hy₂, rfl⟩),
      fun x hx => ?_⟩
    have := hconc x hx
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, smul_eq_mul,
      mul_one] at this ⊢
    linear_combination -this
  have hfreq : ∃ᶠ t in 𝓝[≠] t₁, MemOn (tgtSpaceI A g₂ V s₀) (Icc (0 : ℝ) 1)
      (fun x => (fun z => Q.eval (σ z)) (t * g₁ x) * A.P2.eval (s₀ * g₂ x)) :=
    htn_tendsto.frequently (Frequently.of_forall hmemT)
  have hf : AnalyticOnNhd ℝ (fun z => Q.eval (σ z)) univ := fun z _ =>
    (AnalyticOnNhd.eval_polynomial Q _ (mem_univ _)).comp (hσ z (mem_univ _))
  obtain ⟨T, hT, -⟩ := exists_poly_of_frequently hf hfreq
    (infinite_image_ne_zero hg₁ hg₁c hg₂ hg₂c A.hP2 hs₀0)
  exact ⟨T, hT⟩
/-! ### Scaling two rows -/

theorem continuous_rowPart (v : LayeredVertex d) :
    Continuous (rowPart (wb := wb) v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases hi : tgt i = v
  · simp only [hi, ↓reduceIte]
    exact PiLp.continuous_apply 2 _ i
  · simp only [hi, ↓reduceIte]
    exact continuous_const

theorem continuous_rowScale₂ (v : LayeredVertex d) :
    Continuous fun p : ℝ × (layered d wb).Param => rowScale v p.1 p.2 :=
  continuous_snd.add ((continuous_fst.sub continuous_const).smul
    ((continuous_rowPart v).comp continuous_snd))

/-- The constants and the terms of the neurons of the layer `m + 1` other than `i₁, i₂`. -/
noncomputable def otherSpace (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ)
    (hm1 : m + 1 < h + 1) (i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ => 1} ⊔ ⨆ l : {l : Fin (d ⟨m + 1, hm1⟩) // l ≠ i₁ ∧ l ≠ i₂},
    (Submodule.span ℝ {fun x => σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l.1⟩)}
      ⊔ (lowSpace σ θ m (by omega)).map
        (LinearMap.mulLeft ℝ fun x => deriv σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l.1⟩)))

instance otherSpace_finite (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ)
    (hm1 : m + 1 < h + 1) (i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)) :
    Module.Finite ℝ (otherSpace σ θ m hm1 i₁ i₂) := by
  unfold otherSpace
  infer_instance

theorem otherSpace_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ : (layered d wb).Param)
    (m : ℕ) (hm1 : m + 1 < h + 1) (i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)) (S : Set ℝ) :
    otherSpace σ θ m hm1 i₁ i₂ ≤ An S := by
  refine sup_le ?_ (iSup_le fun l => sup_le ?_ ?_)
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun _ _ => analyticAt_const)
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr fun x _ => ?_)
    exact (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x)
  · rintro _ ⟨y, hy, rfl⟩ x hx
    exact ((hσ.deriv _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x)).mul
      (lowSpace_le_An hσ θ m _ S hy x hx)

/-- **`V_{m+2}` at a parameter with two scaled rows** lies in a sum of spaces which depend on the
scales only through `σ(t g₁)`, `σ'(t g₁)`, `σ(s g₂)`, `σ'(s g₂)`. -/
theorem lowSpace_le_split {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ}
    (hm1 : m + 1 < h + 1) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)} {θ θ' : (layered d wb).Param}
    (hagree : ∀ idx, (tgt idx).1.val ≤ m → θ' idx = θ idx) {t s : ℝ}
    (hu₁ : ∀ x, pa σ θ' x ⟨⟨m + 1, hm1⟩, i₁⟩ = t * pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩)
    (hu₂ : ∀ x, pa σ θ' x ⟨⟨m + 1, hm1⟩, i₂⟩ = s * pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩)
    (hu : ∀ l, l ≠ i₁ → l ≠ i₂ → ∀ x,
      pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩ = pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩) :
    lowSpace σ θ' (m + 1) hm1 ≤
      otherSpace σ θ m hm1 i₁ i₂
        ⊔ Submodule.span ℝ {fun x => σ (t * pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩)}
        ⊔ (lowSpace σ θ m (by omega)).map
          (LinearMap.mulLeft ℝ fun x => deriv σ (t * pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩))
        ⊔ Submodule.span ℝ {fun x => σ (s * pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩)}
        ⊔ (lowSpace σ θ m (by omega)).map
          (LinearMap.mulLeft ℝ fun x => deriv σ (s * pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩)) := by
  have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
  have hvar : ∀ l, ∀ y ∈ varSp σ θ' ⟨⟨m + 1, hm1⟩, l⟩, y ∈ lowSpace σ θ m (by omega) := by
    rintro l _ ⟨g, rfl⟩
    exact fderiv_mem_lowSpace hσ hd hm1 l hagree g
  refine sup_le ?_ (iSup_le fun l => sup_le ?_ ?_)
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr ?_)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))))
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr ?_)
    simp only [hne, ↓reduceIte]
    by_cases h1 : l = i₁
    · subst h1
      have e : (fun x => σ (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩))
          = fun x => σ (t * pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩) := funext fun x => by rw [hu₁]
      rw [e]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    by_cases h2 : l = i₂
    · subst h2
      have e : (fun x => σ (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩))
          = fun x => σ (s * pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩) := funext fun x => by rw [hu₂]
      rw [e]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have e : (fun x => σ (pa σ θ' x ⟨⟨m + 1, hm1⟩, l⟩))
        = fun x => σ (pa σ θ x ⟨⟨m + 1, hm1⟩, l⟩) := funext fun x => by rw [hu l h1 h2]
    rw [e]
    refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_right ?_))))
    exact Submodule.mem_iSup_of_mem ⟨l, h1, h2⟩
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := hvar l y hy
    by_cases h1 : l = i₁
    · subst h1
      refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
        ⟨y, hy', ?_⟩))
      funext x
      simp [hu₁]
    by_cases h2 : l = i₂
    · subst h2
      refine Submodule.mem_sup_right ⟨y, hy', ?_⟩
      funext x
      simp [hu₂]
    refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_right ?_))))
    refine Submodule.mem_iSup_of_mem ⟨l, h1, h2⟩ (Submodule.mem_sup_right ⟨y, hy', ?_⟩)
    funext x
    simp [hu l h1 h2]

/-- **Lemma `na-lem:several`.** Let `σ` satisfy `(na-eq:R)` (`RelData`), let `i₁ ≠ i₂` be two
neurons of the layer `m + 1`, and let `Q(a₁) a₂ ∈ V_{m+2}` on a nonempty open set of
parameters. Then `Q ∘ σ` is a polynomial. -/
theorem several_net {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (A : RelData σ) (Q : ℝ[X]) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {m : ℕ}
    (hm1 : m + 1 < h + 1) {i₁ i₂ : Fin (d ⟨m + 1, hm1⟩)} (h12 : i₁ ≠ i₂)
    {O : Set (layered d wb).Param} (hO : IsOpen O) (hOne : O.Nonempty)
    (hmem : ∀ θ ∈ O, (fun x => Q.eval (σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i₁⟩))
      * σ (pa σ θ x ⟨⟨m + 1, hm1⟩, i₂⟩)) ∈ lowSpace σ θ (m + 1) hm1) :
    ∃ T : ℝ[X], ∀ z, Q.eval (σ z) = T.eval z := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set N₁ : LayeredVertex d := ⟨⟨m + 1, hm1⟩, i₁⟩ with hN₁
  set N₂ : LayeredVertex d := ⟨⟨m + 1, hm1⟩, i₂⟩ with hN₂
  have hN12 : N₁ ≠ N₂ := fun e => h12 (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
  -- a parameter where `u_{i₁}` and `u_{i₂}` are not constant
  have hO1 := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i₁
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty O hO hOne
  have hO2 := (dense_nonconst_comp (Ψ := id) hσ hc hd hd0 analyticOnNhd_id hm1 i₂
    (e₀ := onesParam) (fun _ _ => rfl)).inter_open_nonempty _
    (hO.inter (isOpen_nonconst_comp (Ψ := id) hσ.continuous continuous_id N₁)) hO1
  obtain ⟨θ₀, ⟨hθ₀O, hθ₀1⟩, hθ₀2⟩ := hO2
  set g₁ : ℝ → ℝ := fun x => pa σ θ₀ x N₁ with hg₁
  set g₂ : ℝ → ℝ := fun x => pa σ θ₀ x N₂ with hg₂
  -- the scaled parameters
  set Θ : ℝ × ℝ → (layered d wb).Param := fun p => rowScale N₁ p.1 (rowScale N₂ p.2 θ₀) with hΘ
  have hΘc : Continuous Θ := (continuous_rowScale₂ N₁).comp (continuous_fst.prodMk
    ((continuous_rowScale₂ N₂).comp (continuous_snd.prodMk continuous_const)))
  have hΘ1 : Θ (1, 1) = θ₀ := by simp [hΘ, rowScale_one]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO.preimage hΘc) (1, 1) (by
    show Θ (1, 1) ∈ O
    rw [hΘ1]
    exact hθ₀O)
  have hlt : ∀ x, x ≠ N₁ → x.1.val ≤ N₁.1.val → x ≠ N₂ → x.1.val ≤ N₂.1.val → ∀ (ζ : ℝ × ℝ) (y : ℝ),
      pa σ (rowScale N₁ ζ.1 (rowScale N₂ ζ.2 θ₀)) y x = pa σ θ₀ y x := by
    intro x h1 h1' h2 h2' ζ y
    rw [pa_rowScale_of_ne σ h1' h1, pa_rowScale_of_ne σ h2' h2]
  refine several_rowsI hσ A Q (g₁ := g₁) (g₂ := g₂) (fun x _ => analyticAt_pa_input hσ θ₀ N₁ x)
    (nonconst_Icc hσ θ₀ N₁ hθ₀1) (fun x _ => analyticAt_pa_input hσ θ₀ N₂ x)
    (nonconst_Icc hσ θ₀ N₂ hθ₀2) (otherSpace σ θ₀ m hm1 i₁ i₂) (lowSpace σ θ₀ m (by omega))
    (otherSpace_le_An hσ θ₀ m hm1 i₁ i₂ _) (lowSpace_le_An hσ θ₀ m _ _)
    (t₁ := 1 - ε) (t₂ := 1 + ε) (s₁ := 1 - ε) (s₂ := 1 + ε) (by linarith) (by linarith) ?_
  intro t ht s hs
  have hts : Θ (t, s) ∈ O := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
  have hagree : ∀ idx, (tgt idx).1.val ≤ m → Θ (t, s) idx = θ₀ idx := by
    intro idx hidx
    have h1 : tgt idx ≠ N₁ := fun e => by
      rw [e] at hidx
      have : m + 1 ≤ m := hidx
      omega
    have h2 : tgt idx ≠ N₂ := fun e => by
      rw [e] at hidx
      have : m + 1 ≤ m := hidx
      omega
    simp only [hΘ]
    rw [rowScale_apply_of_ne h1, rowScale_apply_of_ne h2]
  have hu₁ : ∀ x, pa σ (Θ (t, s)) x N₁ = t * pa σ θ₀ x N₁ := fun x => by
    simp only [hΘ]
    rw [pa_rowScale_self, pa_rowScale_of_ne (v := N₂) (w := N₁) σ le_rfl hN12]
  have hu₂ : ∀ x, pa σ (Θ (t, s)) x N₂ = s * pa σ θ₀ x N₂ := fun x => by
    simp only [hΘ]
    rw [pa_rowScale_of_ne (v := N₁) (w := N₂) σ le_rfl hN12.symm, pa_rowScale_self]
  have hu : ∀ l, l ≠ i₁ → l ≠ i₂ → ∀ x,
      pa σ (Θ (t, s)) x ⟨⟨m + 1, hm1⟩, l⟩ = pa σ θ₀ x ⟨⟨m + 1, hm1⟩, l⟩ := by
    intro l h1 h2 x
    exact hlt _ (fun e => h1 (eq_of_heq (Sigma.mk.inj_iff.mp e).2)) le_rfl
      (fun e => h2 (eq_of_heq (Sigma.mk.inj_iff.mp e).2)) le_rfl (t, s) x
  have hF := hmem _ hts
  have e : (fun x => Q.eval (σ (pa σ (Θ (t, s)) x N₁)) * σ (pa σ (Θ (t, s)) x N₂))
      = fun x => Q.eval (σ (t * g₁ x)) * σ (s * g₂ x) :=
    funext fun x => by rw [hu₁, hu₂]
  rw [e] at hF
  have hS := lowSpace_le_split hσd hd hm1 hagree hu₁ hu₂ hu hF
  obtain ⟨a4, ha4, b5, hb5, hsum⟩ := Submodule.mem_sup.mp hS
  obtain ⟨y₂, hy₂, rfl⟩ := hb5
  obtain ⟨a3, ha3, b4, hb4, rfl⟩ := Submodule.mem_sup.mp ha4
  obtain ⟨α₂, rfl⟩ := Submodule.mem_span_singleton.mp hb4
  obtain ⟨a2, ha2, b3, hb3, rfl⟩ := Submodule.mem_sup.mp ha3
  obtain ⟨y₁, hy₁, rfl⟩ := hb3
  obtain ⟨w, hw, b2, hb2, rfl⟩ := Submodule.mem_sup.mp ha2
  obtain ⟨α₁, rfl⟩ := Submodule.mem_span_singleton.mp hb2
  refine ⟨w, hw, y₁, hy₁, y₂, hy₂, α₁, α₂, fun x _ => ?_⟩
  have := congrFun hsum x
  simp only [Pi.add_apply, Pi.smul_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
    smul_eq_mul] at this
  rw [← this]

end NonPoly

end ConservationLaws
