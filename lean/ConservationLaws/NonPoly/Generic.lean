/-
Locality and genericity facts for the scalar networks inside a layered network, used in the
proof of Theorem `app-thm:nonpoly` (sections/appendix/c-no-laws.tex, Subsection
`app-sec:laws`), and the fact quoted in the proof of Theorem `app-thm:kernel`, paragraph "The
domain": for almost every `θ` the hidden pre-activations are not constant in the input.

* `pa_congr`, `fderiv_pa_congr`, `gradient_pa_congr`: `u_v` and its gradient depend only on
  the parameters of the network ending at `v`.
* `gradient_pa_apply_eq_zero`: the gradient of `u_v` vanishes outside these parameters.
* `onesParam`: all weights `1`, all biases `0`; at this parameter the pre-activations of a
  layer `m + 1` are `cv σ d m x`, with `cv 0 x = x` and `cv (m + 1) x = d_{m+1} σ(cv m x)`, and
  they are not constant in `x` if `σ` is analytic and not constant (`cv_nonconst`).
* `dense_ne_zero`: a real-analytic function on a normed space which is not identically zero
  does not vanish on a dense set.
* `isOpen_nonconst_comp`, `dense_nonconst_comp`: for an analytic map `Ψ` which meets the
  parameter `onesParam` on the parameters of the network ending at `v`, the set of `e` for which
  `x ↦ u_v(Ψ(e), x)` is not constant is open and dense.
-/
import ConservationLaws.NonPoly.Exact
import ConservationLaws.NetworkRegularity

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Locality -/

/-- **`u_v` depends only on the parameters of the network ending at `v`.** -/
theorem pa_congr (σ : ℝ → ℝ) {θ θ' : (layered d wb).Param} (x : ℝ) (v : LayeredVertex d)
    (hθ : ∀ i, InNet v i → θ i = θ' i) : pa σ θ x v = pa σ θ' x v := by
  induction v using (layered d wb).acyclic.induction with
  | _ v ih =>
    unfold pa
    rw [Graph.pre_eq, Graph.pre_eq]
    have hb : Graph.bias θ v = Graph.bias θ' v := by
      unfold Graph.bias
      split_ifs with hbv
      · exact hθ _ (Or.inr rfl)
      · rfl
    rw [hb]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hav : (layered d wb).adj a v
    · have hw : Graph.weight θ a v = Graph.weight θ' a v := by
        simp only [Graph.weight, hav, ↓reduceDIte]
        exact hθ _ (Or.inr rfl)
      have hact : (layered d wb).act σ θ (fun _ => x) a
          = (layered d wb).act σ θ' (fun _ => x) a := by
        unfold Graph.act
        split_ifs with hin
        · rfl
        · have := ih a hav (fun i hi => hθ i (inNet_of_adj hav hi))
          unfold pa at this
          rw [this]
      rw [hw, hact]
    · rw [Graph.weight_of_not_adj θ hav, Graph.weight_of_not_adj θ' hav, zero_mul, zero_mul]

/-- The derivative of `u_v` depends only on the parameters of the network ending at `v`. -/
theorem fderiv_pa_congr (σ : ℝ → ℝ) {θ θ' : (layered d wb).Param} (x : ℝ) (v : LayeredVertex d)
    (hθ : ∀ i, InNet v i → θ i = θ' i) :
    fderiv ℝ (fun ζ => pa σ ζ x v) θ = fderiv ℝ (fun ζ => pa σ ζ x v) θ' := by
  have e : (fun ζ => pa σ ζ x v) = fun ζ => pa σ (ζ + (θ' - θ)) x v := by
    funext ζ
    refine pa_congr σ x v fun i hi => ?_
    simp [hθ i hi]
  conv_lhs => rw [e, fderiv_comp_add_right (f := fun ζ => pa σ ζ x v) (θ' - θ)]
  congr 1
  abel

/-- The gradient of `u_v` depends only on the parameters of the network ending at `v`. -/
theorem gradient_pa_congr (σ : ℝ → ℝ) {θ θ' : (layered d wb).Param} (x : ℝ) (v : LayeredVertex d)
    (hθ : ∀ i, InNet v i → θ i = θ' i) :
    ∇ (fun ζ => pa σ ζ x v) θ = ∇ (fun ζ => pa σ ζ x v) θ' := by
  unfold gradient
  rw [fderiv_pa_congr σ x v hθ]

/-- **The gradient of `u_v` vanishes outside the parameters of the network ending at `v`.** -/
theorem gradient_pa_apply_eq_zero {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (θ : (layered d wb).Param) (x : ℝ) (v : LayeredVertex d) {j : (layered d wb).Index}
    (hj : ¬ InNet v j) : (∇ (fun ζ => pa σ ζ x v) θ) j = 0 := by
  rw [← fderiv_single_eq]
  refine fderiv_pa_eq_zero_of_notMem hσ θ _ x v fun i hi => ?_
  have hij : i ≠ j := fun hij => hj (hij ▸ hi)
  simp [hij]

/-! ### A parameter with nonconstant pre-activations -/

/-- The parameter with all weights `1` and all biases `0`. -/
noncomputable def onesParam : (layered d wb).Param :=
  WithLp.toLp 2 fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr _ => 0

theorem weight_onesParam (a v : LayeredVertex d) :
    Graph.weight (onesParam (d := d) (wb := wb)) a v
      = if (layered d wb).adj a v then 1 else 0 := by
  unfold Graph.weight
  split_ifs <;> rfl

theorem bias_onesParam (v : LayeredVertex d) :
    Graph.bias (onesParam (d := d) (wb := wb)) v = 0 := by
  unfold Graph.bias
  split_ifs <;> rfl

/-- The width of the layer `m`, and `0` beyond the last layer. -/
def wd (d : Fin (h + 1) → ℕ) (m : ℕ) : ℕ := if hm : m < h + 1 then d ⟨m, hm⟩ else 0

/-- The pre-activations at `onesParam`: `cv 0 x = x`, `cv (m + 1) x = d_{m+1} σ(cv m x)`. -/
noncomputable def cv (σ : ℝ → ℝ) (d : Fin (h + 1) → ℕ) : ℕ → ℝ → ℝ
  | 0, x => x
  | m + 1, x => (wd d (m + 1) : ℝ) * σ (cv σ d m x)

/-- **The pre-activations of the layer `m + 1` at `onesParam`** are `cv m`. -/
theorem pa_onesParam (σ : ℝ → ℝ) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) (x : ℝ) :
    ∀ (m : ℕ) (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩)),
      pa σ (onesParam (d := d) (wb := wb)) x ⟨⟨m + 1, hm⟩, j⟩ = cv σ d m x := by
  intro m
  induction m with
  | zero =>
    intro hm j
    unfold pa
    rw [layered.pre_eq_layer σ _ _ (ℓ' := ⟨0, by omega⟩) rfl, bias_onesParam, add_zero]
    have hact : ∀ i : Fin (d ⟨0, by omega⟩), (layered d wb).act σ onesParam (fun _ => x)
        ⟨⟨0, by omega⟩, i⟩ = x := fun i => by
      rw [Graph.act_of_isInput _ _ _ ((layered.isInput_iff hd _).mpr rfl)]
    have hadj : ∀ i : Fin (d ⟨0, by omega⟩),
        (layered d wb).adj ⟨⟨0, by omega⟩, i⟩ ⟨⟨0 + 1, hm⟩, j⟩ := fun i => rfl
    simp only [weight_onesParam, hact, hadj, ↓reduceIte, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (⟨0, by omega⟩ : Fin (h + 1)) = 0 from rfl, hd0]
    simp [cv]
  | succ k ih =>
    intro hm j
    unfold pa
    rw [layered.pre_eq_layer σ _ _ (ℓ' := ⟨k + 1, by omega⟩) rfl, bias_onesParam, add_zero]
    have hact : ∀ i : Fin (d ⟨k + 1, by omega⟩), (layered d wb).act σ onesParam (fun _ => x)
        ⟨⟨k + 1, by omega⟩, i⟩ = σ (cv σ d k x) := fun i => by
      rw [Graph.act_of_not_isInput _ _ _ (fun hin => by
        have := (layered.isInput_iff hd _).mp hin
        simp at this)]
      have := ih (by omega) i
      unfold pa at this
      rw [this]
    have hadj : ∀ i : Fin (d ⟨k + 1, by omega⟩),
        (layered d wb).adj ⟨⟨k + 1, by omega⟩, i⟩ ⟨⟨k + 1 + 1, hm⟩, j⟩ := fun i => rfl
    simp only [weight_onesParam, hact, hadj, ↓reduceIte, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [cv, wd, show k + 1 < h + 1 by omega, ↓reduceDIte]

theorem continuous_cv {σ : ℝ → ℝ} (hσ : Continuous σ) : ∀ m, Continuous (cv σ d m)
  | 0 => continuous_id
  | m + 1 => continuous_const.mul (hσ.comp (continuous_cv hσ m))

/-- An analytic function on `ℝ` which is constant on a nondegenerate interval is constant. -/
theorem eq_of_const_on_Icc {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) {a b c : ℝ} (hab : a < b)
    (hc : ∀ z ∈ Icc a b, σ z = c) (z : ℝ) : σ z = c := by
  have han : AnalyticOnNhd ℝ (fun z => σ z - c) univ := hσ.sub analyticOnNhd_const
  have hev : ∀ᶠ y in 𝓝 ((a + b) / 2), σ y - c = 0 := by
    filter_upwards [Icc_mem_nhds (by linarith : a < (a + b) / 2)
      (by linarith : (a + b) / 2 < b)] with y hy
    rw [hc y hy, sub_self]
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) hev
  exact sub_eq_zero.mp (h0 (mem_univ z))

/-- **The pre-activations at `onesParam` are not constant** if `σ` is analytic and not
constant. -/
theorem cv_nonconst {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (hc : ¬ ∃ c, ∀ z, σ z = c)
    (hd : ∀ ℓ, 0 < d ℓ) : ∀ m, m < h + 1 → ∃ x x', cv σ d m x ≠ cv σ d m x'
  | 0, _ => ⟨0, 1, by simp [cv]⟩
  | m + 1, hm => by
    obtain ⟨x, x', hxx⟩ := cv_nonconst hσ hc hd m (by omega)
    have hcont : Continuous σ := hσ.continuous
    by_contra hall
    push Not at hall
    have hw : (wd d (m + 1) : ℝ) ≠ 0 := by
      simp only [wd, hm, ↓reduceDIte]
      exact_mod_cast (hd _).ne'
    have hconst : ∀ y, σ (cv σ d m y) = σ (cv σ d m x) := fun y => by
      have := hall y x
      simp only [cv] at this
      exact mul_left_cancel₀ hw this
    apply hc
    refine ⟨σ (cv σ d m x), eq_of_const_on_Icc hσ (a := min (cv σ d m x) (cv σ d m x'))
      (b := max (cv σ d m x) (cv σ d m x')) ?_ ?_⟩
    · rcases lt_or_gt_of_ne hxx with hl | hl
      · simp [hl, hl.le]
      · simp [hl, hl.le]
    · intro z hz
      obtain ⟨y, hy⟩ : z ∈ range (cv σ d m) := by
        rcases le_total (cv σ d m x) (cv σ d m x') with hl | hl
        · exact intermediate_value_univ x x' (continuous_cv hcont m) (by simpa [hl] using hz)
        · exact intermediate_value_univ x' x (continuous_cv hcont m) (by simpa [hl] using hz)
      rw [← hy, hconst y]

/-! ### Genericity -/

/-- **A real-analytic function which is not identically zero does not vanish on a dense
set.** -/
theorem dense_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) {e₀ : E} (he₀ : f e₀ ≠ 0) : Dense {e | f e ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨p, hp⟩
  by_contra hne
  apply he₀
  have hev : ∀ᶠ e in 𝓝 p, f e = 0 := by
    filter_upwards [hU.mem_nhds hp] with e he
    by_contra hfe
    exact hne ⟨e, he, hfe⟩
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ p) hev
    (mem_univ e₀)

/-- The set of `e` for which `x ↦ u_v(Ψ(e), x)` is not constant is open. -/
theorem isOpen_nonconst_comp {σ : ℝ → ℝ} (hσ : Continuous σ) {E : Type*} [TopologicalSpace E]
    {Ψ : E → (layered d wb).Param} (hΨ : Continuous Ψ) (v : LayeredVertex d) :
    IsOpen {e | ∃ x x', pa σ (Ψ e) x v ≠ pa σ (Ψ e) x' v} := by
  have : {e | ∃ x x', pa σ (Ψ e) x v ≠ pa σ (Ψ e) x' v}
      = ⋃ x, ⋃ x', {e | pa σ (Ψ e) x v ≠ pa σ (Ψ e) x' v} := by
    ext e; simp
  rw [this]
  refine isOpen_iUnion fun x => isOpen_iUnion fun x' => isOpen_ne_fun ?_ ?_
  · exact (Graph.continuous_pre hσ (fun _ => x) v).comp hΨ
  · exact (Graph.continuous_pre hσ (fun _ => x') v).comp hΨ

/-- **For an analytic map `Ψ` which meets `onesParam` on the parameters of the network ending
at `v`, the set of `e` for which `x ↦ u_v(Ψ(e), x)` is not constant is dense.** -/
theorem dense_nonconst_comp {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hc : ¬ ∃ c, ∀ z, σ z = c) (hd : ∀ ℓ, 0 < d ℓ) (hd0 : d 0 = 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ψ : E → (layered d wb).Param}
    (hΨ : AnalyticOnNhd ℝ Ψ univ) {m : ℕ} (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩))
    {e₀ : E} (he₀ : ∀ i, InNet ⟨⟨m + 1, hm⟩, j⟩ i → Ψ e₀ i = onesParam (d := d) (wb := wb) i) :
    Dense {e | ∃ x x', pa σ (Ψ e) x ⟨⟨m + 1, hm⟩, j⟩ ≠ pa σ (Ψ e) x' ⟨⟨m + 1, hm⟩, j⟩} := by
  obtain ⟨x, x', hxx⟩ := cv_nonconst hσ hc hd m (by omega)
  have hf : AnalyticOnNhd ℝ (fun e => pa σ (Ψ e) x ⟨⟨m + 1, hm⟩, j⟩
      - pa σ (Ψ e) x' ⟨⟨m + 1, hm⟩, j⟩) univ := by
    intro e _
    exact ((Graph.analyticAt_pre hσ (fun _ => x) _ (Ψ e)).comp (hΨ e (mem_univ _))).sub
      ((Graph.analyticAt_pre hσ (fun _ => x') _ (Ψ e)).comp (hΨ e (mem_univ _)))
  have h0 : pa σ (Ψ e₀) x ⟨⟨m + 1, hm⟩, j⟩ - pa σ (Ψ e₀) x' ⟨⟨m + 1, hm⟩, j⟩ ≠ 0 := by
    rw [pa_congr σ x _ he₀, pa_congr σ x' _ he₀, pa_onesParam σ hd hd0 x m hm j,
      pa_onesParam σ hd hd0 x' m hm j]
    exact sub_ne_zero.mpr hxx
  refine (dense_ne_zero hf h0).mono fun e he => ⟨x, x', fun h' => ?_⟩
  simp only [mem_ofPred_eq] at he
  exact he (by simp only [h', sub_self])

end NonPoly

end ConservationLaws
