/-
Scaling one row, and the function spaces used for Lemma `na-lem:sep` in the proof of Theorem
`app-thm:nonpoly` (sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`).

* `rowScale v s θ`: the row of `v` (its incoming weights and its bias) multiplied by `s`. Then
  `u_v` is multiplied by `s` (`pa_rowScale_self`), and the pre-activations of the neurons whose
  networks do not contain this row are unchanged (`pa_rowScale_of_ne`).
* `lowSpace σ θ m`: the constants, the activations `a_l` of the layer `m` (the input `x` if
  `m = 0`) and the spaces `σ'(u_l) V(u_l)`. It contains the variations of every neuron of the
  layer `m + 1`, at every parameter which agrees with `θ` up to the layer `m`
  (`fderiv_mem_lowSpace`); this is the space `V_k` of the paper, which "does not depend on the
  rows of this layer".
* `repSpace σ θ m i`: `lowSpace + Σ_{j ≠ i} (ℝ σ(u_j) + σ'(u_j) lowSpace)`, the space for the
  row of `u_i` in equation `na-eq:law` (the repaired space of the paper's
  "a space `V` which contains `V_{h-1}` and the constants").
-/
import ConservationLaws.NonPoly.LiftNet

namespace ConservationLaws

namespace NonPoly

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module Filter Polynomial

variable {h : ℕ} {d : Fin (h + 1) → ℕ} {wb : Prop}

/-! ### Scaling one row -/

/-- The row of `v`: the coordinates of `θ` whose neuron is `v`. -/
noncomputable def rowPart (v : LayeredVertex d) (θ : (layered d wb).Param) :
    (layered d wb).Param :=
  WithLp.toLp 2 fun i => if tgt i = v then θ i else 0

/-- **The row of `v` scaled by `s`.** -/
noncomputable def rowScale (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param) :
    (layered d wb).Param :=
  θ + (s - 1) • rowPart v θ

theorem rowScale_apply (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param)
    (i : (layered d wb).Index) :
    rowScale v s θ i = if tgt i = v then s * θ i else θ i := by
  simp only [rowScale, rowPart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem rowScale_one (v : LayeredVertex d) (θ : (layered d wb).Param) : rowScale v 1 θ = θ := by
  simp [rowScale]

theorem continuous_rowScale (v : LayeredVertex d) (θ : (layered d wb).Param) :
    Continuous fun s => rowScale v s θ :=
  continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

theorem rowScale_apply_of_ne {v : LayeredVertex d} {i : (layered d wb).Index}
    (hi : tgt i ≠ v) (s : ℝ) (θ : (layered d wb).Param) : rowScale v s θ i = θ i := by
  rw [rowScale_apply, ite_eq_right hi]

/-- A coordinate of the network ending at `w` does not belong to the row of a neuron `v ≠ w` of
the same or a higher layer. -/
theorem tgt_ne_of_inNet {v w : LayeredVertex d} (hwv : w.1.val ≤ v.1.val) (hne : w ≠ v)
    {i : (layered d wb).Index} (hi : InNet w i) : tgt i ≠ v := by
  intro h
  rcases hi with hlt | heq
  · rw [h] at hlt
    omega
  · exact hne (heq.symm.trans h)

theorem weight_rowScale (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param)
    (a w : LayeredVertex d) :
    Graph.weight (rowScale v s θ) a w
      = if w = v then s * Graph.weight θ a w else Graph.weight θ a w := by
  by_cases hadj : (layered d wb).adj a w
  · have e1 := weight_eq_apply (rowScale v s θ) ⟨(a, w), hadj⟩
    have e2 := weight_eq_apply θ ⟨(a, w), hadj⟩
    simp only at e1 e2
    rw [e1, e2, rowScale_apply]
    rfl
  · simp [Graph.weight_of_not_adj _ hadj]

theorem bias_rowScale (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param)
    (w : LayeredVertex d) :
    Graph.bias (rowScale v s θ) w = if w = v then s * Graph.bias θ w else Graph.bias θ w := by
  by_cases hb : (layered d wb).biased w
  · have e1 := bias_eq_apply (rowScale v s θ) ⟨w, hb⟩
    have e2 := bias_eq_apply θ ⟨w, hb⟩
    simp only at e1 e2
    rw [e1, e2, rowScale_apply]
    rfl
  · simp [Graph.bias, hb]

/-- The pre-activations of the neurons whose networks do not contain the row of `v` are
unchanged. -/
theorem pa_rowScale_of_ne (σ : ℝ → ℝ) {v w : LayeredVertex d} (hwv : w.1.val ≤ v.1.val)
    (hne : w ≠ v) (s : ℝ) (θ : (layered d wb).Param) (x : ℝ) :
    pa σ (rowScale v s θ) x w = pa σ θ x w :=
  pa_congr σ x w fun _ hi => rowScale_apply_of_ne (tgt_ne_of_inNet hwv hne hi) s θ

theorem fderiv_pa_rowScale_of_ne (σ : ℝ → ℝ) {v w : LayeredVertex d} (hwv : w.1.val ≤ v.1.val)
    (hne : w ≠ v) (s : ℝ) (θ : (layered d wb).Param) (x : ℝ) :
    fderiv ℝ (fun ζ => pa σ ζ x w) (rowScale v s θ) = fderiv ℝ (fun ζ => pa σ ζ x w) θ :=
  fderiv_pa_congr σ x w fun _ hi => rowScale_apply_of_ne (tgt_ne_of_inNet hwv hne hi) s θ

/-- **`u_v` is multiplied by `s`.** -/
theorem pa_rowScale_self (σ : ℝ → ℝ) (v : LayeredVertex d) (s : ℝ) (θ : (layered d wb).Param)
    (x : ℝ) : pa σ (rowScale v s θ) x v = s * pa σ θ x v := by
  unfold pa
  rw [Graph.pre_eq, Graph.pre_eq, bias_rowScale, ite_eq_left rfl, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hav : (layered d wb).adj a v
  · have hlt : a.1.val < v.1.val := by
      have : a.1.val + 1 = v.1.val := hav
      omega
    have hact : (layered d wb).act σ (rowScale v s θ) (fun _ => x) a
        = (layered d wb).act σ θ (fun _ => x) a := by
      unfold Graph.act
      split_ifs with hin
      · rfl
      · exact congrArg σ (pa_rowScale_of_ne σ hlt.le (fun h => by rw [h] at hlt; omega) s θ x)
    rw [weight_rowScale, ite_eq_left rfl, hact]
    ring
  · rw [Graph.weight_of_not_adj _ hav, Graph.weight_of_not_adj _ hav]
    ring

/-! ### The space of the rows below a layer -/

/-- **The space `V_{m+1}` of the paper**: the constants, the activations of the layer `m` (the
input `x` if `m = 0`) and `σ'(u_l) V(u_l)` for the neurons `l` of the layer `m`. -/
noncomputable def lowSpace (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ) (hm : m < h + 1) :
    Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {fun _ => 1} ⊔ ⨆ l : Fin (d ⟨m, hm⟩),
    (Submodule.span ℝ {fun x => if m = 0 then x else σ (pa σ θ x ⟨⟨m, hm⟩, l⟩)}
      ⊔ (varSp σ θ ⟨⟨m, hm⟩, l⟩).map
        (LinearMap.mulLeft ℝ fun x => if m = 0 then 0 else deriv σ (pa σ θ x ⟨⟨m, hm⟩, l⟩)))

instance lowSpace_finite (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ) (hm : m < h + 1) :
    Module.Finite ℝ (lowSpace σ θ m hm) := by
  unfold lowSpace
  infer_instance

theorem const_mem_lowSpace (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ) (hm : m < h + 1)
    (c : ℝ) : (fun _ => c) ∈ lowSpace σ θ m hm := by
  have : (fun _ : ℝ => c) = c • fun _ : ℝ => (1 : ℝ) := by funext; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

/-- The variation of `u_l` is analytic in the input. -/
theorem analyticAt_varMap {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ g : (layered d wb).Param)
    (v : LayeredVertex d) (x : ℝ) : AnalyticAt ℝ (varMap σ θ v g) x := by
  show AnalyticAt ℝ (fun ξ => (layered d wb).dpre σ θ (fun _ => ξ) g v) x
  exact Graph.analyticAt_curve_dpre hσ θ (c := fun ξ _ => ξ) (fun _ _ => analyticAt_id) g v x

theorem lowSpace_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ : (layered d wb).Param)
    (m : ℕ) (hm : m < h + 1) (S : Set ℝ) : lowSpace σ θ m hm ≤ Dilation.An S := by
  refine sup_le ?_ (iSup_le fun l => sup_le ?_ ?_)
  · exact Submodule.span_le.mpr (singleton_subset_iff.mpr fun _ _ => analyticAt_const)
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr fun x _ => ?_)
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      exact analyticAt_id
    · simp only [hm0, ↓reduceIte]
      exact (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x)
  · rintro _ ⟨y, ⟨g, rfl⟩, rfl⟩ x _
    refine AnalyticAt.mul ?_ (analyticAt_varMap hσ θ g _ x)
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte]
      exact analyticAt_const
    · simp only [hm0, ↓reduceIte]
      exact (hσ.deriv _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x)

/-- **The variations of a neuron of the layer `m + 1` lie in `lowSpace σ θ m`**, at every
parameter which agrees with `θ` on the rows of the layers up to `m`. -/
theorem fderiv_mem_lowSpace {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (hd : ∀ ℓ, 0 < d ℓ) {m : ℕ}
    (hm : m + 1 < h + 1) (j : Fin (d ⟨m + 1, hm⟩)) {θ θ' : (layered d wb).Param}
    (hagree : ∀ i, (tgt i).1.val ≤ m → θ' i = θ i) (g : (layered d wb).Param) :
    (fun x => fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm⟩, j⟩) θ' g)
      ∈ lowSpace σ θ m (by omega) := by
  have hm' : m < h + 1 := by omega
  have hlow : ∀ (l : Fin (d ⟨m, hm'⟩)) i, InNet (⟨⟨m, hm'⟩, l⟩ : LayeredVertex d) i →
      θ' i = θ i := by
    intro l i hi
    refine hagree i ?_
    rcases hi with hlt | heq
    · exact hlt.le
    · rw [heq]
  have hpa : ∀ l x, pa σ θ' x ⟨⟨m, hm'⟩, l⟩ = pa σ θ x ⟨⟨m, hm'⟩, l⟩ :=
    fun l x => pa_congr σ x _ (hlow l)
  have hdpa : ∀ l x, fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m, hm'⟩, l⟩) θ'
      = fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m, hm'⟩, l⟩) θ :=
    fun l x => fderiv_pa_congr σ x _ (hlow l)
  set A : Fin (d ⟨m, hm'⟩) → ℝ → ℝ :=
    fun l x => if m = 0 then x else σ (pa σ θ x ⟨⟨m, hm'⟩, l⟩) with hA
  set B : Fin (d ⟨m, hm'⟩) → ℝ → ℝ :=
    fun l x => if m = 0 then 0 else deriv σ (pa σ θ x ⟨⟨m, hm'⟩, l⟩) with hB
  have e : (fun x => fderiv ℝ (fun ζ => pa σ ζ x ⟨⟨m + 1, hm⟩, j⟩) θ' g)
      = ∑ l, (Graph.weight g ⟨⟨m, hm'⟩, l⟩ ⟨⟨m + 1, hm⟩, j⟩ • A l
          + Graph.weight θ' ⟨⟨m, hm'⟩, l⟩ ⟨⟨m + 1, hm⟩, j⟩
            • (B l * varMap σ θ ⟨⟨m, hm'⟩, l⟩ g))
        + Graph.bias g ⟨⟨m + 1, hm⟩, j⟩ • (fun _ => (1 : ℝ)) := by
    funext x
    rw [fderiv_pa_succ (k := m) hσ hd θ' g x hm j]
    simp only [hpa, hdpa, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, mul_one, hA, hB]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hm0 : m = 0
    · simp [hm0]
    · simp only [hm0, ↓reduceIte]
      rfl
  rw [e]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun l _ => Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem l ?_))
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  · refine Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem l ?_))
    exact Submodule.mem_sup_right ⟨varMap σ θ _ g, ⟨g, rfl⟩, rfl⟩
  · exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

/-! ### The space for the row of `u_i` in equation `na-eq:law` -/

/-- **The repaired space** for the row of the neuron `i` of the layer `m + 1`:
`V_{m+1} + Σ_{j ≠ i} (ℝ σ(u_j) + σ'(u_j) V_{m+1})`. -/
noncomputable def repSpace (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ) (hm : m + 1 < h + 1)
    (i : Fin (d ⟨m + 1, hm⟩)) : Submodule ℝ (ℝ → ℝ) :=
  lowSpace σ θ m (by omega) ⊔ ⨆ j : {j : Fin (d ⟨m + 1, hm⟩) // j ≠ i},
    (Submodule.span ℝ {fun x => σ (pa σ θ x ⟨⟨m + 1, hm⟩, j.1⟩)}
      ⊔ (lowSpace σ θ m (by omega)).map
        (LinearMap.mulLeft ℝ fun x => deriv σ (pa σ θ x ⟨⟨m + 1, hm⟩, j.1⟩)))

instance repSpace_finite (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ) (hm : m + 1 < h + 1)
    (i : Fin (d ⟨m + 1, hm⟩)) : Module.Finite ℝ (repSpace σ θ m hm i) := by
  unfold repSpace
  infer_instance

theorem repSpace_le_An {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ) (θ : (layered d wb).Param)
    (m : ℕ) (hm : m + 1 < h + 1) (i : Fin (d ⟨m + 1, hm⟩)) (S : Set ℝ) :
    repSpace σ θ m hm i ≤ Dilation.An S := by
  refine sup_le (lowSpace_le_An hσ θ m _ S) (iSup_le fun j => sup_le ?_ ?_)
  · refine Submodule.span_le.mpr (singleton_subset_iff.mpr fun x _ => ?_)
    exact (hσ _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x)
  · rintro _ ⟨y, hy, rfl⟩ x hx
    exact ((hσ.deriv _ (mem_univ _)).comp (analyticAt_pa_input hσ θ _ x)).mul
      (lowSpace_le_An hσ θ m _ S hy x hx)

theorem lowSpace_le_repSpace (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ)
    (hm : m + 1 < h + 1) (i : Fin (d ⟨m + 1, hm⟩)) :
    lowSpace σ θ m (by omega) ≤ repSpace σ θ m hm i := le_sup_left

/-- The term of a neuron `j ≠ i` of the layer `m + 1` lies in the space of the row of `i`. -/
theorem term_mem_repSpace (σ : ℝ → ℝ) (θ : (layered d wb).Param) (m : ℕ) (hm : m + 1 < h + 1)
    {i j : Fin (d ⟨m + 1, hm⟩)} (hji : j ≠ i) (a c : ℝ) {y : ℝ → ℝ}
    (hy : y ∈ lowSpace σ θ m (by omega)) :
    (fun x => a * σ (pa σ θ x ⟨⟨m + 1, hm⟩, j⟩)
        + c * (deriv σ (pa σ θ x ⟨⟨m + 1, hm⟩, j⟩) * y x)) ∈ repSpace σ θ m hm i := by
  have e : (fun x => a * σ (pa σ θ x ⟨⟨m + 1, hm⟩, j⟩)
        + c * (deriv σ (pa σ θ x ⟨⟨m + 1, hm⟩, j⟩) * y x))
      = a • (fun x => σ (pa σ θ x ⟨⟨m + 1, hm⟩, j⟩))
        + c • ((fun x => deriv σ (pa σ θ x ⟨⟨m + 1, hm⟩, j⟩)) * y) := by
    funext x
    simp
  rw [e]
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨j, hji⟩ ?_)
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left
    (Submodule.mem_span_singleton_self _))) (Submodule.smul_mem _ _ (Submodule.mem_sup_right
      ⟨y, hy, rfl⟩))

end NonPoly

end ConservationLaws
