/-
The network split at a layer of width one, as polynomials in the input.
Paper: Appendix E (sections/appendix/e-polynomial.tex), Subsection `pt-sec`, proof of Theorem
`app-thm:analytic` for polynomials without biases, paragraph "Splitting at a layer of width one".

Let `σ = s` be a real polynomial of degree `r`, and consider a network `(d_0, …, d_h)` without
biases at the constant input `x`.

* The forward and backward passes as polynomials in `x`: `layered.prePoly`, `layered.actPoly`,
  `layered.backPoly`, `layered.backSumPoly`, and the polynomial `layered.fieldPoly` whose value
  at `x` is `⟨π, ∇_θ f_θ(x)⟩` (`eval_prePoly`, `eval_backPoly`, `eval_fieldPoly`).
* Degree bounds: `u_v` has degree at most `r^{ℓ-1}` in the layer `ℓ ≥ 1`, and `⟨π, ∇_θ f_θ(x)⟩`
  has degree at most `r^{h-1}` (`natDegree_prePoly_le`, `natDegree_fieldPoly_le`). The coefficient
  of `x^{r^{ℓ-1}}` of `u_v` is the pre-activation `û_v` for the leading term of `σ` at the input
  `1` (`coeff_prePoly`).
-/
import ConservationLaws.Poly.InsertLemma
import ConservationLaws.Poly.SplitAlgebra
import ConservationLaws.BottleneckLayered
import ConservationLaws.Paths.NetSlice

set_option linter.unusedSectionVars false

namespace ConservationLaws

open Filter Topology Set
open _root_.Polynomial
open scoped Classical RealInnerProductSpace Gradient

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### The forward and backward passes as polynomials in the input -/

/-- The pre-activation `u_v` at the constant input `x`, as a polynomial in `x`. -/
noncomputable def prePoly (s : ℝ[X]) (θ : (layered d False).Param) : LayeredVertex d → ℝ[X] :=
  (layered d False).acyclic.fix fun v rec =>
    ∑ a, if hav : (layered d False).adj a v then
      C (Graph.weight θ a v) * (if (layered d False).IsInput a then X else s.comp (rec a hav))
      else 0

/-- The activation `a_v` at the constant input `x`, as a polynomial in `x`. -/
noncomputable def actPoly (s : ℝ[X]) (θ : (layered d False).Param) (a : LayeredVertex d) :
    ℝ[X] :=
  if (layered d False).IsInput a then X else s.comp (prePoly s θ a)

theorem prePoly_eq (s : ℝ[X]) (θ : (layered d False).Param) (v : LayeredVertex d) :
    prePoly s θ v = ∑ a, C (Graph.weight θ a v) * actPoly s θ a := by
  rw [prePoly, WellFounded.fix_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hav : (layered d False).adj a v
  · rw [dite_eq_left hav]; rfl
  · rw [dite_eq_right hav, Graph.weight_of_not_adj θ hav, C_0, zero_mul]

theorem eval_prePoly (s : ℝ[X]) (θ : (layered d False).Param) (x : ℝ) (v : LayeredVertex d) :
    (prePoly s θ v).eval x = (layered d False).pre (fun z => s.eval z) θ (inp x) v := by
  induction v using (layered d False).acyclic.induction with
  | _ v ih =>
    rw [prePoly_eq, pre_eq_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [eval_mul, eval_C]
    by_cases hav : (layered d False).adj a v
    · congr 1
      unfold actPoly
      by_cases ha : (layered d False).IsInput a
      · rw [ite_eq_left ha, eval_X, Graph.act_of_isInput _ _ _ ha]; rfl
      · rw [ite_eq_right ha, eval_comp, ih a hav, Graph.act_of_not_isInput _ _ _ ha]
    · rw [Graph.weight_of_not_adj θ hav, zero_mul, zero_mul]

theorem eval_actPoly (s : ℝ[X]) (θ : (layered d False).Param) (x : ℝ) (a : LayeredVertex d) :
    (actPoly s θ a).eval x = (layered d False).act (fun z => s.eval z) θ (inp x) a := by
  unfold actPoly
  by_cases ha : (layered d False).IsInput a
  · rw [ite_eq_left ha, eval_X, Graph.act_of_isInput _ _ _ ha]; rfl
  · rw [ite_eq_right ha, eval_comp, eval_prePoly, Graph.act_of_not_isInput _ _ _ ha]

/-- The backward value `g_v = ∂u_o/∂u_v` at the constant input `x`, as a polynomial in `x`. -/
noncomputable def backPoly (s : ℝ[X]) (θ : (layered d False).Param) (o : LayeredVertex d) :
    LayeredVertex d → ℝ[X] :=
  (layered d False).wf_flip.fix fun v rec =>
    if v = o then 1
    else (derivative s).comp (prePoly s θ v)
      * ∑ t, if hvt : (layered d False).adj v t then C (Graph.weight θ v t) * rec t hvt else 0

@[simp] theorem backPoly_self (s : ℝ[X]) (θ : (layered d False).Param) (o : LayeredVertex d) :
    backPoly s θ o o = 1 := by
  rw [backPoly, WellFounded.fix_eq, ite_eq_left rfl]

theorem backPoly_eq (s : ℝ[X]) (θ : (layered d False).Param) {o v : LayeredVertex d}
    (hv : v ≠ o) :
    backPoly s θ o v
      = (derivative s).comp (prePoly s θ v) * ∑ t, C (Graph.weight θ v t) * backPoly s θ o t := by
  rw [backPoly, WellFounded.fix_eq, ite_eq_right hv]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hvt : (layered d False).adj v t
  · rw [dite_eq_left hvt]
  · rw [dite_eq_right hvt, Graph.weight_of_not_adj θ hvt, C_0, zero_mul]

theorem eval_backPoly (s : ℝ[X]) (θ : (layered d False).Param) (x : ℝ) (o v : LayeredVertex d) :
    (backPoly s θ o v).eval x = (layered d False).back (fun z => s.eval z) θ (inp x) o v := by
  induction v using (layered d False).wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o
    · subst hv; simp
    · rw [backPoly_eq s θ hv, Graph.back_eq _ _ _ hv, eval_mul, eval_comp, eval_prePoly,
        deriv_eval, eval_finsetSum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [eval_mul, eval_C]
      by_cases hvt : (layered d False).adj v t
      · rw [ih t hvt]
      · rw [Graph.weight_of_not_adj θ hvt, zero_mul, zero_mul]

/-- `S_v = ∑_t w_{vt} g_t` as a polynomial in the input. -/
noncomputable def backSumPoly (s : ℝ[X]) (θ : (layered d False).Param) (o v : LayeredVertex d) :
    ℝ[X] :=
  ∑ t, C (Graph.weight θ v t) * backPoly s θ o t

theorem eval_backSumPoly (s : ℝ[X]) (θ : (layered d False).Param) (x : ℝ)
    (o v : LayeredVertex d) :
    (backSumPoly s θ o v).eval x = backSum (fun z => s.eval z) θ x o v := by
  rw [backSumPoly, backSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C, eval_backPoly]

/-- `⟨π, ∇_θ f^o_θ(x)⟩` as a polynomial in the input `x`. -/
noncomputable def fieldPoly (s : ℝ[X]) (θ : (layered d False).Param) (o : LayeredVertex d)
    (π : (layered d False).Param) : ℝ[X] :=
  ∑ a, ∑ v, C (Graph.weight π a v)
    * (if (layered d False).adj a v then backPoly s θ o v * actPoly s θ a else 0)

theorem eval_fieldPoly (s : ℝ[X]) (θ : (layered d False).Param) (x : ℝ) {o : LayeredVertex d}
    (ho : (layered d False).IsOutput o) (π : (layered d False).Param) :
    (fieldPoly s θ o π).eval x
      = ⟪π, ((layered d False).family (fun z => s.eval z) ∅).field θ (inp x) ⟨o, ho⟩⟫ := by
  rw [Graph.inner_eq]
  have hb : ∑ v, Graph.bias π v * Graph.bias
      (((layered d False).family (fun z => s.eval z) ∅).field θ (inp x) ⟨o, ho⟩) v = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [Graph.bias_of_not_biased π (fun h => h.1), zero_mul]
  rw [hb, add_zero, fieldPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Graph.weight_field (Polynomial.differentiable s), eval_mul, eval_C]
  congr 1
  split_ifs
  · rw [eval_mul, eval_backPoly, eval_actPoly]
  · rw [eval_zero]

/-! ### Degree bounds -/

section degree

variable (hpos : ∀ ℓ, 0 < d ℓ) (s : ℝ[X]) (θ : (layered d False).Param)
include hpos

theorem natDegree_actPoly_le :
    ∀ n : ℕ, ∀ a : LayeredVertex d, a.1.val = n →
      (actPoly s θ a).natDegree ≤ s.natDegree ^ n
  | 0, a, ha => by
    unfold actPoly
    rw [ite_eq_left ((isInput_iff hpos a).2 ha), natDegree_X, pow_zero]
  | n + 1, a, ha => by
    unfold actPoly
    rw [ite_eq_right fun h => by rw [(isInput_iff hpos a).1 h] at ha; omega, natDegree_comp, pow_succ,
      mul_comm (s.natDegree ^ n)]
    refine Nat.mul_le_mul_left _ ?_
    rw [prePoly_eq]
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    by_cases hb : (layered d False).adj b a
    · exact (natDegree_C_mul_le _ _).trans
        (natDegree_actPoly_le n b (by have : b.1.val + 1 = a.1.val := hb; omega))
    · rw [Graph.weight_of_not_adj θ hb, C_0, zero_mul, natDegree_zero]
      exact Nat.zero_le _

theorem natDegree_prePoly_le (n : ℕ) (v : LayeredVertex d) (hv : v.1.val = n + 1) :
    (prePoly s θ v).natDegree ≤ s.natDegree ^ n := by
  rw [prePoly_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  by_cases hb : (layered d False).adj b v
  · exact (natDegree_C_mul_le _ _).trans
      (natDegree_actPoly_le hpos s θ n b (by have : b.1.val + 1 = v.1.val := hb; omega))
  · rw [Graph.weight_of_not_adj θ hb, C_0, zero_mul, natDegree_zero]
    exact Nat.zero_le _

variable (hlast : d (Fin.last h) = 1) {o : LayeredVertex d} (ho : o.1 = Fin.last h)
include hlast ho

/-- Two vertices of the last layer are equal when `d_h = 1`. -/
theorem eq_of_last (v : LayeredVertex d) (hv : v.1.val = h) : v = o := by
  obtain ⟨ℓ, k⟩ := v
  obtain ⟨ℓo, ko⟩ := o
  have hℓ : ℓ = Fin.last h := Fin.ext (by simpa using hv)
  subst hℓ; subst ho
  have : k = ko := Fin.ext (by
    have := k.isLt; have := ko.isLt; simp only [hlast] at *; omega)
  rw [this]

/-- The backward value `g_v` of a neuron of the layer `ℓ ≥ 1` has degree at most
`r^{h-1} - r^{ℓ-1}`. -/
theorem natDegree_backPoly_le (hr : 1 ≤ s.natDegree) :
    ∀ m : ℕ, ∀ v : LayeredVertex d, v.1.val + m = h → 1 ≤ v.1.val →
      (backPoly s θ o v).natDegree ≤ s.natDegree ^ (h - 1) - s.natDegree ^ (v.1.val - 1)
  | 0, v, hv, _ => by
    rw [eq_of_last hpos hlast ho v (by omega), backPoly_self, natDegree_one]
    exact Nat.zero_le _
  | m + 1, v, hv, hv1 => by
    have hvo : v ≠ o := fun e => by
      have := congrArg (fun w : LayeredVertex d => w.1.val) e
      simp only [ho, Fin.val_last] at this
      omega
    rw [backPoly_eq s θ hvo]
    refine natDegree_mul_le.trans ?_
    set r := s.natDegree with hrdef
    have h1 : ((derivative s).comp (prePoly s θ v)).natDegree ≤ (r - 1) * r ^ (v.1.val - 1) := by
      rw [natDegree_comp]
      exact Nat.mul_le_mul (natDegree_derivative_le s)
        (natDegree_prePoly_le hpos s θ (v.1.val - 1) v (by omega))
    have h2 : (∑ t, C (Graph.weight θ v t) * backPoly s θ o t).natDegree
        ≤ r ^ (h - 1) - r ^ v.1.val := by
      refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
      by_cases ht : (layered d False).adj v t
      · have ht' : t.1.val = v.1.val + 1 := by have : v.1.val + 1 = t.1.val := ht; omega
        refine (natDegree_C_mul_le _ _).trans ?_
        have := natDegree_backPoly_le hr m t (by omega) (by omega)
        rwa [ht', Nat.add_sub_cancel] at this
      · rw [Graph.weight_of_not_adj θ ht, C_0, zero_mul, natDegree_zero]
        exact Nat.zero_le _
    have hr0 : 1 ≤ r := hr
    have hAB : r * r ^ (v.1.val - 1) ≤ r ^ (h - 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right hr0 (by omega)
    have harith := natDegree_pow_arith (A := r ^ (v.1.val - 1)) hr0 hAB
    rw [← pow_succ', Nat.sub_add_cancel hv1] at harith
    rw [← harith]
    exact Nat.add_le_add h1 h2

/-- `⟨π, ∇_θ f_θ(x)⟩` has degree at most `r^{h-1}` in `x`. -/
theorem natDegree_fieldPoly_le (hr : 1 ≤ s.natDegree) (π : (layered d False).Param) :
    (fieldPoly s θ o π).natDegree ≤ s.natDegree ^ (h - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ =>
    natDegree_sum_le_of_forall_le _ _ fun v _ => (natDegree_C_mul_le _ _).trans ?_
  by_cases hav : (layered d False).adj a v
  · rw [ite_eq_left hav]
    have hav' : a.1.val + 1 = v.1.val := hav
    have hvh := v.1.isLt
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_backPoly_le hpos s θ hlast ho hr (h - v.1.val) v (by omega) (by omega)
    have h2 := natDegree_actPoly_le hpos s θ a.1.val a rfl
    rw [show v.1.val - 1 = a.1.val by omega] at h1
    have h3 : s.natDegree ^ a.1.val ≤ s.natDegree ^ (h - 1) :=
      Nat.pow_le_pow_right hr (by omega)
    omega
  · rw [ite_eq_right hav, natDegree_zero]
    exact Nat.zero_le _

end degree

/-! ### Leading coefficients -/

/-- The coefficient of `x^{r^{ℓ-1}}` of `u_v`, `v` in the layer `ℓ ≥ 1`, is `û_v`, the
pre-activation for the leading term `σ_r z^r` of `σ` at the input `1`. -/
theorem coeff_prePoly (hpos : ∀ ℓ, 0 < d ℓ) {s : ℝ[X]} (hr : 1 ≤ s.natDegree)
    (θ : (layered d False).Param) (n : ℕ) (v : LayeredVertex d) (hv : v.1.val = n + 1) :
    (prePoly s θ v).coeff (s.natDegree ^ n) = (layered d False).pre (leadAct s) θ (inp 1) v := by
  have hlim := tendsto_pre_div_pow hpos s hr θ n v hv
  have hid : Tendsto (fun x : ℝ => x / x ^ 1) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [pow_one, div_self hx.ne'])
  have hP := Polynomial.tendsto_eval_div_pow (prePoly s θ v) (n := s.natDegree ^ n) le_rfl
    (fun j hj => coeff_eq_zero_of_natDegree_lt
      ((natDegree_prePoly_le hpos s θ n v hv).trans_lt hj)) hid
  rw [one_pow, mul_one, mul_one] at hP
  simp only [eval_prePoly] at hP
  exact tendsto_nhds_unique hP hlim

/-- If `û_v ≠ 0`, then `u_v` has degree exactly `r^{ℓ-1}` in `x`. -/
theorem natDegree_prePoly_eq (hpos : ∀ ℓ, 0 < d ℓ) {s : ℝ[X]} (hr : 1 ≤ s.natDegree)
    (θ : (layered d False).Param) (n : ℕ) (v : LayeredVertex d) (hv : v.1.val = n + 1)
    (h0 : (layered d False).pre (leadAct s) θ (inp 1) v ≠ 0) :
    (prePoly s θ v).natDegree = s.natDegree ^ n :=
  le_antisymm (natDegree_prePoly_le hpos s θ n v hv)
    (le_natDegree_of_ne_zero (by rw [coeff_prePoly hpos hr θ n v hv]; exact h0))

/-- If `Ŝ_v ≠ 0`, then `S_v ≠ 0` as a polynomial in `x`. -/
theorem backSumPoly_ne_zero (hpos : ∀ ℓ, 0 < d ℓ) (hlast : d (Fin.last h) = 1)
    {s : ℝ[X]} (hr : 1 ≤ s.natDegree) (θ : (layered d False).Param) (o : LayeredVertex d)
    (ho : o.1 = Fin.last h) (v : LayeredVertex d) (hv : v.1.val < h)
    (h0 : backSum (leadAct s) θ 1 o v ≠ 0) : backSumPoly s θ o v ≠ 0 := by
  intro hz
  have hlim := tendsto_backSum_div_pow hpos hlast s hr θ o ho v hv
  have h1 : (fun x => backSum (fun z => s.eval z) θ x o v
      / x ^ (s.natDegree ^ (h - 1) - s.natDegree ^ v.1.val)) = fun _ => 0 := by
    funext x
    rw [← eval_backSumPoly, hz, eval_zero, zero_div]
  rw [h1] at hlim
  exact h0 (tendsto_nhds_unique hlim tendsto_const_nhds)

/-! ### The tail network -/

section tail

/-- The architecture `(d_q, …, d_h)` of the tail, the network above the layer `q`. -/
def tailArch (d : Fin (h + 1) → ℕ) (q m : ℕ) (hqm : q + m = h) : Fin (m + 1) → ℕ :=
  fun i => d ⟨q + i.val, by have := i.isLt; omega⟩

/-- The tail as a sub-network: its layer `i` is the layer `q + i`. -/
def embTail (d : Fin (h + 1) → ℕ) (q m : ℕ) (hqm : q + m = h)
    (v : LayeredVertex (tailArch d q m hqm)) : LayeredVertex d :=
  ⟨⟨q + v.1.val, by have := v.1.isLt; omega⟩, v.2⟩

variable {q m : ℕ} (hqm : q + m = h)

theorem embTail_fst (v : LayeredVertex (tailArch d q m hqm)) :
    (embTail d q m hqm v).1.val = q + v.1.val := rfl

theorem tailArch_pos (hpos : ∀ ℓ, 0 < d ℓ) (ℓ : Fin (m + 1)) : 0 < tailArch d q m hqm ℓ :=
  hpos _

theorem embTail_injective : Function.Injective (embTail d q m hqm) := by
  intro v w hvw
  have h1 : (embTail d q m hqm v).1.val = (embTail d q m hqm w).1.val := by rw [hvw]
  have h2 : (embTail d q m hqm v).2.val = (embTail d q m hqm w).2.val := by rw [hvw]
  rw [embTail_fst, embTail_fst] at h1
  exact lv_ext (Fin.ext (by omega)) h2

theorem embTail_adj (a v : LayeredVertex (tailArch d q m hqm)) :
    (layered (tailArch d q m hqm) False).adj a v
      ↔ (layered d False).adj (embTail d q m hqm a) (embTail d q m hqm v) := by
  show a.1.val + 1 = v.1.val ↔ q + a.1.val + 1 = q + v.1.val
  omega

theorem mem_range_embTail {v : LayeredVertex d} (hv : q ≤ v.1.val) :
    v ∈ Set.range (embTail d q m hqm) := by
  have hlt : v.1.val - q < m + 1 := by have := v.1.isLt; omega
  have he : (⟨q + (v.1.val - q), by have := v.1.isLt; omega⟩ : Fin (h + 1)) = v.1 :=
    Fin.ext (by simp only; omega)
  refine ⟨⟨⟨v.1.val - q, hlt⟩, ⟨v.2.val, ?_⟩⟩, lv_ext (Fin.ext ?_) rfl⟩
  · show v.2.val < d ⟨q + (v.1.val - q), _⟩
    rw [he]; exact v.2.isLt
  · show q + (v.1.val - q) = v.1.val; omega

theorem notMem_range_embTail {v : LayeredVertex d} (hv : v.1.val < q) :
    v ∉ Set.range (embTail d q m hqm) := by
  rintro ⟨w, rfl⟩
  rw [embTail_fst] at hv
  omega

/-- The input vertex `⟨0, 0⟩` of the tail. -/
def tailIn (hpos : ∀ ℓ, 0 < d ℓ) : LayeredVertex (tailArch d q m hqm) :=
  ⟨0, ⟨0, tailArch_pos hqm hpos _⟩⟩

/-- The output vertex `⟨m, 0⟩` of the tail. -/
def tailOut (hpos : ∀ ℓ, 0 < d ℓ) : LayeredVertex (tailArch d q m hqm) :=
  ⟨Fin.last m, ⟨0, tailArch_pos hqm hpos _⟩⟩

theorem embTail_tailOut (hpos : ∀ ℓ, 0 < d ℓ) :
    embTail d q m hqm (tailOut hqm hpos) = outV d hpos :=
  lv_ext (Fin.ext (by simp [embTail, tailOut, outV]; omega)) rfl

/-- The parameter `s` of the tail: the restriction of `θ`. -/
noncomputable def tailPar (θ : (layered d False).Param) :
    (layered (tailArch d q m hqm) False).Param :=
  Graph.restr (G' := layered (tailArch d q m hqm) False) (embTail d q m hqm) θ

theorem weight_tailPar (θ : (layered d False).Param) (a v : LayeredVertex (tailArch d q m hqm)) :
    Graph.weight (tailPar hqm θ) a v = Graph.weight θ (embTail d q m hqm a) (embTail d q m hqm v) :=
  Graph.weight_restr (embTail_adj hqm) θ a v

variable (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d False).Param) (x : ℝ)

/-- The input `ξ = σ(z)` of the tail: the activation of the vertex `⟨q, 0⟩`. -/
noncomputable def tailInput : ℝ :=
  (layered d False).act σ θ (inp x) (embTail d q m hqm (tailIn hqm hpos))

/-- A pre-activation of the tail above its input layer, given the activations below it. -/
theorem pre_embTail_of_act (v : LayeredVertex (tailArch d q m hqm)) (hv : 1 ≤ v.1.val)
    (hact : ∀ a, (layered (tailArch d q m hqm) False).adj a v →
      (layered d False).act σ θ (inp x) (embTail d q m hqm a)
        = (layered (tailArch d q m hqm) False).act σ (tailPar hqm θ)
          (inp (tailInput hqm hpos σ θ x)) a) :
    (layered d False).pre σ θ (inp x) (embTail d q m hqm v)
      = (layered (tailArch d q m hqm) False).pre σ (tailPar hqm θ)
          (inp (tailInput hqm hpos σ θ x)) v := by
  rw [pre_eq_sum, pre_eq_sum]
  symm
  refine Fintype.sum_of_injective _ (embTail_injective hqm) _ _ (fun b hb => ?_) (fun a => ?_)
  · have hb' : b.1.val < q := by
      by_contra hc
      exact hb (mem_range_embTail hqm (by omega))
    rw [Graph.weight_of_not_adj θ (fun hadj => by
      have : b.1.val + 1 = q + v.1.val := hadj
      omega), zero_mul]
  · rw [weight_tailPar]
    by_cases hav : (layered (tailArch d q m hqm) False).adj a v
    · rw [hact a hav]
    · rw [Graph.weight_of_not_adj θ ((embTail_adj hqm a v).not.mp hav), zero_mul, zero_mul]

/-- **The tail computes the network above the layer `q`**: the activations of the network at
the vertices of the tail are those of the tail at the input `ξ = σ(z)`. -/
theorem act_embTail (hdq : d ⟨q, by omega⟩ = 1) :
    ∀ n : ℕ, ∀ a : LayeredVertex (tailArch d q m hqm), a.1.val = n →
      (layered d False).act σ θ (inp x) (embTail d q m hqm a)
        = (layered (tailArch d q m hqm) False).act σ (tailPar hqm θ)
          (inp (tailInput hqm hpos σ θ x)) a
  | 0, a, ha => by
    have hai : a = tailIn hqm hpos := eq_of_width_one (by simp [tailIn, ha])
      (by simp only [tailArch, ha, Nat.add_zero]; exact hdq)
    subst hai
    rw [Graph.act_of_isInput _ _ _ ((isInput_iff (tailArch_pos hqm hpos) _).2 rfl)]
    rfl
  | n + 1, a, ha => by
    have hin : ¬ (layered (tailArch d q m hqm) False).IsInput a := fun hi => by
      rw [(isInput_iff (tailArch_pos hqm hpos) a).1 hi] at ha; omega
    have hin' : ¬ (layered d False).IsInput (embTail d q m hqm a) := fun hi => by
      have := (isInput_iff hpos _).1 hi
      rw [embTail_fst] at this; omega
    rw [Graph.act_of_not_isInput _ _ _ hin, Graph.act_of_not_isInput _ _ _ hin',
      pre_embTail_of_act hqm hpos σ θ x a (by omega) fun b hb =>
        act_embTail hdq n b (by have : b.1.val + 1 = a.1.val := hb; omega)]

theorem pre_embTail (hdq : d ⟨q, by omega⟩ = 1) (v : LayeredVertex (tailArch d q m hqm))
    (hv : 1 ≤ v.1.val) :
    (layered d False).pre σ θ (inp x) (embTail d q m hqm v)
      = (layered (tailArch d q m hqm) False).pre σ (tailPar hqm θ)
          (inp (tailInput hqm hpos σ θ x)) v :=
  pre_embTail_of_act hqm hpos σ θ x v hv fun a _ => act_embTail hqm hpos σ θ x hdq _ a rfl

/-- The backward pass of the network at the vertices of the tail above its input layer is that
of the tail. -/
theorem back_embTail (hdq : d ⟨q, by omega⟩ = 1) (v : LayeredVertex (tailArch d q m hqm)) :
    1 ≤ v.1.val →
      (layered d False).back σ θ (inp x) (embTail d q m hqm (tailOut hqm hpos))
          (embTail d q m hqm v)
        = (layered (tailArch d q m hqm) False).back σ (tailPar hqm θ)
          (inp (tailInput hqm hpos σ θ x)) (tailOut hqm hpos) v := by
  induction v using (layered (tailArch d q m hqm) False).wf_flip.induction with
  | _ v ih =>
    intro hv
    by_cases hvo : v = tailOut hqm hpos
    · subst hvo; simp
    have hvo' : embTail d q m hqm v ≠ embTail d q m hqm (tailOut hqm hpos) :=
      fun e => hvo (embTail_injective hqm e)
    rw [Graph.back_eq _ _ _ hvo, Graph.back_eq _ _ _ hvo', pre_embTail hqm hpos σ θ x hdq v hv]
    congr 1
    symm
    refine Fintype.sum_of_injective _ (embTail_injective hqm) _ _ (fun b hb => ?_) (fun t => ?_)
    · have hb' : b.1.val < q := by
        by_contra hc
        exact hb (mem_range_embTail hqm (by omega))
      rw [Graph.weight_of_not_adj θ (fun hadj => by
        have : q + v.1.val + 1 = b.1.val := hadj
        omega), zero_mul]
    · rw [weight_tailPar]
      by_cases hvt : (layered (tailArch d q m hqm) False).adj v t
      · rw [ih t hvt (by have : v.1.val + 1 = t.1.val := hvt; omega)]
      · rw [Graph.weight_of_not_adj θ ((embTail_adj hqm v t).not.mp hvt), zero_mul, zero_mul]

end tail

/-! ### The head network -/

section head

variable {q : ℕ} (hq : q < h)

/-- The parameter `ϑ = (W_1, …, W_q)` of the head: the restriction of `θ`. -/
noncomputable def headPar (θ : (layered d False).Param) :
    (layered (headArch d q hq) False).Param :=
  Graph.restr (G' := layered (headArch d q hq) False) (embHead d q hq) θ

theorem weight_headPar (θ : (layered d False).Param) (a v : LayeredVertex (headArch d q hq)) :
    Graph.weight (headPar hq θ) a v = Graph.weight θ (embHead d q hq a) (embHead d q hq v) :=
  Graph.weight_restr (embHead_adj d q hq) θ a v

variable (hpos : ∀ ℓ, 0 < d ℓ) (σ : ℝ → ℝ) (θ : (layered d False).Param) (x : ℝ)

include hpos in
/-- The head computes the network up to the layer `q`. -/
theorem pre_embHead (v : LayeredVertex (headArch d q hq)) :
    (layered d False).pre σ θ (inp x) (embHead d q hq v)
      = (layered (headArch d q hq) False).pre σ (headPar hq θ) (inp x) v :=
  Graph.pre_embed (embHead_injective d q hq) (embHead_adj d q hq) (embHead_isInput hpos q hq) σ
    (weight_headPar hq θ)
    (fun v => by rw [Graph.bias_of_not_biased (headPar hq θ) (fun h => h.1),
      Graph.bias_of_not_biased θ (fun h => h.1)])
    (fun a ha v => Graph.weight_of_not_adj θ fun hadj => by
      have h1 : a.1.val + 1 = v.1.val := hadj
      have h2 := v.1.isLt
      exact ha (mem_range_embHead (by omega)))
    (fun _ _ => rfl) v

include hpos in
theorem act_embHead (v : LayeredVertex (headArch d q hq)) :
    (layered d False).act σ θ (inp x) (embHead d q hq v)
      = (layered (headArch d q hq) False).act σ (headPar hq θ) (inp x) v :=
  Graph.act_embed (embHead_injective d q hq) (embHead_adj d q hq) (embHead_isInput hpos q hq) σ
    (weight_headPar hq θ)
    (fun v => by rw [Graph.bias_of_not_biased (headPar hq θ) (fun h => h.1),
      Graph.bias_of_not_biased θ (fun h => h.1)])
    (fun a ha v => Graph.weight_of_not_adj θ fun hadj => by
      have h1 : a.1.val + 1 = v.1.val := hadj
      have h2 := v.1.isLt
      exact ha (mem_range_embHead (by omega)))
    (fun _ _ => rfl) v

/-- **The chain rule through the layer of width one**: below the layer `q` the backward pass of
the network is `g_{⟨q,0⟩}` times the backward pass of the head. -/
theorem back_embHead (hdq : d ⟨q, by omega⟩ = 1) {o : LayeredVertex d} (ho : q < o.1.val)
    (v : LayeredVertex (headArch d q hq)) :
    (layered d False).back σ θ (inp x) o (embHead d q hq v)
      = (layered d False).back σ θ (inp x) o (embHead d q hq (headOut d hpos q hq))
        * (layered (headArch d q hq) False).back σ (headPar hq θ) (inp x)
          (headOut d hpos q hq) v := by
  induction v using (layered (headArch d q hq) False).wf_flip.induction with
  | _ v ih =>
    by_cases hvo : v = headOut d hpos q hq
    · subst hvo; simp
    have hvq : v.1.val < q := by
      have := v.1.isLt
      by_contra hc
      exact hvo (eq_of_width_one (show v.1.val = (headOut d hpos q hq).1.val by
        simp [headOut]; omega) (by
          have he : v.1 = Fin.last q := Fin.ext (by simp; omega)
          rw [he]; exact hdq))
    have hvo' : embHead d q hq v ≠ o := fun e => by
      have := congrArg (fun w : LayeredVertex d => w.1.val) e
      simp only [embHead_fst] at this; omega
    rw [Graph.back_eq _ _ _ hvo', Graph.back_eq _ _ _ hvo, pre_embHead hq hpos σ θ x v,
      mul_left_comm _ (deriv σ _)]
    congr 1
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective _ (embHead_injective d q hq) _ _ (fun b hb => ?_)
      (fun t => ?_)
    · rw [Graph.weight_of_not_adj θ (fun hadj => by
        have h1 : (embHead d q hq v).1.val + 1 = b.1.val := hadj
        rw [embHead_fst] at h1
        exact hb (mem_range_embHead (by omega))), zero_mul]
    · rw [weight_headPar]
      by_cases hvt : (layered (headArch d q hq) False).adj v t
      · rw [ih t hvt]; ring
      · rw [Graph.weight_of_not_adj θ ((embHead_adj d q hq v t).not.mp hvt), zero_mul, zero_mul,
          mul_zero]

end head

/-! ### The split of the network at a layer of width one -/

section split

variable {q m : ℕ} (hqm : q + m = h) (hq1 : 1 ≤ q) (hm : 1 ≤ m)
  (hpos : ∀ ℓ, 0 < d ℓ) (hdq : d ⟨q, by omega⟩ = 1)

include hq1 in
theorem embHead_headOut_eq_embTail_tailIn :
    embHead d q (by omega) (headOut d hpos q (by omega)) = embTail d q m hqm (tailIn hqm hpos) :=
  lv_ext (Fin.ext (by simp [embHead, headOut, embTail, tailIn])) rfl

variable (σ : ℝ → ℝ) (θ : (layered d False).Param) (x : ℝ)

include hm hdq in
/-- The backward value of the vertex `⟨q, 0⟩` is `σ'(z) F'(σ(z); s)`, with
`F'(ξ; s) = ∑_t w_{⟨0,0⟩ t} g_t` the derivative of the tail with respect to its input. -/
theorem back_tailIn :
    (layered d False).back σ θ (inp x) (embTail d q m hqm (tailOut hqm hpos))
        (embTail d q m hqm (tailIn hqm hpos))
      = deriv σ ((layered d False).pre σ θ (inp x) (embTail d q m hqm (tailIn hqm hpos)))
        * backSum σ (tailPar hqm θ) (tailInput hqm hpos σ θ x) (tailOut hqm hpos)
          (tailIn hqm hpos) := by
  have hne : embTail d q m hqm (tailIn hqm hpos) ≠ embTail d q m hqm (tailOut hqm hpos) :=
    fun e => by
      have := congrArg (fun w : LayeredVertex d => w.1.val) e
      simp [embTail, tailIn, tailOut] at this; omega
  rw [Graph.back_eq _ _ _ hne, backSum]
  congr 1
  symm
  refine Fintype.sum_of_injective _ (embTail_injective hqm) _ _ (fun b hb => ?_) (fun t => ?_)
  · rw [Graph.weight_of_not_adj θ (fun hadj => by
      have h1 : (embTail d q m hqm (tailIn hqm hpos)).1.val + 1 = b.1.val := hadj
      rw [embTail_fst] at h1
      exact hb (mem_range_embTail hqm (by omega))), zero_mul]
  · rw [weight_tailPar]
    by_cases ht : (layered (tailArch d q m hqm) False).adj (tailIn hqm hpos) t
    · rw [back_embTail hqm hpos σ θ x hdq t (by
        have : (0 : ℕ) + 1 = t.1.val := ht
        omega)]
    · rw [Graph.weight_of_not_adj θ ((embTail_adj hqm _ t).not.mp ht), zero_mul, zero_mul]

end split

end layered

namespace Graph

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Graph V} {G' : Graph V'}

/-- The weights of `ext ι (restr ι w)`: those of `w` on the edges of the sub-network, `0`
elsewhere. -/
theorem weight_ext_restr {ι : V' → V} (hι : Function.Injective ι)
    (hadj : ∀ a v, G'.adj a v ↔ G.adj (ι a) (ι v)) (w : G.Param) (a v : V) :
    weight (ext (G := G) ι (restr (G' := G') ι w)) a v
      = if a ∈ Set.range ι ∧ v ∈ Set.range ι then weight w a v else 0 := by
  by_cases ha : a ∈ Set.range ι
  · by_cases hv : v ∈ Set.range ι
    · obtain ⟨a', rfl⟩ := ha
      obtain ⟨v', rfl⟩ := hv
      rw [weight_ext hι hadj, weight_restr hadj, ite_eq_left ⟨⟨a', rfl⟩, ⟨v', rfl⟩⟩]
    · rw [weight_ext_of_notMem_right _ _ hv, ite_eq_right fun h => hv h.2]
  · rw [weight_ext_of_notMem_left _ ha, ite_eq_right fun h => ha h.1]

end Graph

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-! ### The law equation at a split -/

section law

variable {q m : ℕ} (hqm : q + m = h) (hq1 : 1 ≤ q) (hm : 1 ≤ m)
  (hpos : ∀ ℓ, 0 < d ℓ) (hdq : d ⟨q, by omega⟩ = 1)

include hm in
/-- Every edge belongs to the head or to the tail: `w = ext(w|head) + ext(w|tail)`. -/
theorem eq_ext_headPar_add_ext_tailPar (w : (layered d False).Param) :
    w = Graph.ext (G := layered d False) (embHead d q (by omega)) (headPar (by omega) w)
      + Graph.ext (G := layered d False) (embTail d q m hqm) (tailPar hqm w) := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · rw [Graph.weight_add, headPar, tailPar,
      Graph.weight_ext_restr (embHead_injective d q (by omega)) (embHead_adj d q (by omega)),
      Graph.weight_ext_restr (embTail_injective hqm) (embTail_adj hqm)]
    by_cases hav : (layered d False).adj a v
    · have hav' : a.1.val + 1 = v.1.val := hav
      by_cases hvq : v.1.val ≤ q
      · rw [ite_eq_left ⟨mem_range_embHead (by omega), mem_range_embHead hvq⟩,
          ite_eq_right fun h => notMem_range_embTail hqm (by omega) h.1, add_zero]
      · rw [ite_eq_right fun h => notMem_range_embHead (by omega) h.2,
          ite_eq_left ⟨mem_range_embTail hqm (by omega), mem_range_embTail hqm (by omega)⟩,
          zero_add]
    · rw [Graph.weight_of_not_adj w hav]
      simp
  · rw [Graph.bias_add, Graph.bias_ext, Graph.bias_ext, Graph.bias_of_not_biased w (fun h => h.1),
      add_zero]

variable (σ : ℝ → ℝ) (θ : (layered d False).Param) (x : ℝ)

include hq1 hdq in
/-- **The equation of a law at a split** (paragraph "Splitting at a layer of width one"):
`⟨w, ∇_θ f_θ(x)⟩ = g_{⟨q,0⟩}(x) ⟨w|head, ∇_ϑ z_ϑ(x)⟩ + ⟨w|tail, ∇_s F(ξ; s)⟩` with
`ξ = σ(z_ϑ(x))`. -/
theorem inner_field_split (hσ : Differentiable ℝ σ) (w : (layered d False).Param)
    (ho : (layered d False).IsOutput (embTail d q m hqm (tailOut hqm hpos)))
    (hoH : (layered (headArch d q (by omega)) False).IsOutput (headOut d hpos q (by omega)))
    (hoT : (layered (tailArch d q m hqm) False).IsOutput (tailOut hqm hpos)) :
    ⟪w, ((layered d False).family σ ∅).field θ (inp x) ⟨_, ho⟩⟫
      = (layered d False).back σ θ (inp x) (embTail d q m hqm (tailOut hqm hpos))
          (embTail d q m hqm (tailIn hqm hpos))
        * ⟪headPar (by omega) w, ((layered (headArch d q (by omega)) False).family σ ∅).field
            (headPar (by omega) θ) (inp x) ⟨_, hoH⟩⟫
        + ⟪tailPar hqm w, ((layered (tailArch d q m hqm) False).family σ ∅).field
            (tailPar hqm θ) (inp (tailInput hqm hpos σ θ x)) ⟨_, hoT⟩⟫ := by
  have hq : q < h := by omega
  set F := ((layered d False).family σ ∅).field θ (inp x) ⟨_, ho⟩ with hF
  have hoq : q < (embTail d q m hqm (tailOut hqm hpos)).1.val := by
    rw [embTail_fst]; simp [tailOut]; omega
  have hH : headPar hq F
      = (layered d False).back σ θ (inp x) (embTail d q m hqm (tailOut hqm hpos))
          (embTail d q m hqm (tailIn hqm hpos))
        • ((layered (headArch d q hq) False).family σ ∅).field (headPar hq θ) (inp x) ⟨_, hoH⟩ := by
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · rw [weight_headPar, hF, Graph.weight_field hσ, Graph.weight_smul, Graph.weight_field hσ]
      by_cases hav : (layered (headArch d q hq) False).adj a v
      · rw [ite_eq_left ((embHead_adj d q hq a v).mp hav), ite_eq_left hav,
          back_embHead hq hpos σ θ x hdq hoq v, act_embHead hq hpos σ θ x a,
          embHead_headOut_eq_embTail_tailIn hqm hq1 hm hpos]
        ring
      · rw [ite_eq_right ((embHead_adj d q hq a v).not.mp hav), ite_eq_right hav, mul_zero]
    · rw [Graph.bias_of_not_biased (headPar hq F) (fun h => h.1), Graph.bias_smul,
        Graph.bias_of_not_biased (G := layered (headArch d q hq) False) _ (fun h => h.1), mul_zero]
  have hT : tailPar hqm F
      = ((layered (tailArch d q m hqm) False).family σ ∅).field (tailPar hqm θ)
          (inp (tailInput hqm hpos σ θ x)) ⟨_, hoT⟩ := by
    refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
    · rw [weight_tailPar, hF, Graph.weight_field hσ, Graph.weight_field hσ]
      by_cases hav : (layered (tailArch d q m hqm) False).adj a v
      · rw [ite_eq_left ((embTail_adj hqm a v).mp hav), ite_eq_left hav,
          back_embTail hqm hpos σ θ x hdq v (by have : a.1.val + 1 = v.1.val := hav; omega),
          act_embTail hqm hpos σ θ x hdq _ a rfl]
      · rw [ite_eq_right ((embTail_adj hqm a v).not.mp hav), ite_eq_right hav]
    · rw [Graph.bias_of_not_biased (tailPar hqm F) (fun h => h.1),
        Graph.bias_of_not_biased (G := layered (tailArch d q m hqm) False) _ (fun h => h.1)]
  conv_lhs => rw [eq_ext_headPar_add_ext_tailPar hqm hm w]
  rw [inner_add_left, Graph.inner_ext (embHead_injective d q hq) (embHead_adj d q hq),
    Graph.inner_ext (embTail_injective hqm) (embTail_adj hqm), ← headPar, ← tailPar, hH, hT,
    inner_smul_right]

/-- The polynomials of the split at the parameter `θ`, for the activation `σ = s` and the vector
`w`: `Z = z_ϑ`, `P = ⟨w|head, ∇_ϑ z_ϑ⟩` (in `x`), `B = F'(·; s)` and `Q = ⟨w|tail, ∇_s F(·; s)⟩`
(in `ξ`). -/
structure SplitPolys where
  /-- `z_ϑ(x)` -/
  Z : ℝ[X]
  /-- `⟨w|head, ∇_ϑ z_ϑ(x)⟩` -/
  P : ℝ[X]
  /-- `F'(ξ; s)` -/
  B : ℝ[X]
  /-- `⟨w|tail, ∇_s F(ξ; s)⟩` -/
  Q : ℝ[X]

/-- The polynomials of the split. -/
noncomputable def splitPolys (s : ℝ[X]) (θ w : (layered d False).Param) : SplitPolys where
  Z := prePoly s (headPar (by omega) θ) (headOut d hpos q (by omega))
  P := fieldPoly s (headPar (by omega) θ) (headOut d hpos q (by omega)) (headPar (by omega) w)
  B := backSumPoly s (tailPar hqm θ) (tailOut hqm hpos) (tailIn hqm hpos)
  Q := fieldPoly s (tailPar hqm θ) (tailOut hqm hpos) (tailPar hqm w)

include hq1 hdq in
/-- **The equation of a law at a split, as polynomials**: if `⟨w, ∇_θ f_θ(x)⟩ = 0` for all `x`,
then `σ'(Z) B(σ(Z)) P + Q(σ(Z)) = 0`. -/
theorem split_poly_eq (s : ℝ[X]) (w : (layered d False).Param)
    (ho : (layered d False).IsOutput (embTail d q m hqm (tailOut hqm hpos)))
    (hlaw : ∀ x : ℝ, ⟪w, ((layered d False).family (fun z => s.eval z) ∅).field θ (inp x)
      ⟨_, ho⟩⟫ = 0) :
    (derivative s).comp (splitPolys hqm hm hpos s θ w).Z
        * (splitPolys hqm hm hpos s θ w).B.comp (s.comp (splitPolys hqm hm hpos s θ w).Z)
        * (splitPolys hqm hm hpos s θ w).P
      + (splitPolys hqm hm hpos s θ w).Q.comp (s.comp (splitPolys hqm hm hpos s θ w).Z) = 0 := by
  have hq : q < h := by omega
  have hoH : (layered (headArch d q hq) False).IsOutput (headOut d hpos q hq) :=
    isOutput_headOut hpos hq1 hq
  have hoT : (layered (tailArch d q m hqm) False).IsOutput (tailOut hqm hpos) :=
    (isOutput_iff (tailArch_pos hqm hpos) (by omega) _).2 rfl
  refine Polynomial.funext fun x => ?_
  have h0 := hlaw x
  rw [inner_field_split hqm hq1 hm hpos hdq _ θ x (Polynomial.differentiable s) w ho hoH hoT,
    back_tailIn hqm hm hpos hdq] at h0
  have hz : (prePoly s (headPar hq θ) (headOut d hpos q hq)).eval x
      = (layered d False).pre (fun z => s.eval z) θ (inp x) (embTail d q m hqm (tailIn hqm hpos)) := by
    rw [eval_prePoly, ← pre_embHead hq hpos, embHead_headOut_eq_embTail_tailIn hqm hq1 hm hpos]
  have hξ : tailInput hqm hpos (fun z => s.eval z) θ x
      = s.eval ((layered d False).pre (fun z => s.eval z) θ (inp x)
          (embTail d q m hqm (tailIn hqm hpos))) := by
    rw [tailInput, Graph.act_of_not_isInput _ _ _ fun hi => by
      have := (isInput_iff hpos _).1 hi
      rw [embTail_fst] at this; simp [tailIn] at this; omega]
  simp only [splitPolys, eval_add, eval_mul, eval_comp, eval_zero]
  rw [hz, ← hξ, eval_fieldPoly _ _ _ hoH, eval_backSumPoly, eval_fieldPoly _ _ _ hoT,
    ← deriv_eval]
  rw [← h0]

end law

/-! ### Analyticity of the backward pass -/

theorem analyticAt_back {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (x : (layered d False).Input → ℝ) (o v : LayeredVertex d) (θ : (layered d False).Param) :
    AnalyticAt ℝ (fun θ' => (layered d False).back σ θ' x o v) θ := by
  induction v using (layered d False).wf_flip.induction with
  | _ v ih =>
    by_cases hv : v = o
    · subst hv; simp only [Graph.back_self]; exact analyticAt_const
    · have hfun : (fun θ' => (layered d False).back σ θ' x o v) = fun θ' =>
          deriv σ ((layered d False).pre σ θ' x v)
            * ∑ t, Graph.weight θ' v t * (layered d False).back σ θ' x o t :=
        funext fun θ' => Graph.back_eq σ θ' x hv
      rw [hfun]
      refine AnalyticAt.fun_mul ((hσ.deriv _ (mem_univ _)).comp (Graph.analyticAt_pre hσ x v θ))
        (Finset.analyticAt_fun_sum _ fun t _ => ?_)
      by_cases ht : (layered d False).adj v t
      · refine AnalyticAt.fun_mul ?_ (ih t ht)
        rw [Graph.weight_eq_weightL]; exact (Graph.weightL (G := layered d False) v t).analyticAt θ
      · simp only [Graph.weight_of_not_adj _ ht, zero_mul]
        exact analyticAt_const

/-! ### Generic parameters of the split -/

section generic

variable {q m : ℕ} (hqm : q + m = h) (hq1 : 1 ≤ q) (hm : 1 ≤ m)
  (hpos : ∀ ℓ, 0 < d ℓ) (hdq : d ⟨q, by omega⟩ = 1) (hlast : d (Fin.last h) = 1)

theorem analyticOnNhd_leadAct (s : ℝ[X]) : AnalyticOnNhd ℝ (leadAct s) univ := fun z _ => by
  unfold leadAct
  exact analyticAt_const.mul (analyticAt_id.pow _)

include hm in
theorem tailArch_last : tailArch d q m hqm (Fin.last m) = d (Fin.last h) :=
  congrArg d (Fin.ext (by simp; omega))

/-- The generic parameters of the split: `û ≠ 0` at the output `⟨q, 0⟩` of the head and
`Ŝ ≠ 0` at the input of the tail (for the leading term `σ_r z^r` at the input `1`). -/
def SplitGen (s : ℝ[X]) (θ : (layered d False).Param) : Prop :=
  (layered (headArch d q (by omega)) False).pre (leadAct s) (headPar (by omega) θ) (inp 1)
      (headOut d hpos q (by omega)) ≠ 0 ∧
    backSum (leadAct s) (tailPar hqm θ) 1 (tailOut hqm hpos) (tailIn hqm hpos) ≠ 0

include hq1 hlast in
/-- **Generic parameters of the split form a dense open set.** -/
theorem dense_isOpen_splitGen {s : ℝ[X]} (hr : 1 ≤ s.natDegree) :
    Dense {θ | SplitGen hqm hm hpos s θ} ∧ IsOpen {θ | SplitGen hqm hm hpos s θ} := by
  have hq : q < h := by omega
  have hlead := analyticOnNhd_leadAct s
  have hs : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hr)
  set g1 : (layered d False).Param → ℝ := fun θ =>
    (layered (headArch d q hq) False).pre (leadAct s) (headPar hq θ) (inp 1)
      (headOut d hpos q hq) with hg1
  set g2 : (layered d False).Param → ℝ := fun θ =>
    backSum (leadAct s) (tailPar hqm θ) 1 (tailOut hqm hpos) (tailIn hqm hpos) with hg2
  have ha1 : AnalyticOnNhd ℝ g1 univ := fun θ _ =>
    (Graph.analyticAt_pre hlead _ _ _).comp
      ((Graph.restrL (G := layered d False) (G' := layered (headArch d q hq) False)
        (embHead d q hq)).analyticAt θ)
  have ha2 : AnalyticOnNhd ℝ g2 univ := fun θ _ => by
    simp only [hg2, backSum]
    refine Finset.analyticAt_fun_sum _ fun t _ => AnalyticAt.fun_mul ?_ ?_
    · simp only [weight_tailPar]
      rw [Graph.weight_eq_weightL]
      exact (Graph.weightL _ _).analyticAt θ
    · exact (analyticAt_back hlead _ _ _ _).comp
        ((Graph.restrL (G := layered d False) (G' := layered (tailArch d q m hqm) False)
          (embTail d q m hqm)).analyticAt θ)
  have hnbH : ∀ v, ¬ (layered (headArch d q hq) False).biased v := fun v h => h.1
  have hnbT : ∀ v, ¬ (layered (tailArch d q m hqm) False).biased v := fun v h => h.1
  have hposH := headArch_pos hpos q hq
  have hposT := tailArch_pos hqm hpos
  -- the head: the chain parameter through the output `⟨q, 0⟩`
  have h1 : g1 (Graph.ext (G := layered d False) (embHead d q hq)
      (chainParam (headOut d hpos q hq))) ≠ 0 := by
    simp only [hg1, headPar]
    rw [Graph.restr_ext (embHead_injective d q hq) (embHead_adj d q hq) hnbH]
    exact pre_chainParam_ne_zero hposH hs _ _ (by simp [headOut]; omega) (onChain_self _)
  -- the tail: the chain parameter through its input
  have h2 : g2 (Graph.ext (G := layered d False) (embTail d q m hqm)
      (chainParam (tailIn hqm hpos))) ≠ 0 := by
    simp only [hg2, tailPar]
    rw [Graph.restr_ext (embTail_injective hqm) (embTail_adj hqm) hnbT]
    obtain ⟨c, hc1, hcc, he⟩ := sum_weight_chainParam hposT (tailIn hqm hpos) (tailIn hqm hpos)
      (by simp [tailIn]; omega) (onChain_self _)
      fun t => (layered (tailArch d q m hqm) False).back (leadAct s)
        (chainParam (tailIn hqm hpos)) (inp 1) (tailOut hqm hpos) t
    rw [backSum, he]
    have hc1' : c.1.val = 1 := by rw [hc1]; simp [tailIn]
    exact back_chainParam_ne_zero hposT (by rw [tailArch_last hqm hm]; exact hlast) hs hr _ rfl _
      (m - 1) c (by omega) (by omega) hcc
  have hd1 := Family.dense_ne_zero_of_analytic ha1 h1
  have hd2 := Family.dense_ne_zero_of_analytic ha2 h2
  have ho1 : IsOpen {θ | g1 θ ≠ 0} := isOpen_ne_fun
    (continuous_iff_continuousAt.2 fun θ => (ha1 θ (mem_univ _)).continuousAt) continuous_const
  have ho2 : IsOpen {θ | g2 θ ≠ 0} := isOpen_ne_fun
    (continuous_iff_continuousAt.2 fun θ => (ha2 θ (mem_univ _)).continuousAt) continuous_const
  exact ⟨hd1.inter_of_isOpen_left hd2 ho1, ho1.inter ho2⟩

include hq1 hdq hlast in
/-- **At a generic parameter of the split** `z_ϑ` is not constant, `deg ⟨π, ∇_ϑ z_ϑ⟩ ≤ deg z_ϑ`
and `F'(·; s) ≠ 0`. -/
theorem splitGen_props {s : ℝ[X]} (hr : 1 ≤ s.natDegree) {θ : (layered d False).Param}
    (hθ : SplitGen hqm hm hpos s θ) (w : (layered d False).Param) :
    0 < (splitPolys hqm hm hpos s θ w).Z.natDegree ∧
      (splitPolys hqm hm hpos s θ w).P.natDegree ≤ (splitPolys hqm hm hpos s θ w).Z.natDegree ∧
      (splitPolys hqm hm hpos s θ w).B ≠ 0 := by
  have hq : q < h := by omega
  have hposH := headArch_pos hpos q hq
  have hposT := tailArch_pos hqm hpos
  have hZ : (splitPolys hqm hm hpos s θ w).Z.natDegree = s.natDegree ^ (q - 1) :=
    natDegree_prePoly_eq hposH hr _ (q - 1) _ (by simp [headOut]; omega) hθ.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ]; exact Nat.pow_pos hr
  · rw [hZ]
    exact natDegree_fieldPoly_le hposH s _ hdq rfl hr _
  · exact backSumPoly_ne_zero hposT (by rw [tailArch_last hqm hm]; exact hlast) hr _ _ rfl _
      (by simp [tailIn]; omega) hθ.2

end generic

end layered

end ConservationLaws
