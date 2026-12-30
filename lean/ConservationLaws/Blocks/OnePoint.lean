/-
Proposition `prop:glue` (c) at one parameter.
Paper: Proposition `prop:glue` (c), proof, first two paragraphs.

Let `θ₁ = (α₁, η₁)` be a parameter at which `h(α₁, ·)` is not constant and every row of the first
layer gives a nonconstant pre-activation `x ↦ ∑_{a input} w_{av} h_a(α₁, x)`. We follow the
proof of Theorem `app-thm:kernel` (a) with the functions `h_a(α₁, ·)` in place of the input
coordinates:

* the *initial space* is spanned by `1`, the functions `h_a(α₁, ·)` and their derivatives with
  respect to the entries of `α`; it is finite-dimensional, with a basis `1, φ_1, …, φ_r`;
* the inputs are restricted to a polynomial curve on which this space restricts injectively;
* the network is lifted to the graph with the inputs `φ_i` (`Blocks.liftGraph`), on which the
  constants and the inputs are independent along the curve;
* the rows of the first layer are `s_v (w_{av}(θ₁))_a` (and `s_v b_v(θ₁)`), the later rows are
  `s_v (1, …, 1)` with zero biases, and the scales `s_v ≠ 0` are chosen one after the other
  (`Blocks.exists_rowParam_sepAt`);
* the descent gives, for `θ̇ ∈ N(θ)`, zero entries at the later layers and zero first-order
  changes of the pre-activations of the first layer, along the curve and hence everywhere.

`Blocks.exists_kernel_eq_trunc`: at the parameter `θ = (α₁, η)` so obtained,
`N(θ) = N^tr(θ) ⊓ later` (`N^tr` extended by zero), and the dimension of `N^tr(θ) ⊓ later` is at
most that at `θ₁` (the scales do not change it).
-/
import ConservationLaws.Blocks.Comp

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Blocks

open Graph Module
open scoped RealInnerProductSpace Gradient Topology Classical
open Set

variable {V : Type*} [Fintype V] {G : Graph V} {ιA : Type*} [Fintype ιA]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### Scaling the first layer -/

/-- The coordinatewise scaling of a parameter direction which divides the weights out of the
inputs into `v` and the bias of a vertex `v` of the first layer by `t_v`. -/
noncomputable def scaleFirst (t : V → ℝ) : CParam G ιA →ₗ[ℝ] CParam G ιA where
  toFun dθ := WithLp.toLp 2 fun i => match i with
    | Sum.inl i => dθ (Sum.inl i)
    | Sum.inr (Sum.inl e) => (if G.IsInput e.1.1 then (t e.1.2)⁻¹ else 1) * dθ (Sum.inr (Sum.inl e))
    | Sum.inr (Sum.inr b) => (if IsFirst G b.1 then (t b.1)⁻¹ else 1) * dθ (Sum.inr (Sum.inr b))
  map_add' x y := by
    ext i; rcases i with i | i | i <;> simp <;> split_ifs <;> ring
  map_smul' c x := by
    ext i; rcases i with i | i | i <;> simp <;> split_ifs <;> ring

theorem cAlpha_scaleFirst (t : V → ℝ) (dθ : CParam G ιA) :
    cAlpha (scaleFirst t dθ) = cAlpha dθ := by
  ext i; simp [scaleFirst]

theorem weight_scaleFirst (t : V → ℝ) (dθ : CParam G ιA) (a v : V) :
    weight (cEta (scaleFirst t dθ)) a v
      = (if G.IsInput a then (t v)⁻¹ else 1) * weight (cEta dθ) a v := by
  unfold weight
  split_ifs <;> simp_all [scaleFirst]

theorem bias_scaleFirst (t : V → ℝ) (dθ : CParam G ιA) (v : V) :
    bias (cEta (scaleFirst t dθ)) v = (if IsFirst G v then (t v)⁻¹ else 1) * bias (cEta dθ) v := by
  unfold bias
  split_ifs <;> simp_all [scaleFirst]

theorem scaleFirst_injective {t : V → ℝ} (ht : ∀ v, t v ≠ 0) :
    Function.Injective (scaleFirst (G := G) (ιA := ιA) t) := by
  intro x y hxy
  ext i
  have := congrArg (fun z : CParam G ιA => z i) hxy
  rcases i with i | i | i
  · simpa [scaleFirst] using this
  · simp only [scaleFirst, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] at this
    split_ifs at this
    · exact mul_left_cancel₀ (inv_ne_zero (ht _)) this
    · simpa using this
  · simp only [scaleFirst, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply] at this
    split_ifs at this
    · exact mul_left_cancel₀ (inv_ne_zero (ht _)) this
    · simpa using this

/-! ### The one-parameter statement -/

/-- The derivative of the front in a direction, in terms of the coordinate directions. -/
theorem dfront_eq_sum (h : EuclideanSpace ℝ ιA → X → G.Input → ℝ) (α : EuclideanSpace ℝ ιA)
    (x : X) (e : EuclideanSpace ℝ ιA) (a : G.Input) :
    dfront h α x e a = ∑ k, e k * dfront h α x (EuclideanSpace.single k 1) a := by
  unfold dfront
  conv_lhs => rw [← (EuclideanSpace.basisFun ιA ℝ).sum_repr e]
  simp [map_sum, map_smul]

/-- **Proposition `prop:glue` (c) at one parameter.** Let `σ` be real analytic with `1, σ, σ'`
linearly independent over the polynomials, and `h` real analytic. Let `θ₁ = (α₁, η₁)` be such
that `h(α₁, ·)` is not constant and, for every vertex `v` of the first layer, the input part
`x ↦ ∑_{a input} w_{av}(θ₁) h_a(α₁, x)` of its pre-activation is not constant. Then there is a
parameter `θ` with the same `α₁`, whose weights out of the inputs into `v` are `s_v w_{av}(θ₁)`
with `s_v ≠ 0`, such that `N(θ) = N^tr(θ) ⊓ later` (the kernel of the truncated network,
extended by zero), and `dim (N^tr(θ) ⊓ later) ≤ dim (N^tr(θ₁) ⊓ later)`. -/
theorem exists_kernel_eq_trunc {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hind : Dilation.Indep3 σ) {h : EuclideanSpace ℝ ιA → X → G.Input → ℝ}
    (hh : ∀ a, AnalyticOnNhd ℝ (fun p : EuclideanSpace ℝ ιA × X => h p.1 p.2 a) univ)
    (θ₁ : CParam G ιA) (hnc : ∃ a x x', h (cAlpha θ₁) x a ≠ h (cAlpha θ₁) x' a)
    (hrow : ∀ v, IsFirst G v → ∃ x x',
      inPart (cEta θ₁) (h (cAlpha θ₁) x) v ≠ inPart (cEta θ₁) (h (cAlpha θ₁) x') v) :
    ∃ θ : CParam G ιA, cAlpha θ = cAlpha θ₁ ∧
      (∃ s : V → ℝ, (∀ v, s v ≠ 0) ∧ ∀ a v, G.IsInput a →
        weight (cEta θ) a v = s v * weight (cEta θ₁) a v) ∧
      (compFamily G σ h).kernel θ = (truncFamily G h).kernel θ ⊓ later G ιA ∧
      finrank ℝ ↥((truncFamily G h).kernel θ ⊓ later G ιA)
        ≤ finrank ℝ ↥((truncFamily G h).kernel θ₁ ⊓ later G ιA) := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z (mem_univ _)).differentiableAt
  set α₁ := cAlpha θ₁ with hα₁
  set η₁ := cEta θ₁ with hη₁
  -- the generators of the initial space
  set one : X → ℝ := fun _ => 1 with hone
  set T : Set (X → ℝ) := insert one (range (fun a : G.Input => fun x => h α₁ x a) ∪
    range (fun q : G.Input × ιA => fun x => dfront h α₁ x (EuclideanSpace.single q.2 1) q.1))
    with hT
  have hTfin : T.Finite := ((finite_range _).union (finite_range _)).insert _
  have hTnc : ∃ f ∈ T, ∃ x x', f x ≠ f x' := by
    obtain ⟨a, x, x', hne⟩ := hnc
    exact ⟨fun x => h α₁ x a, Or.inr (Or.inl ⟨a, rfl⟩), x, x', hne⟩
  obtain ⟨r, φ, hr, hφT, hφind, hTspan⟩ := exists_basis_one hTfin (mem_insert _ _) hTnc
  set W := Submodule.span ℝ (insert one (range φ)) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ ((finite_range _).insert _)
  obtain ⟨N, p, hp⟩ := exists_points_of_finiteDimensional W
  obtain ⟨xc, hxc, hthrough⟩ := exists_analytic_curve_through p
  -- the elements of the span of `T` in the basis
  have memW : ∀ w ∈ Submodule.span ℝ T, ∃ (c₀ : ℝ) (c : Fin r → ℝ),
      ∀ x, w x = c₀ + ∑ i, c i * φ i x := by
    intro w hw
    have hw' : w ∈ W := Submodule.span_le.mpr hTspan hw
    obtain ⟨c₀, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    exact ⟨c₀, c, fun x => by simp [hone]⟩
  have curveZero : ∀ (c₀ : ℝ) (c : Fin r → ℝ),
      (∀ ξ ∈ Icc (0 : ℝ) 1, c₀ + ∑ i, c i * φ i (xc ξ) = 0) → c₀ = 0 ∧ ∀ i, c i = 0 := by
    intro c₀ c hc
    refine hφind c₀ c fun x => ?_
    have hmem : c₀ • one + ∑ i, c i • φ i ∈ W :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span (mem_insert_of_mem _ ⟨i, rfl⟩)))
    have h0 := hp _ hmem fun j => by
      obtain ⟨t, ht, hxt⟩ := hthrough j
      have := hc t ht
      rw [hxt] at this
      simpa [hone] using this
    have := congrFun h0 x
    simpa [hone] using this
  -- analyticity of the elements of `T`
  have hTan : ∀ f ∈ T, ∀ x, AnalyticAt ℝ f x := by
    intro f hf x
    rcases hf with rfl | ⟨a, rfl⟩ | ⟨q, rfl⟩
    · exact analyticAt_const
    · have := (hh a (α₁, x) (mem_univ _)).comp (f := fun x' => (α₁, x'))
        (analyticAt_const.prod analyticAt_id)
      simpa [Function.comp_def] using this
    · exact analyticAt_dfront hh α₁ _ q.1 x
  have mem_span_T_inPart : ∀ (η : G.Param) (v : V),
      (fun x => inPart η (h α₁ x) v) ∈ Submodule.span ℝ T := by
    intro η v
    have e : (fun x => inPart η (h α₁ x) v)
        = ∑ a : G.Input, weight η a.1 v • (fun x => h α₁ x a) := by
      funext x; simp [inPart, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨a, rfl⟩)))
  have mem_span_T_var : ∀ (η dη : G.Param) (e : EuclideanSpace ℝ ιA) (v : V),
      (fun x => inPartVar η (h α₁ x) dη (dfront h α₁ x e) v + bias dη v)
        ∈ Submodule.span ℝ T := by
    intro η dη e v
    have e1 : (fun x => inPartVar η (h α₁ x) dη (dfront h α₁ x e) v + bias dη v)
        = (∑ a : G.Input, weight dη a.1 v • (fun x => h α₁ x a))
          + (∑ a : G.Input, ∑ k, (weight η a.1 v * e k) •
              (fun x => dfront h α₁ x (EuclideanSpace.single k 1) a))
          + bias dη v • one := by
      funext x
      simp only [inPartVar, Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hone, mul_one]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dfront_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
    · exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inr (Or.inl ⟨a, rfl⟩)))
    · exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(a, k), rfl⟩)))
  -- the lifted graph and the curve
  set Gp := liftGraph G r hr with hGp
  set cp : ℝ → Gp.Input → ℝ := fun ξ => liftIn (hr := hr) (fun i => φ i (xc ξ)) with hcp
  have hcp_an : ∀ i ξ, AnalyticAt ℝ (fun ξ => cp ξ i) ξ := by
    rintro ⟨i | j, hi⟩ ξ
    · exact absurd hi (liftGraph_not_isInput_inl i)
    · show AnalyticAt ℝ (fun ξ => φ j (xc ξ)) ξ
      exact (hTan _ (hφT j) (xc ξ)).comp (hxc ξ)
  have hcurve : Gp.CurveIndep cp (Icc 0 1) := by
    intro b₀ β hrel
    have h1 : ∀ ξ ∈ Icc (0 : ℝ) 1, b₀ + ∑ j, β (Sum.inr j) * φ j (xc ξ) = 0 := by
      intro ξ hξ
      have := hrel ξ hξ
      rw [sum_liftV] at this
      have hz : ∑ a : {v : V // ¬ G.IsInput v}, β (Sum.inl a) * Gp.inputVal cp (Sum.inl a) ξ = 0 :=
        Finset.sum_eq_zero fun a _ => by
          simp [inputVal, liftGraph_not_isInput_inl (hr := hr) a, Gp]
      have hi : ∀ j, Gp.inputVal cp (Sum.inr j) ξ = φ j (xc ξ) := fun j => by
        simp only [inputVal, liftGraph_isInput_inr (hr := hr) j, Gp, ↓reduceDIte]
        rfl
      simp only [hz, hi, zero_add] at this
      exact this
    obtain ⟨hb, hβ⟩ := curveZero b₀ _ h1
    refine ⟨hb, fun x hx => ?_⟩
    obtain ⟨j, rfl⟩ := (liftGraph_isInput_iff x).mp hx
    exact hβ j
  -- the rows
  choose Mc0 M hM using fun v => memW _ (mem_span_T_inPart η₁ v)
  obtain ⟨ρp, hρp1, hρp2⟩ : ∃ ρp : LiftV G r → LiftV G r → ℝ,
      (∀ v a, ρp (Sum.inl v) (Sum.inl a) = 1) ∧ (∀ v j, ρp (Sum.inl v) (Sum.inr j) = M v.1 j) :=
    ⟨fun t a => match t, a with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inl v, Sum.inr j => M v.1 j
      | Sum.inr _, _ => 0, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨βp, hβp⟩ : ∃ βp : LiftV G r → ℝ,
      ∀ v, βp (Sum.inl v) = if IsFirst G v.1 then bias η₁ v.1 + Mc0 v.1 else 0 :=
    ⟨fun t => match t with
      | Sum.inl v => if IsFirst G v.1 then bias η₁ v.1 + Mc0 v.1 else 0
      | Sum.inr _ => 0, fun _ => rfl⟩
  have hρ : ∀ t, ¬ Gp.IsInput t → ∃ a, Gp.adj a t ∧ ρp t a ≠ 0 := by
    intro t ht
    rcases t with v | j
    · by_cases hex : ∃ a, G.adj a v.1 ∧ ¬ G.IsInput a
      · obtain ⟨a, ha, hai⟩ := hex
        exact ⟨Sum.inl ⟨a, hai⟩, ha, by simp [hρp1]⟩
      · push Not at hex
        have hf : IsFirst G v.1 := by
          have hv := v.2
          unfold Graph.IsInput at hv
          push Not at hv
          obtain ⟨a, ha⟩ := hv
          exact ⟨a, ha, hex a ha⟩
        by_contra hall
        push Not at hall
        obtain ⟨x, x', hne⟩ := hrow v.1 hf
        have hM0 : ∀ j, M v.1 j = 0 := fun j => by
          have := hall (Sum.inr j) hf
          rwa [hρp2] at this
        apply hne
        rw [hM v.1 x, hM v.1 x']
        simp [hM0]
    · exact absurd (liftGraph_isInput_inr j) ht
  obtain ⟨κ, hκ⟩ := Gp.exists_isTopNumbering
  have hQ : ∀ b : ℝ, b ≠ 0 →
      ¬ (fun α y : ℝ → ℝ => ∀ ξ ∈ Icc (0 : ℝ) 1, α ξ = 0 ∧ y ξ = 0) (fun _ => b) 0 :=
    fun b hb H => hb (H 0 ⟨le_rfl, zero_le_one⟩).1
  obtain ⟨s, hs0, hsep⟩ := exists_rowParam_sepAt hσ hκ hcp_an hcurve hQ
    (rowSep_indep3 hσ hind) ρp βp hρ
  set ζ := rowParam Gp ρp βp s with hζ
  -- the parameter of the composition
  set sV : V → ℝ := fun v => if hv : G.IsInput v then 1 else s (Sum.inl ⟨v, hv⟩) with hsV
  have hsV0 : ∀ v, sV v ≠ 0 := fun v => by
    simp only [hsV]; split_ifs
    · exact one_ne_zero
    · exact hs0 _
  have hsVinl : ∀ v : {v : V // ¬ G.IsInput v}, sV v.1 = s (Sum.inl v) := fun v => by
    simp [hsV, v.2]
  set ηs := rowParam G (fun v a => if G.IsInput a then weight η₁ a v else 1)
    (fun v => if IsFirst G v then bias η₁ v else 0) sV with hηs
  set θs : CParam G ιA := cMk α₁ ηs with hθs
  have hαs : cAlpha θs = α₁ := cAlpha_cMk _ _
  have hηs' : cEta θs = ηs := cEta_cMk _ _
  have hw_in : ∀ a v, G.IsInput a → weight ηs a v = sV v * weight η₁ a v := by
    intro a v ha
    rw [hηs, weight_rowParam]
    by_cases hav : G.adj a v
    · simp [hav, ha]
    · simp [hav, weight_of_not_adj η₁ hav]
  have hinPart : ∀ y v, inPart ηs y v = sV v * inPart η₁ y v := by
    intro y v
    simp only [inPart, Finset.mul_sum, hw_in _ v (Subtype.prop _), mul_assoc]
  have hbias_s : ∀ v, bias ηs v = if IsFirst G v then sV v * bias η₁ v else 0 := by
    intro v
    rw [hηs, bias_rowParam]
    by_cases hb : G.biased v
    · simp [hb]
    · simp [hb, bias_of_not_biased η₁ hb]
  -- the forward relation
  have hrel : ∀ x, LiftRel G r hr ηs (h α₁ x) ζ (fun i => φ i x) := by
    intro x
    refine ⟨fun a v => ?_, fun v hf => ?_, fun v hf => ?_⟩
    · rw [hζ, weight_rowParam, hηs, weight_rowParam]
      by_cases hav : G.adj a.1 v.1
      · have : (liftGraph G r hr).adj (Sum.inl a) (Sum.inl v) := hav
        simp [hρp1, hav, this, a.2, hsVinl v]
      · have : ¬ (liftGraph G r hr).adj (Sum.inl a) (Sum.inl v) := hav
        simp [hav, this]
    · rw [hinPart, hbias_s, ite_eq_left hf, hζ, bias_rowParam,
        ite_eq_left (show Gp.biased (Sum.inl v) from Or.inr hf), hM v.1 x]
      have hw : ∀ j, weight (rowParam Gp ρp βp s) (Sum.inr j) (Sum.inl v) = s (Sum.inl v) * M v.1 j :=
        fun j => by
          rw [weight_rowParam, ite_eq_left (show Gp.adj (Sum.inr j) (Sum.inl v) from hf), hρp2]
      have hsum : ∑ j, weight (rowParam Gp ρp βp s) (Sum.inr j) (Sum.inl v) * φ j x
          = s (Sum.inl v) * ∑ j, M v.1 j * φ j x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hw j]; ring
      rw [hsum, hβp, ite_eq_left hf, hsVinl v]
      ring
    · rw [hbias_s, ite_eq_right hf, hζ, bias_rowParam]
      simp [hβp, hf]
  -- the weights out of hidden neurons of the lifted graph are nonzero
  have hwp : ∀ a t, Gp.adj a t → ¬ Gp.IsInput a → weight ζ a t ≠ 0 := by
    intro a t hat hai
    rcases a with a | j
    · rcases t with v | k
      · rw [hζ, weight_rowParam, ite_eq_left hat]
        rw [hρp1, mul_one]
        exact hs0 _
      · exact absurd hat liftGraph_not_adj_inr
    · exact absurd (liftGraph_isInput_inr j) hai
  -- the kernel at `θs`
  have hker : (compFamily G σ h).kernel θs ≤ (truncFamily G h).kernel θs ⊓ later G ιA := by
    intro dθ hdθ
    rw [mem_kernel_compFamily hh hσd, hαs, hηs'] at hdθ
    set dη := cEta dθ
    set e := cAlpha dθ
    choose Dc0 Dc hD using fun v => memW _ (mem_span_T_var ηs dη e v)
    obtain ⟨ρd, hρd1, hρd2⟩ : ∃ ρd : LiftV G r → LiftV G r → ℝ,
        (∀ v a, ρd (Sum.inl v) (Sum.inl a) = weight dη a.1 v.1) ∧
          (∀ v j, ρd (Sum.inl v) (Sum.inr j) = Dc v.1 j) :=
      ⟨fun t a => match t, a with
        | Sum.inl v, Sum.inl a => weight dη a.1 v.1
        | Sum.inl v, Sum.inr j => Dc v.1 j
        | Sum.inr _, _ => 0, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨βd, hβd⟩ : ∃ βd : LiftV G r → ℝ,
        ∀ v, βd (Sum.inl v) = if IsFirst G v.1 then Dc0 v.1 else bias dη v.1 :=
      ⟨fun t => match t with
        | Sum.inl v => if IsFirst G v.1 then Dc0 v.1 else bias dη v.1
        | Sum.inr _ => 0, fun _ => rfl⟩
    set dζ := rowParam Gp ρd βd (fun _ => 1) with hdζ
    have hwdζ : ∀ a v : {v : V // ¬ G.IsInput v},
        weight dζ (Sum.inl a) (Sum.inl v) = weight dη a.1 v.1 := by
      intro a v
      rw [hdζ, weight_rowParam]
      by_cases hav : G.adj a.1 v.1
      · rw [ite_eq_left (show Gp.adj (Sum.inl a) (Sum.inl v) from hav), hρd1, one_mul]
      · rw [ite_eq_right (show ¬ Gp.adj (Sum.inl a) (Sum.inl v) from hav),
          weight_of_not_adj dη hav]
    have hwdζ' : ∀ (j : Fin r) (v : {v : V // ¬ G.IsInput v}), IsFirst G v.1 →
        weight dζ (Sum.inr j) (Sum.inl v) = Dc v.1 j := by
      intro j v hf
      rw [hdζ, weight_rowParam, ite_eq_left (show Gp.adj (Sum.inr j) (Sum.inl v) from hf), hρd2,
        one_mul]
    have hbdζ : ∀ v : {v : V // ¬ G.IsInput v},
        bias dζ (Sum.inl v) = if IsFirst G v.1 then Dc0 v.1 else bias dη v.1 := by
      intro v
      rw [hdζ, bias_rowParam, hβd]
      by_cases hf : IsFirst G v.1
      · rw [ite_eq_left (show Gp.biased (Sum.inl v) from Or.inr hf), ite_eq_left hf, one_mul]
      · by_cases hb : G.biased v.1
        · rw [ite_eq_left (show Gp.biased (Sum.inl v) from Or.inl hb), ite_eq_right hf, one_mul]
        · have : ¬ Gp.biased (Sum.inl v) := fun h' => h'.elim hb hf
          rw [ite_eq_right this, ite_eq_right hf, bias_of_not_biased dη hb]
    have hvrel : ∀ x, LiftVarRel G r hr ηs (h α₁ x) dη (dfront h α₁ x e) dζ (fun i => φ i x) := by
      intro x
      refine ⟨hwdζ, fun v hf => ?_, fun v hf => ?_⟩
      · rw [hbdζ, ite_eq_left hf]
        simp only [hwdζ' _ v hf]
        rw [hD v.1 x]
        ring
      · rw [hbdζ, ite_eq_right hf]
    -- the descent on the lifted graph
    have hdζ0 : dζ = 0 := by
      refine eq_zero_of_dpre_output_eq_zero hσd hκ hcurve hwp hsep fun o ho ξ _ => ?_
      rcases o with o | j
      · have hoG : G.IsOutput o.1 := by
          refine ⟨?_, fun t ht => ?_⟩
          · have hv := o.2
            unfold Graph.IsInput at hv
            push Not at hv
            exact hv
          · exact ho.2 (Sum.inl ⟨t, G.not_isInput_of_adj ht⟩) ht
        rw [dpre_liftGraph hσd (hrel (xc ξ)) (hvrel (xc ξ))]
        exact hdθ (xc ξ) ⟨o.1, hoG⟩
      · obtain ⟨⟨a, ha⟩, -⟩ := ho
        exact absurd ha liftGraph_not_adj_inr
    refine ⟨?_, fun a v hai => ?_, fun v hf => ?_⟩
    · rw [SetLike.mem_coe, mem_kernel_truncFamily hh, hαs, hηs']
      intro x v
      have hv : ¬ G.IsInput v.1 := by
        obtain ⟨a, ha, -⟩ := v.2
        exact G.not_isInput_of_adj ha
      have e1 := hD v.1 x
      have e2 : Dc0 v.1 = 0 := by
        have := hbdζ ⟨v.1, hv⟩
        rw [ite_eq_left v.2, hdζ0, bias_zero] at this
        exact this.symm
      have e3 : ∀ j, Dc v.1 j = 0 := fun j => by
        have := hwdζ' j ⟨v.1, hv⟩ v.2
        rw [hdζ0, weight_zero] at this
        exact this.symm
      rw [e1, e2]
      simp [e3]
    · by_cases hav : G.adj a v
      · have := hwdζ ⟨a, hai⟩ ⟨v, G.not_isInput_of_adj hav⟩
        rw [hdζ0, weight_zero] at this
        exact this.symm
      · exact weight_of_not_adj dη hav
    · by_cases hv : G.IsInput v
      · have hb : ¬ G.biased v := fun hb => by
          obtain ⟨a, ha⟩ := G.biased_not_input v hb
          exact hv a ha
        exact bias_of_not_biased dη hb
      · have := hbdζ ⟨v, hv⟩
        rw [ite_eq_right hf, hdζ0, bias_zero] at this
        exact this.symm
  refine ⟨θs, hαs, ⟨sV, hsV0, fun a v ha => by rw [hηs', hw_in a v ha]⟩,
    le_antisymm hker (kernel_trunc_inf_later_le hh hσd θs), ?_⟩
  -- the dimension: the scaling is injective and maps the kernel at `θs` into that at `θ₁`
  have hmaps : ∀ dθ ∈ (truncFamily G h).kernel θs ⊓ later G ιA,
      scaleFirst sV dθ ∈ (truncFamily G h).kernel θ₁ ⊓ later G ιA := by
    rintro dθ ⟨htr, hl1, hl2⟩
    have htr := (mem_kernel_truncFamily hh θs dθ).mp htr
    refine ⟨?_, fun a v hai => ?_, fun v hf => ?_⟩
    · rw [SetLike.mem_coe, mem_kernel_truncFamily hh]
      intro x v
      have := htr x v
      rw [hαs, hηs'] at this
      rw [cAlpha_scaleFirst, bias_scaleFirst, ite_eq_left v.2]
      have e : inPartVar η₁ (h α₁ x) (cEta (scaleFirst sV dθ)) (dfront h α₁ x (cAlpha dθ)) v.1
          = (sV v.1)⁻¹ * inPartVar ηs (h α₁ x) (cEta dθ) (dfront h α₁ x (cAlpha dθ)) v.1 := by
        simp only [inPartVar, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [weight_scaleFirst, ite_eq_left a.2, hw_in _ _ a.2]
        field_simp [hsV0 v.1]
      rw [e]
      rw [← mul_add, this, mul_zero]
    · rw [weight_scaleFirst, ite_eq_right hai, hl1 a v hai, mul_zero]
    · rw [bias_scaleFirst, ite_eq_right hf, hl2 v hf, mul_zero]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (scaleFirst sV).restrict hmaps)
    (fun x y hxy => Subtype.ext (scaleFirst_injective hsV0 (congrArg Subtype.val hxy)))

end Blocks

end ConservationLaws
