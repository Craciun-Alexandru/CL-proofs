/-
The convolutional network with a last layer after global pooling, for Theorem `thm:conv`
(sections/results.tex).

The last layer of `ReadArch.sfamily` is `f_i = c_i + ∑_{c, τ} V_{ic} a^L_c(φ_L(s, τ))`: the
weights `V` are shared by all offsets. For the networks without padding whose last window is
the box of the level `L` this is `c_i + ∑_c V_{ic} ∑_π a^L_c(π)`, the linear layer after global
*sum* pooling. The linear layer after pooling with a factor `κ`,
`f_i = c_i + ∑_c V_{ic} κ ∑_π a^L_c(π)`, is the same network at the parameter `D_κ θ` in which
`V` is replaced by `κ V` (`poolFamily`); `κ = 1/N`, with `N` the number of positions, is global
average pooling.

* `LambdaP p q r h`: the channel law of the hidden channel `h = (m, c)` of these networks,
  `p/2 (‖K^in_c‖² + b_c²) + q b_c - r/2 ‖K^out_c‖²`, where `K^out_c = V[:, c]` for a channel of
  the last hidden level; `zetaP` is its gradient.
* `isLaw_LambdaP_pool`: under property (H) (and with biases or `q = 0`) every `LambdaP` is a
  conservation law of the pooled network for every `κ`: the factor does not change the law.
* `comap_kernel_pool`: `N_κ(θ) = D_κ⁻¹ N_1(D_κ θ)`, and the transfer of the generic statements
  of `Conv/SharedHead.lean` from `κ = 1` to every `κ ≠ 0`.
-/
import ConservationLaws.Conv.Box

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace MainText

namespace Cnn

open scoped RealInnerProductSpace Gradient Topology Classical
open Set Finset Module ConservationLaws.Conv ConservationLaws.Conv.ReadArch

variable {R : ReadArch} {wb : Prop}

/-! ### The channel laws of the shared network -/

variable (R wb) in
/-- The coordinate of the position-wise network which a coordinate of the shared network
occupies: the hidden kernels and biases are the same, `V` is the last kernel at the base
offset. -/
def sidx : R.SWIdx ⊕ R.toArch.BIdx wb → R.toArch.Index wb
  | Sum.inl (Sum.inl ⟨n, d, d', τ⟩) => Sum.inl ⟨⟨n.val, Nat.lt_succ_of_lt n.isLt⟩, d, d', τ⟩
  | Sum.inl (Sum.inr (d, d')) => Sum.inl ⟨⟨R.L, Nat.lt_succ_self R.L⟩, d, d', R.t0 R.L⟩
  | Sum.inr b => Sum.inr b

theorem res_apply (θ : R.toArch.Param wb) (j : R.SWIdx ⊕ R.toArch.BIdx wb) :
    res θ j = θ (sidx R wb j) := by
  rcases j with (⟨n, d, d', τ⟩ | ⟨d, d'⟩) | b <;> rfl

theorem embF_sidx (θs : R.SParam wb) (j : R.SWIdx ⊕ R.toArch.BIdx wb) :
    embF θs (sidx R wb j) = θs j := by
  rw [← res_apply, res_embF]

/-- **The channel law** of the hidden channel `h = (m, c)` of the network with a shared last
layer, as a separable quadratic function of the parameters: `p/2 (‖K_m[c,:,:]‖² + b_c²) + q b_c
- r/2 ‖K^out_c‖²`, with `K^out_c = K_{m+1}[:, c, :]` if `m + 1 < L` and `K^out_c = V[:, c]` if
`m + 1 = L` (`LambdaP_eq`). -/
noncomputable def LambdaP (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) : ℝ :=
  ∑ j, (Arch.wcoef p r h.1.1 h.2 (sidx R wb j) / 2 * θs j ^ 2
    + Arch.bcoef q h.1.1 h.2 (sidx R wb j) * θs j)

/-- The gradient of `LambdaP`: the restriction of the channel vector `ζ_{m,c}` of the
position-wise network at `embF θs`. -/
noncomputable def zetaP (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) : R.SParam wb :=
  res (Arch.zeta p q r h.1.1 h.2 (embF θs))

theorem zetaP_apply (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb)
    (j : R.SWIdx ⊕ R.toArch.BIdx wb) :
    zetaP p q r h θs j
      = Arch.wcoef p r h.1.1 h.2 (sidx R wb j) * θs j + Arch.bcoef q h.1.1 h.2 (sidx R wb j) := by
  rw [zetaP, res_apply, Arch.zeta, WithLp.ofLp_toLp, embF_sidx]

theorem zetaS_eq_zetaP (γ : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    zetaS γ h θs = zetaP 0 1 γ h θs := rfl

theorem hasGradientAt_LambdaP (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    HasGradientAt (LambdaP p q r h) (zetaP p q r h θs) θs := by
  have e : zetaP p q r h θs = WithLp.toLp 2 fun j =>
      Arch.wcoef p r h.1.1 h.2 (sidx R wb j) * θs j + Arch.bcoef q h.1.1 h.2 (sidx R wb j) := by
    ext j; rw [zetaP_apply]
  rw [e]
  exact EuclideanSpace.hasGradientAt_separableQuadratic _ _ θs

theorem gradient_LambdaP (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    ∇ (LambdaP p q r h) θs = zetaP p q r h θs :=
  (hasGradientAt_LambdaP p q r h θs).gradient

theorem contDiff_LambdaP (p q r : ℝ) (h : R.toArch.Hidden) {k : WithTop ℕ∞} :
    ContDiff ℝ k (LambdaP (wb := wb) p q r h) := by
  unfold LambdaP
  refine ContDiff.sum fun j _ => ?_
  have hc : ContDiff ℝ k (fun θs : R.SParam wb => θs j) :=
    (EuclideanSpace.proj j : R.SParam wb →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (hc.pow 2)).add (contDiff_const.mul hc)

theorem embF_zetaP (p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    embF (zetaP p q r h θs) = Arch.zeta p q r h.1.1 h.2 (embF θs) := by
  refine embF_res fun d d' τ => ?_
  rw [Arch.kern_zeta, Arch.kern_zeta, kern_embF_last, kern_embF_last]

theorem zetaP_mem_kernel {σ : ℝ → ℝ} {p q r : ℝ} (hH : PropertyH σ p q r)
    (hσd : Differentiable ℝ σ) (hbias : wb ∨ q = 0) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    zetaP p q r h θs ∈ (sfamily R wb σ).kernel θs := by
  rw [mem_kernel_sfamily_iff hσd, embF_zetaP]
  exact Arch.zeta_mem_kernel hH (fun z _ => hσd z) h.1.2 h.2 hbias _

/-- **The channel laws of the shared network** (`κ = 1`). -/
theorem isLaw_LambdaP {σ : ℝ → ℝ} {p q r : ℝ} (hH : PropertyH σ p q r)
    (hσd : Differentiable ℝ σ) (hbias : wb ∨ q = 0) (h : R.toArch.Hidden) :
    (sfamily R wb σ).IsLaw univ (LambdaP p q r h) where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_LambdaP p q r h).contDiffOn
  orth θs _ := by
    rw [gradient_LambdaP]
    exact zetaP_mem_kernel hH hσd hbias h θs

/-! ### Pooling with a factor `κ` -/

/-- The factor of the coordinate `j` in `D_κ`: `κ` at the entries of `V`, `1` elsewhere. -/
def sc (κ : ℝ) : R.SWIdx ⊕ R.toArch.BIdx wb → ℝ
  | Sum.inl (Sum.inr _) => κ
  | _ => 1

variable (R wb) in
/-- **The map `D_κ`**: multiply the weights `V` of the last layer by `κ`. -/
noncomputable def scale (κ : ℝ) : R.SParam wb →L[ℝ] R.SParam wb :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θs => WithLp.toLp 2 fun j => sc κ j * θs j
      map_add' := fun a b => by ext j; simp [mul_add]
      map_smul' := fun c a => by ext j; simp; ring }

theorem scale_apply (κ : ℝ) (θs : R.SParam wb) (j : R.SWIdx ⊕ R.toArch.BIdx wb) :
    scale R wb κ θs j = sc κ j * θs j := rfl

theorem scale_scale (a b : ℝ) (θs : R.SParam wb) :
    scale R wb a (scale R wb b θs) = scale R wb (a * b) θs := by
  ext j
  rcases j with (_ | _) | _ <;> simp [scale_apply, sc]; ring

theorem scale_one (θs : R.SParam wb) : scale R wb 1 θs = θs := by
  ext j
  rcases j with (_ | _) | _ <;> simp [scale_apply, sc]

theorem scale_inv_scale {κ : ℝ} (hκ : κ ≠ 0) (θs : R.SParam wb) :
    scale R wb κ (scale R wb κ⁻¹ θs) = θs := by
  rw [scale_scale, mul_inv_cancel₀ hκ, scale_one]

theorem scale_injective {κ : ℝ} (hκ : κ ≠ 0) : Function.Injective (scale R wb κ) :=
  fun a b hab => by
    have := congrArg (scale R wb κ⁻¹) hab
    rwa [scale_scale, scale_scale, inv_mul_cancel₀ hκ, scale_one, scale_one] at this

/-- `D_κ ζ(θ) = ζ(D_κ θ)`: the channel vectors commute with `D_κ`. -/
theorem scale_zetaP (κ p q r : ℝ) (h : R.toArch.Hidden) (θs : R.SParam wb) :
    scale R wb κ (zetaP p q r h θs) = zetaP p q r h (scale R wb κ θs) := by
  ext j
  rw [scale_apply, zetaP_apply, zetaP_apply, scale_apply]
  rcases j with (_ | _) | _ <;> simp [sc, sidx, Arch.bcoef]; ring

variable (R wb) in
/-- **The network with the last layer after pooling with the factor `κ`**:
`f_i = c_i + ∑_c V_{ic} κ ∑_τ a^L_c(φ_L(s, τ))`, that is, the shared network at `D_κ θ`. For a
network without padding whose last window is the box of the level `L`, `κ = 1/N` gives the
linear layer after global average pooling over the `N` positions of the level `L`. -/
noncomputable def poolFamily (σ : ℝ → ℝ) (κ : ℝ) :
    Family (R.SParam wb) R.toArch.Input R.toArch.Output :=
  (sfamily R wb σ).comap (scale R wb κ)

theorem differentiableAt_sfamily {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) (θs : R.SParam wb)
    (x : R.toArch.Input) (o : R.toArch.Output) :
    DifferentiableAt ℝ (fun θs => (sfamily R wb σ).f θs x o) θs :=
  (Arch.differentiableAt_pre (fun z _ => hσd z) (fun _ _ _ _ => Set.notMem_empty _) R.L le_rfl
    o.1 o.2).comp θs (embL (R := R) (wb := wb)).differentiableAt

/-- `N_κ(θ) = D_κ⁻¹ N_1(D_κ θ)`. -/
theorem mem_kernel_pool_iff {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) (κ : ℝ)
    {θs v : R.SParam wb} :
    v ∈ (poolFamily R wb σ κ).kernel θs ↔
      scale R wb κ v ∈ (sfamily R wb σ).kernel (scale R wb κ θs) := by
  rw [poolFamily, Family.mem_kernel_comap_iff _ (scale R wb κ).differentiableAt
    (fun x _ o => differentiableAt_sfamily hσd _ x o), ContinuousLinearMap.fderiv]

theorem kernel_pool_eq_comap {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) (κ : ℝ) (θs : R.SParam wb) :
    (poolFamily R wb σ κ).kernel θs
      = ((sfamily R wb σ).kernel (scale R wb κ θs)).comap (scale R wb κ : R.SParam wb →ₗ[ℝ] _) := by
  ext v
  rw [mem_kernel_pool_iff hσd, Submodule.mem_comap]
  rfl

/-- **The channel laws of the pooled network**: for every factor `κ`, the same functions
`LambdaP` as for the sum (`κ = 1`). -/
theorem isLaw_LambdaP_pool {σ : ℝ → ℝ} {p q r : ℝ} (hH : PropertyH σ p q r)
    (hσd : Differentiable ℝ σ) (hbias : wb ∨ q = 0) (κ : ℝ) (h : R.toArch.Hidden) :
    (poolFamily R wb σ κ).IsLaw univ (LambdaP p q r h) where
  isOpen := isOpen_univ
  contDiffOn := (contDiff_LambdaP p q r h).contDiffOn
  orth θs _ := by
    rw [gradient_LambdaP]
    show zetaP p q r h θs ∈ (poolFamily R wb σ κ).kernel θs
    rw [mem_kernel_pool_iff hσd, scale_zetaP]
    exact zetaP_mem_kernel hH hσd hbias h _

/-! ### Transfer of the generic statements -/

/-- A generic statement on the shared network transfers along `D_κ`: if `P` holds where an
analytic `g ≢ 0` does not vanish, then `P ∘ D_κ` holds where `g ∘ D_κ ≢ 0` does not vanish. -/
theorem generic_comp_scale {κ : ℝ} (hκ : κ ≠ 0) {P : R.SParam wb → Prop}
    (hP : ∃ g : R.SParam wb → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → P θs) :
    ∃ g : R.SParam wb → ℝ, AnalyticOnNhd ℝ g univ ∧ (∃ θs, g θs ≠ 0) ∧
      ∀ θs, g θs ≠ 0 → P (scale R wb κ θs) := by
  obtain ⟨g, hg, ⟨θ₁, hθ₁⟩, hgP⟩ := hP
  refine ⟨fun θs => g (scale R wb κ θs), fun θs _ =>
    (hg _ (mem_univ _)).comp ((scale R wb κ).analyticAt θs), ⟨scale R wb κ⁻¹ θ₁, ?_⟩,
    fun θs h => hgP _ h⟩
  simpa [scale_inv_scale hκ] using hθ₁

theorem kernel_pool_eq_bot {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) {κ : ℝ} (hκ : κ ≠ 0)
    {θs : R.SParam wb} (h0 : (sfamily R wb σ).kernel (scale R wb κ θs) = ⊥) :
    (poolFamily R wb σ κ).kernel θs = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [mem_kernel_pool_iff hσd, h0, Submodule.mem_bot] at hv
  exact scale_injective hκ (hv.trans (map_zero _).symm)

theorem kernel_pool_eq_span {σ : ℝ → ℝ} (hσd : Differentiable ℝ σ) {κ : ℝ} (hκ : κ ≠ 0)
    {p q r : ℝ} {θs : R.SParam wb}
    (h0 : (sfamily R wb σ).kernel (scale R wb κ θs)
      = Submodule.span ℝ (range fun h : R.toArch.Hidden => zetaP p q r h (scale R wb κ θs))) :
    (poolFamily R wb σ κ).kernel θs
      = Submodule.span ℝ (range fun h : R.toArch.Hidden => zetaP p q r h θs) := by
  rw [kernel_pool_eq_comap hσd, h0]
  have e : (range fun h : R.toArch.Hidden => zetaP p q r h (scale R wb κ θs))
      = (scale R wb κ : R.SParam wb →ₗ[ℝ] R.SParam wb) ''
          range fun h : R.toArch.Hidden => zetaP p q r h θs := by
    rw [← range_comp]
    congr 1
    funext h
    simp [scale_zetaP]
  rw [e, Submodule.span_image, Submodule.comap_map_eq_of_injective]
  exact scale_injective hκ

end Cnn

end MainText

end ConservationLaws
