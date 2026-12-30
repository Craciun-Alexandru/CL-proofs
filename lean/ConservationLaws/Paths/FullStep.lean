/-
**The full-rank step of the chain lemma** (Section `an-rad`, lemma "Each scalar chain for this
`M` has full generic Lie rank", proof, paragraph "Induct on length ... This proves full rank";
blueprint `paths`, B4, "Full(n) from Full(n-1), Aux(n-1)"), for three
smooth fields `S₀, S₁, S₂` on the tail `ℝⁿ` and the fields `ghat S` on `ℝ^{n+1}`.

`exists_lieDim_ghat`: if `Lie{S}` has full rank `n` at some point and there is no local
function `ψ` with `dψ(S₀) = 0`, `dψ(S₁) = 1`, `dψ(S₂) = 0` (the obstruction "`Sψ = H`"), then
`Lie{ghat S}` has full rank `n + 1` at some point.

Proof (the paper's argument, with the repairs of the blueprint, B4 and Part F.2). If the ideal
`𝔞 = Lie{ad(S₁)^j S₀, ad(S₁)^j S₂}` has rank `n` at some `q`, then at `(0, q)` the lifts of `𝔞`
and `ghat₁` span (`lieDim_ghat_of_agen`). Otherwise `dim ev Lie{ghat S} ≤ 1 + dim ev 𝔞 ≤ n`
everywhere (`lieDim_ghat_le`); on the open set `U` of points whose tail is a point of full rank
of `Lie{S}`, Frobenius (`exists_firstIntegral_of_lieDim_lt`) gives `L` annihilated near a point
`x₀ ∈ U` by `Lie{ghat S}`, with `DL(x₀) ≠ 0`. Then `∂₀L ≢ 0` near `x₀` (else `L` would be
annihilated by `Lie{S} ⊆ ℝS₁ + 𝔞`, of full rank), and the implicit function theorem
(`ContDiffAt.implicitFunction`) applied to `L(s₀, q) = L(p₀)` near a point `p₀` with
`∂₀L(p₀) ≠ 0` gives `ψ` with `dψ(S₀) = dψ(S₂) = 0`, `dψ(S₁) = e^{-2ψ}`; `ψ̃ = e^{2ψ}/2` is the
forbidden function.
-/
import ConservationLaws.Paths.IdealSplit
import ConservationLaws.Paths.FirstIntegral
import ConservationLaws.ForMathlib.ODE.FlowContDiff

namespace ConservationLaws

namespace Paths

open VectorField Filter Topology Module Set
open scoped ContDiff

variable {n : ℕ} {S : Fin 3 → (Fin n → ℝ) → (Fin n → ℝ)}

/-- The first unit vector `(1, 0, …, 0)`. -/
def e0 (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons 1 0

theorem cons_eq (α : ℝ) (v : Fin n → ℝ) :
    (Fin.cons α v : Fin (n + 1) → ℝ) = α • e0 n + consZero n v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [e0]

theorem ghat_zero_apply (x : Fin (n + 1) → ℝ) : ghat S 0 x = consZero n (S 0 (Fin.tail x)) := by
  simp [ghat, liftF_apply]

theorem ghat_two_apply (x : Fin (n + 1) → ℝ) : ghat S 2 x = consZero n (S 2 (Fin.tail x)) := by
  simp [ghat, liftF_apply]

theorem ghat_one_apply (x : Fin (n + 1) → ℝ) :
    ghat S 1 x = Real.exp (-2 * x 0) • e0 n + consZero n (S 1 (Fin.tail x)) := by
  have : (H0f x : Fin (n + 1) → ℝ) = Real.exp (-2 * x 0) • e0 n := by
    rw [H0f, cons_eq, map_zero, add_zero]
  simp [ghat, liftF_apply, this]

theorem lieEval_eq_top_of_lieDim {B : ℕ → (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ}
    (h : n ≤ lieDim B q) : lieEval B q = ⊤ :=
  Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by simpa [lieDim] using h))

/-- **Case A**: if `𝔞` has full rank at `q`, then `Lie{ghat S}` has full rank at `(0, q)`. -/
theorem lieDim_ghat_of_agen (hS : ∀ k, ContDiff ℝ ∞ (S k)) {q : Fin n → ℝ}
    (hq : lieDim (agen S) q = n) : lieDim (ghat S) (Fin.cons 0 q) = n + 1 := by
  set x : Fin (n + 1) → ℝ := Fin.cons 0 q with hx
  have htop : lieEval (agen S) q = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hq)
  have hle : (lieEval (agen S) q).map (consZero n).toLinearMap
      ≤ lieEval (ghat S) x := by
    rw [lieEval, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
    have := (LieSpan.liftF_ghat hS hZ).mem_lieEval x
    rwa [liftF_apply, hx, Fin.tail_cons] at this
  have hcons : ∀ v, consZero n v ∈ lieEval (ghat S) x := fun v =>
    hle ⟨v, by rw [htop]; trivial, rfl⟩
  have htop' : lieEval (ghat S) x = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hG1 := (LieSpan.gen (B := ghat S) 1).mem_lieEval x
    rw [ghat_one_apply, hx, Fin.tail_cons] at hG1
    have e : w = w 0 • (Real.exp (-2 * (Fin.cons 0 q : Fin (n + 1) → ℝ) 0) • e0 n
        + consZero n (S 1 q)) + consZero n (Fin.tail w - w 0 • S 1 q) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [e0, Fin.tail]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ hG1) (hcons _)
  rw [lieDim, htop', finrank_top, Module.finrank_fin_fun]

/-- `dim ev_x Lie{ghat S} ≤ 1 + dim ev_{tail x} 𝔞`. -/
theorem lieDim_ghat_le (hS : ∀ k, ContDiff ℝ ∞ (S k)) (x : Fin (n + 1) → ℝ) :
    lieDim (ghat S) x ≤ 1 + lieDim (agen S) (Fin.tail x) := by
  have hle : lieEval (ghat S) x ≤ (Submodule.span ℝ {ghat S 1 x}) ⊔
      (lieEval (agen S) (Fin.tail x)).map (consZero n).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨c, Z, hZ, rfl⟩ := LieSpan.ghat_split hS hY
    simp only [Pi.add_apply, Pi.smul_apply, SetLike.mem_coe]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [liftF_apply]
    exact Submodule.mem_map_of_mem (hZ.mem_lieEval _)
  have h1 : finrank ℝ (Submodule.span ℝ {ghat S 1 x}) ≤ 1 := (finrank_span_le_card _).trans (by simp)
  calc lieDim (ghat S) x ≤ finrank ℝ ↥((Submodule.span ℝ {ghat S 1 x}) ⊔
        (lieEval (agen S) (Fin.tail x)).map (consZero n).toLinearMap) :=
        Submodule.finrank_mono hle
    _ ≤ finrank ℝ (Submodule.span ℝ {ghat S 1 x}) + finrank ℝ
        ↥((lieEval (agen S) (Fin.tail x)).map (consZero n).toLinearMap) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ 1 + lieDim (agen S) (Fin.tail x) := add_le_add h1 (Submodule.finrank_map_le _ _)

/-- **The full-rank step** (blueprint B4): if `Lie{S}` has full rank at some point and no local
function `ψ` satisfies `dψ(S₀) = 0`, `dψ(S₁) = 1`, `dψ(S₂) = 0`, then `Lie{ghat S}` has full
rank `n + 1` at some point. -/
theorem exists_lieDim_ghat (hS : ∀ k, ContDiff ℝ ∞ (S k)) (hfull : ∃ q, lieDim S q = n)
    (hno : ∀ (q₀ : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℝ), ¬ ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ ∞ ψ q
      ∧ fderiv ℝ ψ q (S 0 q) = 0 ∧ fderiv ℝ ψ q (S 1 q) = 1 ∧ fderiv ℝ ψ q (S 2 q) = 0) :
    ∃ x, lieDim (ghat S) x = n + 1 := by
  by_cases hA : ∃ q, lieDim (agen S) q = n
  · obtain ⟨q, hq⟩ := hA
    exact ⟨_, lieDim_ghat_of_agen hS hq⟩
  push Not at hA
  exfalso
  obtain ⟨q₁, hq₁⟩ := hfull
  have hlt : ∀ x, lieDim (ghat S) x < n + 1 := fun x => by
    have h1 := lieDim_ghat_le hS x
    have h2 : lieDim (agen S) (Fin.tail x) ≤ n :=
      (Submodule.finrank_le _).trans (by simp)
    have h3 := hA (Fin.tail x)
    omega
  set W : Set (Fin n → ℝ) := {q | n ≤ lieDim S q} with hWdef
  have hW : IsOpen W := isOpen_setOf_le_lieDim hS n
  set U : Set (Fin (n + 1) → ℝ) := (tailL n) ⁻¹' W with hUdef
  have hU : IsOpen U := hW.preimage (tailL n).continuous
  have hUne : U.Nonempty := ⟨Fin.cons 0 q₁, by simp [hUdef, hWdef, hq₁]⟩
  obtain ⟨x₀, hx₀U, L, hL, hL0⟩ := exists_firstIntegral_of_lieDim_lt (contDiff_ghat hS) hU hUne
    (fun x _ => by simpa [Module.finrank_fin_fun] using hlt x)
  obtain ⟨O, hOsub, hO, hx₀O⟩ := eventually_nhds_iff.mp (hL.and (hU.mem_nhds hx₀U))
  have htopS : ∀ x ∈ U, lieEval S (Fin.tail x) = ⊤ := fun x hx => by
    have hx' : n ≤ lieDim S (Fin.tail x) := hx
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by simpa [lieDim] using hx'))
  -- `∂₀ L` does not vanish identically on `O`
  have hex : ∃ p₀ ∈ O, fderiv ℝ L p₀ (e0 n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hL0
    have hgood := (hOsub x₀ hx₀O).1.2
    have hkill : ∀ v, fderiv ℝ L x₀ (consZero n v) = 0 := by
      intro v
      have hv : v ∈ lieEval S (Fin.tail x₀) := by rw [htopS x₀ (hOsub x₀ hx₀O).2]; trivial
      have hle : lieEval S (Fin.tail x₀) ≤ LinearMap.ker
          ((fderiv ℝ L x₀ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ).comp (consZero n).toLinearMap) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨Y, hY, rfl⟩
        obtain ⟨c, Z, hZ, rfl⟩ := LieSpan.S_split hS hY
        have h1 := hgood (ghat S 1) (.gen 1)
        have h2 := hgood (liftF Z) (LieSpan.liftF_ghat hS hZ)
        rw [ghat_one_apply, map_add, map_smul, hcon x₀ hx₀O, smul_zero, zero_add] at h1
        rw [liftF_apply] at h2
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp,
          ContinuousLinearMap.coe_coe, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
          map_add, map_smul, h1, h2, smul_zero, add_zero]
      exact hle hv
    ext v
    rw [← Fin.cons_self_tail v, cons_eq, map_add, map_smul, hcon x₀ hx₀O, hkill]
    simp
  obtain ⟨p₀, hp₀O, hp₀⟩ := hex
  -- the implicit function theorem for `L(s₀, q) = L(p₀)`
  set J : (Fin n → ℝ) × ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).finCons (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)
    with hJdef
  have hJ : ∀ z, J z = Fin.cons z.2 z.1 := fun z => finCons_apply' _ _ _
  set u : (Fin n → ℝ) × ℝ := (Fin.tail p₀, p₀ 0) with hudef
  have hJu : J u = p₀ := by rw [hJ]; exact Fin.cons_self_tail p₀
  set f : (Fin n → ℝ) × ℝ → ℝ := fun z => L (J z) with hfdef
  have hLp : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ L p := by
    filter_upwards [hO.mem_nhds hp₀O] with p hp
    exact (hOsub p hp).1.1
  have hJc : Tendsto J (𝓝 u) (𝓝 p₀) := by
    have := J.continuous.continuousAt (x := u)
    rwa [ContinuousAt, hJu] at this
  have hfev : ∀ᶠ z in 𝓝 u, ContDiffAt ℝ ∞ f z := by
    filter_upwards [hJc.eventually hLp] with z hz
    exact hz.comp z J.contDiff.contDiffAt
  have hfu : ContDiffAt ℝ ∞ f u := hfev.self_of_nhds
  have hLp₀ : DifferentiableAt ℝ L (J u) := by
    rw [hJu]; exact hLp.self_of_nhds.differentiableAt (by simp)
  have hfd : fderiv ℝ f u = (fderiv ℝ L p₀).comp J := by
    have := hLp₀.hasFDerivAt.comp u J.hasFDerivAt
    rw [hJu] at this
    exact this.fderiv
  set κ := fderiv ℝ L p₀ (e0 n) with hκ
  have hinr : ∀ t, (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) t = t * κ := by
    intro t
    rw [ContinuousLinearMap.comp_apply, hfd, ContinuousLinearMap.comp_apply, hJ]
    simp only [ContinuousLinearMap.inr_apply]
    rw [cons_eq, map_zero, add_zero, map_smul, smul_eq_mul]
  have hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap
      (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)
      (κ⁻¹ • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.ext fun t => ?_)
      (ContinuousLinearMap.ext fun t => ?_), rfl⟩
    · rw [ContinuousLinearMap.comp_apply, hinr]
      change (κ⁻¹ * t) * κ = t
      field_simp
    · rw [ContinuousLinearMap.comp_apply]
      change κ⁻¹ * ((fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ) t) = t
      rw [hinr]
      field_simp
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ψ := hfu.implicitFunction pn hinv with hψdef
  have hψu : ψ u.1 = u.2 := hfu.implicitFunction_apply_self pn hinv
  have hψev : ∀ᶠ q in 𝓝 u.1, f (q, ψ q) = f u := hfu.eventually_apply_implicitFunction pn hinv
  have hψcd : ∀ᶠ q in 𝓝 u.1, ContDiffAt ℝ ∞ ψ q :=
    ContDiffAt.eventually_contDiffAt_implicitFunction hfev hfu pn hinv
  set P : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun q => J (q, ψ q) with hPdef
  have hPu : P u.1 = p₀ := by simp only [hPdef, hψu]; exact hJu
  have hPc : Tendsto P (𝓝 u.1) (𝓝 p₀) := by
    have h := J.continuous.continuousAt.comp (x := u.1)
      (continuousAt_id.prodMk (hfu.contDiffAt_implicitFunction pn hinv).continuousAt)
    rw [ContinuousAt] at h
    rwa [show (J ∘ fun q => (id q, ψ q)) u.1 = p₀ from hPu] at h
  have hdc : ContinuousAt (fun p => fderiv ℝ L p (e0 n)) p₀ :=
    ((hLp.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
      continuousAt_const
  have hev2 : ∀ᶠ q in 𝓝 u.1, P q ∈ O ∧ fderiv ℝ L (P q) (e0 n) ≠ 0 :=
    hPc.eventually ((show ∀ᶠ p in 𝓝 p₀, p ∈ O from hO.mem_nhds hp₀O).and
      (hdc.eventually (isOpen_ne.mem_nhds hp₀)))
  -- the derivatives of `ψ` along the `S_k`
  have key : ∀ᶠ q in 𝓝 u.1, ContDiffAt ℝ ∞ ψ q ∧ fderiv ℝ ψ q (S 0 q) = 0
      ∧ fderiv ℝ ψ q (S 1 q) = Real.exp (-2 * ψ q) ∧ fderiv ℝ ψ q (S 2 q) = 0 := by
    filter_upwards [hψcd, hψev.eventually_nhds, hev2] with q hq hqev hq2
    obtain ⟨hqO, hq0⟩ := hq2
    have hg : fderiv ℝ (fun q' => L (P q')) q = 0 := by
      have : (fun q' => L (P q')) =ᶠ[𝓝 q] fun _ => f u := hqev
      rw [this.fderiv_eq]
      simp
    have hLq : DifferentiableAt ℝ L (P q) := ((hOsub _ hqO).1.1).differentiableAt (by simp)
    have hPd : HasFDerivAt P (J.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
        (fderiv ℝ ψ q))) q :=
      J.hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hq.differentiableAt (by simp)).hasFDerivAt)
    have hchain : ∀ v, fderiv ℝ L (P q) (fderiv ℝ ψ q v • e0 n + consZero n v) = 0 := by
      intro v
      have e := (hLq.hasFDerivAt.comp q hPd).fderiv
      rw [show (L ∘ P) = fun q' => L (P q') from rfl, hg] at e
      have h0 := congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T v) e
      simp only [zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, hJ, cons_eq] at h0
      exact h0.symm
    have hgood := (hOsub _ hqO).1.2
    have htail : Fin.tail (P q) = q := by simp [hPdef, hJ]
    have hP0 : P q 0 = ψ q := by simp [hPdef, hJ]
    have hk : ∀ k : Fin 3, fderiv ℝ L (P q) (consZero n (S k q)) = 0 →
        fderiv ℝ ψ q (S k q) = 0 := by
      intro k h1
      have h2 := hchain (S k q)
      rw [map_add, map_smul, h1, add_zero, smul_eq_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_right hq0
    refine ⟨hq, hk 0 ?_, ?_, hk 2 ?_⟩
    · have := hgood (ghat S 0) (.gen 0)
      rwa [ghat_zero_apply, htail] at this
    rotate_left
    · have := hgood (ghat S 2) (.gen 2)
      rwa [ghat_two_apply, htail] at this
    have h1 := hgood (ghat S 1) (.gen 1)
    rw [ghat_one_apply, htail, hP0, map_add, map_smul, smul_eq_mul] at h1
    have h2 := hchain (S 1 q)
    rw [map_add, map_smul, smul_eq_mul] at h2
    have : (fderiv ℝ ψ q (S 1 q) - Real.exp (-2 * ψ q)) * fderiv ℝ L (P q) (e0 n) = 0 := by
      linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hq0)
  -- the forbidden function `ψ̃ = e^{2ψ}/2`
  apply hno u.1 (fun q => (1 / 2 : ℝ) * Real.exp (2 * ψ q))
  filter_upwards [key] with q hq
  obtain ⟨hq, h0, h1, h2⟩ := hq
  have hd : HasFDerivAt (fun q => (1 / 2 : ℝ) * Real.exp (2 * ψ q))
      ((1 / 2 : ℝ) • (Real.exp (2 * ψ q) • ((2 : ℝ) • fderiv ℝ ψ q))) q :=
    (((hq.differentiableAt (by simp)).hasFDerivAt.const_smul (2 : ℝ)).exp).const_mul (1 / 2)
  refine ⟨contDiffAt_const.mul (Real.contDiff_exp.contDiffAt.comp q
    (contDiffAt_const.mul hq)), ?_, ?_, ?_⟩
  · rw [hd.fderiv]; simp [h0]
  · rw [hd.fderiv]
    simp only [smul_apply, smul_eq_mul, h1]
    rw [show (1 / 2 : ℝ) * (Real.exp (2 * ψ q) * (2 * Real.exp (-2 * ψ q)))
      = Real.exp (2 * ψ q + -2 * ψ q) by rw [Real.exp_add]; ring]
    simp
  · rw [hd.fderiv]; simp [h2]

end Paths

end ConservationLaws
