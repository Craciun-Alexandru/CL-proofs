/-
Lemma `na-lem:lift` (Lifting) of Appendix `sec:appendix-nolaw`
(sections/appendix/c-no-laws.tex, Subsection `app-sec:laws`), in a form without networks.

Setting. `X_k`, `k ∈ I`, are smooth vector fields on a finite-dimensional space `E` (the fields
`F_i^x` on the parameters `θ'` of the first `k` layers), and `ρ_k : E → F` are smooth (the
values `-R(u_i(x)) e_i` in `F = ℝ^d`). The lifted fields are the translation lift
`X̃_k(θ', n) = (X_k(θ'), ρ_k(θ'))` (`LiftTL.transLift`), and the hypothesis "scalar networks of
depth `k` have only constant laws" is the hypothesis `OnlyConstLaws X`: every `C¹` function on a
connected open set which is annihilated by all `X_k` is constant there.

* `NonPoly.OnlyConstLaws.exists_lieDim_eq`: every nonempty open set contains a nonempty open set
  on which `Lie{X}` has full rank (the use of Theorem `app-thm:MGP` in the proof).
* `NonPoly.fderiv_lieSpan_transLift_eq_zero`: a `C¹` function annihilated by the lifted fields is
  annihilated by the Lie algebra which they generate.
* `NonPoly.lift_vert_eq_zero_or_exact` (first case of the lemma, the core): either
  `∂_n Φ = 0` on the whole domain, or on a nonempty open set there are a linear form `l ≠ 0` and
  a smooth `φ` with `dφ(X_k) = l(ρ_k)` for all `k`. In the network, the second alternative says
  that `R` is exact at depth `k` (by means of `φ / l_i`, with the other rows fixed).
* `NonPoly.lift_const`: in the first alternative `Φ` is constant on a connected domain.
* `NonPoly.lift_eq_of_primitive` (second case of the lemma): if a `C¹` map `ψ` with
  `dψ(X_k) = ρ_k` is given (in the network `ψ = (φ_1, …, φ_d)` of `na-eq:trivial`), then
  `Φ(θ', Λ + ψ(θ'))` does not depend on `θ'` along connected open sets, that is, `Φ` is a function
  of `n - ψ(θ')`. This holds at every point and needs neither the Lie algebra nor a generic
  point: in the coordinates `Λ = n - ψ(θ')` the lifted fields are the fields `X_k`.
-/
import ConservationLaws.Lift.TL
import ConservationLaws.Paths.FirstIntegral
import ConservationLaws.ForMathlib.Frobenius.BracketC1

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace NonPoly

open Set Module Filter Metric LiftTL
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {I : Type*}

/-- **Only constant laws**: every `C¹` function on a connected open set which is annihilated by
all fields `X_k` is constant there. -/
def OnlyConstLaws (X : I → E → E) : Prop :=
  ∀ U : Set E, IsOpen U → IsPreconnected U → ∀ H : E → ℝ, ContDiffOn ℝ 1 H U →
    (∀ b ∈ U, ∀ k, fderiv ℝ H b (X k b) = 0) → ∀ b ∈ U, ∀ b' ∈ U, H b = H b'

/-- A `C¹` function annihilated by smooth fields `B k` is annihilated by `Lie{B}`. -/
theorem fderiv_lieSpan_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {B : I → G → G} (hB : ∀ k, ContDiff ℝ ∞ (B k)) {W : Set G}
    (hW : IsOpen W) {Φ : G → ℝ} (hΦ : ContDiffOn ℝ 1 Φ W)
    (hann : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (B k p) = 0) {Y : G → G} (hY : LieSpan B Y) :
    ∀ p ∈ W, fderiv ℝ Φ p (Y p) = 0 := by
  induction hY with
  | gen k => exact fun p hp => hann p hp k
  | add _ _ ihY ihZ =>
    intro p hp
    rw [Pi.add_apply, map_add, ihY p hp, ihZ p hp, add_zero]
  | smul c _ ih =>
    intro p hp
    rw [Pi.smul_apply, map_smul, ih p hp, smul_zero]
  | @bracket Y Z hY hZ ihY ihZ =>
    have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    exact Frobenius.fderiv_apply_lieBracket_eq_zero ((hY.contDiff hB).of_le h2)
      ((hZ.contDiff hB).of_le (by exact_mod_cast le_top)) hW hΦ ihY ihZ

/-- A `C¹` function annihilated by the lifted fields is annihilated by the Lie algebra which they
generate. -/
theorem fderiv_lieSpan_transLift_eq_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X : I → E → E} {ρ : I → E → F} (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hρ : ∀ k, ContDiff ℝ ∞ (ρ k)) {W : Set (E × F)} (hW : IsOpen W) {Φ : E × F → ℝ}
    (hΦ : ContDiffOn ℝ 1 Φ W) (hann : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (transLift X ρ k p) = 0)
    {Y : E × F → E × F} (hY : LieSpan (transLift X ρ) Y) : ∀ p ∈ W, fderiv ℝ Φ p (Y p) = 0 :=
  fderiv_lieSpan_eq_zero (contDiff_transLift hX hρ) hW hΦ hann hY

/-- **Full rank from only constant laws** (the use of Theorem `app-thm:MGP` in the proof of
Lemma `na-lem:lift`): every nonempty open set contains a nonempty open set on which
`dim ev Lie{X} = dim E`. -/
theorem OnlyConstLaws.exists_lieDim_eq [FiniteDimensional ℝ E] {X : I → E → E}
    (hX : ∀ k, ContDiff ℝ ∞ (X k)) (hlaw : OnlyConstLaws X) {B : Set E} (hB : IsOpen B)
    (hBne : B.Nonempty) :
    ∃ O ⊆ B, IsOpen O ∧ O.Nonempty ∧ ∀ b ∈ O, lieDim X b = finrank ℝ E := by
  have hfull : ∃ b₁ ∈ B, finrank ℝ E ≤ lieDim X b₁ := by
    by_contra hne
    push Not at hne
    obtain ⟨x₀, hx₀B, L, hL, hL0⟩ := exists_firstIntegral_of_lieDim_lt hX hB hBne hne
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hL
    have hLc : ContDiffOn ℝ 1 L (ball x₀ r) := fun y hy =>
      ((hball y hy).1.of_le (by exact_mod_cast le_top)).contDiffWithinAt
    have hconst : ∀ y ∈ ball x₀ r, L y = L x₀ := fun y hy =>
      hlaw (ball x₀ r) isOpen_ball (convex_ball x₀ r).isPreconnected L hLc
        (fun b hb k => (hball b hb).2 _ (LieSpan.gen k)) y hy x₀ (mem_ball_self hr)
    have hev : L =ᶠ[𝓝 x₀] fun _ => L x₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hconst
    exact hL0 (by rw [hev.fderiv_eq]; exact fderiv_const_apply _)
  obtain ⟨b₁, hb₁B, hb₁⟩ := hfull
  refine ⟨B ∩ {b | finrank ℝ E ≤ lieDim X b}, inter_subset_left,
    hB.inter (isOpen_setOf_le_lieDim hX _), ⟨b₁, hb₁B, hb₁⟩, fun b hb => ?_⟩
  exact le_antisymm (Submodule.finrank_le _) hb.2

section lift

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty I]
  {X : I → E → E} {ρ : I → E → F}

/-- **Lemma `na-lem:lift`, first case (the core).** Let `X` have only constant laws and let
`Φ(θ', n)` be `C¹` on an open set `W` and annihilated by the lifted fields
`X_k + ρ_k · ∂_n` (equation `na-eq:lift`). Then either `∂_n Φ = 0` on `W`, or there are a
nonempty open set `O`, a linear form `l ≠ 0` and a smooth `φ` on `O` with `dφ(X_k) = l(ρ_k)` on
`O` for all `k`. -/
theorem lift_vert_eq_zero_or_exact (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hρ : ∀ k, ContDiff ℝ ∞ (ρ k)) (hlaw : OnlyConstLaws X) {W : Set (E × F)} (hW : IsOpen W)
    {Φ : E × F → ℝ} (hΦ : ContDiffOn ℝ 1 Φ W)
    (hann : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (transLift X ρ k p) = 0) :
    (∀ p ∈ W, ∀ η : F, fderiv ℝ Φ p (0, η) = 0) ∨
      ∃ O : Set E, IsOpen O ∧ O.Nonempty ∧ ∃ l : F →L[ℝ] ℝ, l ≠ 0 ∧ ∃ φ : E → ℝ,
        ContDiffOn ℝ ∞ φ O ∧ ∀ k, ∀ b ∈ O, fderiv ℝ φ b (X k b) = l (ρ k b) := by
  by_cases hv : ∀ p ∈ W, ∀ η : F, fderiv ℝ Φ p (0, η) = 0
  · exact Or.inl hv
  right
  push Not at hv
  obtain ⟨p₀, hp₀W, η₀, hη₀⟩ := hv
  -- the open set where `dΦ ≠ 0`
  have hcont : ContinuousOn (fun p => fderiv ℝ Φ p) W :=
    hΦ.continuousOn_fderiv_of_isOpen hW le_rfl
  set N : Set (E × F) := W ∩ {p | fderiv ℝ Φ p ≠ 0} with hNdef
  have hNo : IsOpen N := hcont.isOpen_inter_preimage hW isOpen_ne
  have hp₀N : p₀ ∈ N := ⟨hp₀W, fun h => hη₀ (by rw [h]; rfl)⟩
  -- the lift is deficient over the projection of `N`
  have hdefN : ∀ p ∈ N, lieDim (transLift X ρ) p < finrank ℝ E + finrank ℝ F := by
    intro p hp
    have hle : lieEval (transLift X ρ) p ≤ LinearMap.ker (fderiv ℝ Φ p : E × F →ₗ[ℝ] ℝ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨Y, hY, rfl⟩
      exact fderiv_lieSpan_transLift_eq_zero hX hρ hW hΦ hann hY p hp.1
    have hker : LinearMap.ker (fderiv ℝ Φ p : E × F →ₗ[ℝ] ℝ) ≠ ⊤ := by
      intro htop
      apply hp.2
      refine ContinuousLinearMap.ext fun v => ?_
      have : v ∈ LinearMap.ker (fderiv ℝ Φ p : E × F →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
      simpa using this
    have hlt := Submodule.finrank_lt hker
    have h1 := Submodule.finrank_mono hle
    unfold lieDim
    rw [finrank_prod] at hlt
    omega
  have htrans : ∀ b : E, ∀ τ : F, lieDim (transLift X ρ) (b, 0) = lieDim (transLift X ρ) (b, τ) := by
    intro b τ
    have : lieEval (transLift X ρ) (b, 0) = lieEval (transLift X ρ) (b, τ) := by
      unfold lieEval
      congr 1
      ext v
      constructor
      · rintro ⟨Y, hY, rfl⟩
        exact ⟨Y, hY, (hY.lift_props hX hρ).2.1 (b, τ) 0⟩
      · rintro ⟨Y, hY, rfl⟩
        exact ⟨Y, hY, ((hY.lift_props hX hρ).2.1 (b, τ) 0).symm⟩
    unfold lieDim
    rw [this]
  set B : Set E := Prod.fst '' N with hBdef
  have hBo : IsOpen B := isOpenMap_fst _ hNo
  have hBne : B.Nonempty := ⟨p₀.1, p₀, hp₀N, rfl⟩
  obtain ⟨O, hOB, hOo, hOne, hOfull⟩ := hlaw.exists_lieDim_eq hX hBo hBne
  have hdef : ∀ b ∈ O, lieDim (transLift X ρ) (b, 0) < finrank ℝ E + finrank ℝ F := by
    intro b hb
    obtain ⟨p, hpN, hpb⟩ := hOB hb
    rw [htrans b p.2, ← hpb]
    exact hdefN p hpN
  obtain ⟨O', -, hO'ne, hO'o, l, hl, φ, hφ, h⟩ :=
    exists_closed_of_lift_deficient hX hρ hOo hOne hOfull hdef
  exact ⟨O', hO'o, hO'ne, l, hl, φ, hφ, fun k b hb => h _ (LieSpan.gen k) b hb 0⟩

/-- **Lemma `na-lem:lift`, first case, conclusion.** If `∂_n Φ = 0` on a connected open set `W`
on which `Φ` is annihilated by the lifted fields, and `X` has only constant laws, then `Φ` is
constant on `W`. -/
theorem lift_const (hlaw : OnlyConstLaws X) {W : Set (E × F)} (hW : IsOpen W)
    (hWc : IsPreconnected W) {Φ : E × F → ℝ} (hΦ : ContDiffOn ℝ 1 Φ W)
    (hann : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (transLift X ρ k p) = 0)
    (hv : ∀ p ∈ W, ∀ η : F, fderiv ℝ Φ p (0, η) = 0) {p q : E × F} (hp : p ∈ W) (hq : q ∈ W) :
    Φ p = Φ q := by
  have hdiff : DifferentiableOn ℝ Φ W := hΦ.differentiableOn one_ne_zero
  have hX0 : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (X k p.1, 0) = 0 := by
    intro p hp k
    have h1 := hann p hp k
    have h2 := hv p hp (ρ k p.1)
    have e : (X k p.1, (0 : F)) = transLift X ρ k p - (0, ρ k p.1) := by
      simp [transLift]
    rw [e, map_sub, h1, h2, sub_zero]
  -- `Φ` is locally constant on `W`
  have hloc : ∀ p ∈ W, Φ =ᶠ[𝓝 p] fun _ => Φ p := by
    intro p hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW p hp
    have hprod : ∀ b ∈ ball p.1 r, ∀ n ∈ ball p.2 r, (b, n) ∈ W := fun b hb n hn =>
      hball (by rw [← ball_prod_same]; exact ⟨hb, hn⟩)
    -- constant in `n` on the ball
    have hn : ∀ b ∈ ball p.1 r, ∀ n ∈ ball p.2 r, Φ (b, n) = Φ (b, p.2) := by
      intro b hb n hn
      have hd : ∀ m ∈ ball p.2 r, HasFDerivAt (fun m => Φ (b, m))
          ((fderiv ℝ Φ (b, m)).comp (ContinuousLinearMap.inr ℝ E F)) m := by
        intro m hm
        have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (b, m)) (b, m) :=
          (hdiff.differentiableAt (hW.mem_nhds (hprod b hb m hm))).hasFDerivAt
        exact hΦd.comp m (hasFDerivAt_prodMk_right b m)
      refine (convex_ball p.2 r).is_const_of_fderivWithin_eq_zero
        (fun m hm => (hd m hm).differentiableAt.differentiableWithinAt) (fun m hm => ?_) hn
        (mem_ball_self hr)
      rw [fderivWithin_of_isOpen isOpen_ball hm, (hd m hm).fderiv]
      ext η
      simpa using hv (b, m) (hprod b hb m hm) η
    -- constant in `θ'` on the ball, by the hypothesis on the laws
    have hb : ∀ b ∈ ball p.1 r, Φ (b, p.2) = Φ p := by
      intro b hb
      have hc1 : ContDiffOn ℝ 1 (fun b => Φ (b, p.2)) (ball p.1 r) :=
        hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun b hb => hprod b hb p.2 (mem_ball_self hr))
      have hd : ∀ b ∈ ball p.1 r, ∀ k, fderiv ℝ (fun b => Φ (b, p.2)) b (X k b) = 0 := by
        intro b hb k
        have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (b, p.2)) (b, p.2) :=
          (hdiff.differentiableAt (hW.mem_nhds (hprod b hb p.2 (mem_ball_self hr)))).hasFDerivAt
        have hcomp : HasFDerivAt (fun b => Φ (b, p.2))
            ((fderiv ℝ Φ (b, p.2)).comp (ContinuousLinearMap.inl ℝ E F)) b :=
          hΦd.comp b (hasFDerivAt_prodMk_left b p.2)
        rw [hcomp.fderiv]
        simpa using hX0 (b, p.2) (hprod b hb p.2 (mem_ball_self hr)) k
      have := hlaw (ball p.1 r) isOpen_ball (convex_ball p.1 r).isPreconnected _ hc1 hd b hb
        p.1 (mem_ball_self hr)
      simpa using this
    have hmem : ball p r ∈ 𝓝 p := isOpen_ball.mem_nhds (mem_ball_self hr)
    filter_upwards [hmem] with q hq
    rw [← ball_prod_same] at hq
    rw [show q = (q.1, q.2) from rfl, hn q.1 hq.1 q.2 hq.2, hb q.1 hq.1]
  refine hW.is_const_of_fderiv_eq_zero hWc hdiff (fun p hp => ?_) hp hq
  rw [(hloc p hp).fderiv_eq]
  exact fderiv_const_apply _

/-- **Lemma `na-lem:lift`, first case.** If `X` has only constant laws, `Φ` is `C¹` on a connected
open set `W` and annihilated by the lifted fields, and there is no nonempty open set with a
linear form `l ≠ 0` and a smooth `φ` with `dφ(X_k) = l(ρ_k)` (in the network: `R` is not exact),
then `Φ` is constant on `W`. -/
theorem lift_const_of_not_exact (hX : ∀ k, ContDiff ℝ ∞ (X k))
    (hρ : ∀ k, ContDiff ℝ ∞ (ρ k)) (hlaw : OnlyConstLaws X) {W : Set (E × F)} (hW : IsOpen W)
    (hWc : IsPreconnected W) {Φ : E × F → ℝ} (hΦ : ContDiffOn ℝ 1 Φ W)
    (hann : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (transLift X ρ k p) = 0)
    (hne : ¬ ∃ O : Set E, IsOpen O ∧ O.Nonempty ∧ ∃ l : F →L[ℝ] ℝ, l ≠ 0 ∧ ∃ φ : E → ℝ,
        ContDiffOn ℝ ∞ φ O ∧ ∀ k, ∀ b ∈ O, fderiv ℝ φ b (X k b) = l (ρ k b))
    {p q : E × F} (hp : p ∈ W) (hq : q ∈ W) : Φ p = Φ q :=
  lift_const hlaw hW hWc hΦ hann
    ((lift_vert_eq_zero_or_exact hX hρ hlaw hW hΦ hann).resolve_right hne) hp hq

end lift

/-- **Lemma `na-lem:lift`, second case.** Let `ψ : E → F` be `C¹` on an open set `Ω` with
`dψ(X_k) = ρ_k` on `Ω` (in the network: `ψ = (φ_1, …, φ_d)` with `F_i^x φ_i = R(u_i(x))` from
`na-eq:trivial`, `R ∈ 𝒯`). Let `Φ` be `C¹` on an open set `W` and annihilated by the lifted fields.
If `B ⊆ Ω` is a connected open set and `(θ', Λ + ψ(θ')) ∈ W` for `θ' ∈ B`, then
`Φ(θ', Λ + ψ(θ'))` does not depend on `θ' ∈ B`: `Φ` is a function of `n - ψ(θ')`. -/
theorem lift_eq_of_primitive {X : I → E → E} {ρ : I → E → F} (hlaw : OnlyConstLaws X)
    {Ω : Set E} {ψ : E → F} (hψ : ContDiffOn ℝ 1 ψ Ω) (hΩ : IsOpen Ω)
    (hψX : ∀ b ∈ Ω, ∀ k, fderiv ℝ ψ b (X k b) = ρ k b) {W : Set (E × F)} (hW : IsOpen W)
    {Φ : E × F → ℝ} (hΦ : ContDiffOn ℝ 1 Φ W)
    (hann : ∀ p ∈ W, ∀ k, fderiv ℝ Φ p (transLift X ρ k p) = 0) {B : Set E} (hBΩ : B ⊆ Ω)
    (hB : IsOpen B) (hBc : IsPreconnected B) (Λ : F) (hBW : ∀ b ∈ B, (b, Λ + ψ b) ∈ W)
    {b b' : E} (hb : b ∈ B) (hb' : b' ∈ B) : Φ (b, Λ + ψ b) = Φ (b', Λ + ψ b') := by
  have hg : ContDiffOn ℝ 1 (fun b => (b, Λ + ψ b)) B :=
    contDiffOn_id.prodMk (contDiffOn_const.add (hψ.mono hBΩ))
  refine hlaw B hB hBc (fun b => Φ (b, Λ + ψ b)) (hΦ.comp hg hBW) (fun c hc k => ?_) b hb b' hb'
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ c) c :=
    ((hψ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hBΩ hc))).hasFDerivAt
  have hgd : HasFDerivAt (fun b => (b, Λ + ψ b))
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ c)) c :=
    (hasFDerivAt_id c).prodMk (hψd.const_add Λ)
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (c, Λ + ψ c)) (c, Λ + ψ c) :=
    ((hΦ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hBW c hc))).hasFDerivAt
  have hcomp : HasFDerivAt (fun b => Φ (b, Λ + ψ b))
      ((fderiv ℝ Φ (c, Λ + ψ c)).comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ c))) c :=
    hΦd.comp c hgd
  rw [hcomp.fderiv]
  have := hann _ (hBW c hc) k
  simp only [transLift] at this
  simpa [hψX c (hBΩ hc) k] using this

end NonPoly

end ConservationLaws
