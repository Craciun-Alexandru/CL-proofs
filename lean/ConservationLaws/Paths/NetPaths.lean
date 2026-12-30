/-
**From chains to networks** (Section `an-rad`, paragraph "Paths", last paragraph; blueprint
blueprint `paths`, Part C and item E7).

A *path* of the architecture `(d_0, …, d_h)` is a choice `π ℓ` of one neuron in every layer; it
embeds the chain `(1, …, 1)` into the network (`layered.pathEmb`), and every weight lies on some
path (`layered.eq_zero_of_restr_path`).

* `Paths.ChainFullRank σ`: every bias-free chain `(1, …, 1)` with `h ≥ 1` weight layers has full
  Lie rank at some parameter (the paper's lemma "Each scalar chain for this `M` has full generic
  Lie rank"). Proved in the Borel cases `c = 0` or `b = 0` (`Paths.chainFullRank_borel`, from
  `fullRank_chain_borel`).
* `Paths.PathDescent σ`: **named hypothesis** for the descent of the paper (blueprint C1–C3 with
  Gap C and Gap C'): on a dense subset of some nonempty open set of parameters, every vector of
  the tangent kernel of the network restricts on every path to a vector of the tangent kernel of
  the chain at the path's weights.
* `Paths.fullRankScalar_of_chainFullRank`: `ChainFullRank σ` and `PathDescent σ` give
  `FullRankScalar False σ` (blueprint C4 and the end of Part C, via the theorem of Frobenius and
  slices, `Graph.exists_lieRank_eq_finrank_of_slices`).
* `AnalyticStatement.algRadMobiusUnbiased_of_descent`: the hypothesis `algRadMobiusUnbiased`
  from the descent and the chain lemma in the case `b c ≠ 0` (the Borel cases being proved).
* `Paths.fullRank_sqrt_one_add_sq`: `σ = √(1 + z²)` (`σ² = z² + 1`, Borel case `c = 0`) has full
  Lie rank in every bias-free architecture, given `PathDescent σ`.
-/
import ConservationLaws.Paths.NetSlice
import ConservationLaws.Paths.BorelChain
import ConservationLaws.AnalyticProved
import ConservationLaws.Algebraic.Mobius

namespace ConservationLaws

open scoped RealInnerProductSpace Gradient Topology ContDiff Classical
open Set Module

namespace layered

variable {h : ℕ} {d : Fin (h + 1) → ℕ}

/-- The chain architecture `(1, …, 1)` with `h` weight layers. -/
abbrev ones (h : ℕ) : Fin (h + 1) → ℕ := fun _ => 1

/-- The embedding of the chain `(1, …, 1)` into the network along the path `π`. -/
def pathEmb (π : ∀ ℓ, Fin (d ℓ)) (v : LayeredVertex (ones h)) : LayeredVertex d :=
  ⟨v.1, π v.1⟩

theorem pathEmb_injective (π : ∀ ℓ, Fin (d ℓ)) : Function.Injective (pathEmb π) := by
  intro v w hvw
  have h1 : (pathEmb π v).1 = (pathEmb π w).1 := congrArg Sigma.fst hvw
  refine lv_ext h1 ?_
  have := v.2.isLt
  have := w.2.isLt
  simp only [ones] at *
  omega

theorem pathEmb_adj (wb : Prop) (π : ∀ ℓ, Fin (d ℓ)) (a v : LayeredVertex (ones h)) :
    (layered (ones h) wb).adj a v ↔ (layered d wb).adj (pathEmb π a) (pathEmb π v) := Iff.rfl

/-- A path through two given neurons of consecutive layers. -/
def pathThrough (hd : ∀ ℓ, 0 < d ℓ) (a v : LayeredVertex d) : ∀ ℓ, Fin (d ℓ) := fun ℓ =>
  if ha : ℓ = a.1 then ha ▸ a.2 else if hv : ℓ = v.1 then hv ▸ v.2 else ⟨0, hd ℓ⟩

theorem pathEmb_pathThrough_left (hd : ∀ ℓ, 0 < d ℓ) (a v : LayeredVertex d) :
    pathEmb (pathThrough hd a v) (⟨a.1, 0⟩ : LayeredVertex (ones h)) = a := by
  obtain ⟨ℓ, k⟩ := a
  simp [pathEmb, pathThrough]

theorem pathEmb_pathThrough_right (hd : ∀ ℓ, 0 < d ℓ) {a v : LayeredVertex d}
    (hav : a.1 ≠ v.1) :
    pathEmb (pathThrough hd a v) (⟨v.1, 0⟩ : LayeredVertex (ones h)) = v := by
  obtain ⟨ℓ, k⟩ := v
  simp only at hav
  simp [pathEmb, pathThrough, Ne.symm hav]

/-- **Every weight lies on a path**: a parameter of the bias-free network whose restrictions to
all paths vanish is zero. -/
theorem eq_zero_of_restr_path (hd : ∀ ℓ, 0 < d ℓ) (ξ : (layered d False).Param)
    (h0 : ∀ π : ∀ ℓ, Fin (d ℓ), Graph.restr (G' := layered (ones h) False) (pathEmb π) ξ = 0) :
    ξ = 0 := by
  refine Graph.ext_weight_bias (fun a v => ?_) (fun v => ?_)
  · by_cases hav : (layered d False).adj a v
    · have hne : a.1 ≠ v.1 := by
        intro he
        have : a.1.val + 1 = v.1.val := hav
        rw [he] at this
        omega
      have h1 := congrArg (fun ζ => Graph.weight ζ (⟨a.1, 0⟩ : LayeredVertex (ones h))
        ⟨v.1, 0⟩) (h0 (pathThrough hd a v))
      rw [Graph.weight_restr (pathEmb_adj False _), pathEmb_pathThrough_left,
        pathEmb_pathThrough_right hd hne] at h1
      rw [h1]
      simp [Graph.weight]
    · rw [Graph.weight_of_not_adj _ hav, Graph.weight_of_not_adj _ hav]
  · rw [Graph.bias_of_not_biased _ (layered.withoutBiases d v),
      Graph.bias_of_not_biased _ (layered.withoutBiases d v)]

end layered

namespace Paths

open layered

/-- **The chain lemma, as a statement** (Section `an-rad`, lemma "Each scalar chain for this `M`
has full generic Lie rank"): every bias-free chain `(1, …, 1)` with `h ≥ 1` weight layers has
full Lie rank at some parameter. -/
def ChainFullRank (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (dd : Fin (h + 1) → ℕ), (∀ ℓ, dd ℓ = 1) → 0 < h →
    ∃ θ : (layered dd False).Param,
      ((layered dd False).family σ ∅).lieRank θ = finrank ℝ (layered dd False).Param

/-- The chain lemma in the Borel cases (`M` affine and not linear, or `M` fixing `0` and not
affine), from `fullRank_chain_borel`. -/
theorem chainFullRank_borel {σ : ℝ → ℝ} {m : ℕ} {a b c d : ℝ}
    (hσa : AnalyticOnNhd ℝ σ univ) (hσ : MobiusNormal σ m a b c d)
    (hB : (c = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ c ≠ 0)) : ChainFullRank σ :=
  fun _ _ hd1 hh => ⟨_, fullRank_chain_borel hσa hσ hB hd1 hh⟩

/-- **The descent to paths, as a named hypothesis** (Section `an-rad`, paragraph "Paths":
"the variation restricted to each path is a kernel variation of the corresponding chain";
blueprint C1–C3, with the genericity of Gap C and the density of Gap C'). For every bias-free
architecture `(1, d_1, …, d_{h-1}, 1)` with `h ≥ 2` there are a nonempty open set `U` and a
subset `S` dense in `U` such that at every `θ ∈ S ∩ U`, every vector `v` orthogonal to all fields
`∇_θ f_θ(x)` of the network has, on every path `π`, a restriction `v|_π` orthogonal to all
fields of the chain `(1, …, 1)` at the weights `θ|_π` of the path. Not proved here. -/
def PathDescent (σ : ℝ → ℝ) : Prop :=
  ∀ (h : ℕ) (d : Fin (h + 1) → ℕ), 2 ≤ h → (∀ ℓ, 0 < d ℓ) → d 0 = 1 → d (Fin.last h) = 1 →
    ∃ U S : Set (layered d False).Param, IsOpen U ∧ U.Nonempty ∧ U ⊆ closure S ∧
      ∀ θ ∈ S, θ ∈ U → ∀ v : (layered d False).Param,
        (∀ x o, ⟪v, ((layered d False).family σ ∅).field θ x o⟫ = 0) →
          ∀ (π : ∀ ℓ, Fin (d ℓ)) x' o',
            ⟪Graph.restr (G' := layered (ones h) False) (pathEmb π) v,
              ((layered (ones h) False).family σ ∅).field
                (Graph.restr (G' := layered (ones h) False) (pathEmb π) θ) x' o'⟫ = 0

/-- **From chains to networks** (Section `an-rad`, paragraph "Paths", last paragraph: "apply the
chain lemma on slices"; blueprint C4 and the end of Part C). For a real-analytic `σ`, full Lie
rank of all bias-free chains and the descent to paths give full Lie rank at some parameter of
every bias-free architecture `(1, d_1, …, d_{h-1}, 1)`, `h ≥ 2`. -/
theorem fullRankScalar_of_chainFullRank {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ univ)
    (hC : ChainFullRank σ) (hD : PathDescent σ) : AnalyticStatement.FullRankScalar False σ := by
  intro h d hh hd hd0 hdl
  obtain ⟨U, S, hU, hUne, hS, hdesc⟩ := hD h d hh hd hd0 hdl
  obtain ⟨θc, hc⟩ := hC h (ones h) (fun _ => rfl) (by omega)
  exact Graph.exists_lieRank_eq_finrank_of_slices hσ (fun π => pathEmb π) pathEmb_injective
    (fun π => pathEmb_adj False π) (fun _ hv => hv.1) (eq_zero_of_restr_path hd) hc hU hUne hS
    hdesc

/-- The Borel cases (`M` affine and not linear, or `M` fixing `0` and not affine): full Lie rank
of every bias-free architecture `(1, d_1, …, d_{h-1}, 1)`, given only the descent. -/
theorem fullRankScalar_borel {σ : ℝ → ℝ} {m : ℕ} {a b c d : ℝ}
    (hσa : AnalyticOnNhd ℝ σ univ) (hσ : MobiusNormal σ m a b c d)
    (hB : (c = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ c ≠ 0)) (hD : PathDescent σ) :
    AnalyticStatement.FullRankScalar False σ :=
  fullRankScalar_of_chainFullRank hσa (chainFullRank_borel hσa hσ hB) hD

/-! ### The example `σ = √(1 + z²)` -/

/-- The activation `√(1 + z²)`. -/
noncomputable def sqrtOneAddSq (z : ℝ) : ℝ := Real.sqrt (1 + z ^ 2)

theorem analyticOnNhd_sqrtOneAddSq : AnalyticOnNhd ℝ sqrtOneAddSq univ := by
  have h : sqrtOneAddSq = fun z => Real.exp (Real.log (1 + z ^ 2) / 2) := by
    funext z
    have hpos : 0 < 1 + z ^ 2 := by positivity
    rw [sqrtOneAddSq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    ring_nf
  rw [h]
  intro z _
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have h1 : AnalyticAt ℝ (fun z : ℝ => 1 + z ^ 2) z := analyticAt_const.add (analyticAt_id.pow 2)
  exact AnalyticAt.rexp' ((AnalyticAt.log h1 hpos).div analyticAt_const two_ne_zero)

theorem mobiusNormal_sqrtOneAddSq : MobiusNormal sqrtOneAddSq 2 1 1 0 1 :=
  ⟨by norm_num, by norm_num, fun z => by
    rw [sqrtOneAddSq, Real.sq_sqrt (by positivity)]; ring⟩

/-- **`σ = √(1 + z²)` without biases** (Section `an-rad`, paragraph "Paths", case `M` affine:
`σ² = z² + 1`): given the descent to paths, every bias-free architecture `(d_0, …, d_h)` with
positive widths and at least one hidden layer has full Lie rank at some parameter. -/
theorem fullRank_sqrt_one_add_sq (hD : PathDescent sqrtOneAddSq) {h : ℕ}
    (d : Fin (h + 1) → ℕ) (hh : 2 ≤ h) (hd : ∀ ℓ, 0 < d ℓ) :
    ∃ θ : (layered d False).Param,
      ((layered d False).family sqrtOneAddSq ∅).lieRank θ = finrank ℝ (layered d False).Param :=
  AnalyticStatement.fullRank_of_fullRankScalar False analyticOnNhd_sqrtOneAddSq
    (fullRankScalar_borel analyticOnNhd_sqrtOneAddSq mobiusNormal_sqrtOneAddSq
      (Or.inl ⟨rfl, one_ne_zero⟩) hD) d hh hd

end Paths

namespace AnalyticStatement

/-- **The chain lemma in the case `b c ≠ 0`** (Section `an-rad`, lemma "Each scalar chain for
this `M` has full generic Lie rank", blueprint B4), for the activations of
`algRadMobiusUnbiased`. Statement only (being proved separately). -/
def chainMobius : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ univ → ¬ IsRat σ →
    ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
      d ≠ 0 → a * d - b * c ≠ 0 → b * c ≠ 0 →
      (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → Paths.ChainFullRank σ

/-- **The descent to paths** (`Paths.PathDescent`) for the activations of
`algRadMobiusUnbiased`. Statement only. -/
def pathDescentMobius : Prop :=
  ∀ σ : ℝ → ℝ, AnalyticOnNhd ℝ σ univ → ¬ IsRat σ →
    ∀ (m : ℕ) (a b c d : ℝ), 2 ≤ m → (∀ k : ℕ, 1 ≤ k → k < m → ¬ IsRat (fun z => σ z ^ k)) →
      d ≠ 0 → a * d - b * c ≠ 0 → (b ≠ 0 ∨ c ≠ 0) →
      (∀ z, (c * z ^ m + d) * σ z ^ m = a * z ^ m + b) → Paths.PathDescent σ

/-- **The paper's path case** (`algRadMobiusUnbiased`) from the chain lemma in the case
`b c ≠ 0` and the descent to paths; the Borel cases of the chain lemma are proved. -/
theorem algRadMobiusUnbiased_of_descent (hC : chainMobius) (hD : pathDescentMobius) :
    algRadMobiusUnbiased := by
  intro σ hσ hnr m a b c d hm hmin hd hdet hbc hS
  have hN : Paths.MobiusNormal σ m a b c d := Paths.MobiusNormal.of_eq (by omega) hdet hS
  have hPD := hD σ hσ hnr m a b c d hm hmin hd hdet hbc hS
  by_cases hbc' : b * c = 0
  · have hB : (c = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ c ≠ 0) := by
      rcases mul_eq_zero.mp hbc' with hb | hc
      · exact Or.inr ⟨hb, hbc.resolve_left (not_not.mpr hb)⟩
      · exact Or.inl ⟨hc, hbc.resolve_right (not_not.mpr hc)⟩
    exact Paths.fullRankScalar_borel hσ hN hB hPD
  · exact Paths.fullRankScalar_of_chainFullRank hσ
      (hC σ hσ hnr m a b c d hm hmin hd hdet hbc' hS) hPD

end AnalyticStatement

end ConservationLaws
