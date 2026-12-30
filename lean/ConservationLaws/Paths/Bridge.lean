/-
From the chain network to the chain fields (blueprint B2, Lemma B2a "module lemma", Part E4).

For `σ` in Möbius normal form (`MobiusNormal`), the pullback of the network field
`X_x = ∇_θ f_θ(x)` of the chain `(1, …, 1)` without biases by the logarithmic chart satisfies
`f^{m-1} X̃_x = Y₀ + F Y₁ + F² Y₂` with `F = f^m` and the chain fields `Y_k = chainField k`
(`pullback_field_identity`). Three inputs with distinct values of `F` (the chain realizes a
Möbius map in `x^m`, which is injective, `chainU_pow_injective`) give the `Y_k` as combinations of
network fields with smooth coefficients (Lagrange interpolation), so that
`dim ev_s Lie{Y₀, Y₁, Y₂} ≤ K(expChart s)` (`lieDim_chainField_le_lieRank`).
-/
import ConservationLaws.Paths.ChainNet
import ConservationLaws.Paths.ChainField
import ConservationLaws.Paths.Chart
import ConservationLaws.Poly.TwoScaleWords
import ConservationLaws.NetworkRegularity

namespace ConservationLaws

namespace Paths

open Mobius OnePower VectorField Module
open scoped ContDiff Gradient Classical

variable {σ : ℝ → ℝ} {m : ℕ} {a b c d : ℝ}

/-- The coefficients in logarithmic coordinates are the network coefficients `Pnet`. -/
theorem coef_rev_eq_Pnet (hΔ : a * d - b * c ≠ 0) : ∀ (n : ℕ) (s : Fin n → ℝ) (w : ℕ → ℝ),
    (∀ k : Fin n, w k = Real.exp (s (Fin.rev k))) →
    ∀ k : Fin n, coef m a b c d n s (Fin.rev k) = Pnet m a b c d w k (n - 1)
  | 0, _, _, _, k => Fin.elim0 k
  | n + 1, s, w, hw, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [Fin.rev_last, coef_zero, Nat.add_sub_cancel, Fin.val_last, Pnet_self]
    · have hk' := k'.isLt
      rw [Fin.rev_castSucc, coef_succ]
      have ih := coef_rev_eq_Pnet hΔ n (Fin.tail s) w (fun j => by
        have := hw (Fin.castSucc j)
        rw [Fin.val_castSucc, Fin.rev_castSucc] at this
        exact this) k'
      rw [ih, Fin.val_castSucc, Nat.add_sub_cancel]
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Pnet_succ w (by omega)]
      have hwn : w (n' + 1) = Real.exp (s 0) := by
        have := hw (Fin.last (n' + 1))
        rwa [Fin.rev_last, Fin.val_last] at this
      rw [hwn, ← Real.exp_nat_mul, push_dilate (Real.exp_pos _).ne' hΔ,
        push_dil (Real.exp_pos _).ne']
      rfl

/-- The chain realizes an injective map of `x^m`: different values of `x^m` give different values
of `u_j^m`. -/
theorem chainU_pow_injective (hσ : MobiusNormal σ m a b c d) {w : ℕ → ℝ} (hw : ∀ j, w j ≠ 0)
    {x y : ℝ} (hxy : x ^ m ≠ y ^ m) : ∀ j, chainU σ w x j ^ m ≠ chainU σ w y j ^ m := by
  intro j
  induction j with
  | zero =>
    simp only [chainU, mul_pow]
    exact fun h => hxy (mul_left_cancel₀ (pow_ne_zero _ (hw 0)) h)
  | succ j ih =>
    simp only [chainU, mul_pow, hσ.pow_eq]
    intro h
    apply ih
    have hl := pow_ne_zero m (hw (j + 1))
    have h1 := hσ.denom_ne (chainU σ w x j)
    have h2 := hσ.denom_ne (chainU σ w y j)
    have h' := mul_left_cancel₀ hl h
    rw [div_eq_div_iff h1 h2] at h'
    have : (a * d - b * c) * (chainU σ w x j ^ m - chainU σ w y j ^ m) = 0 := by
      linear_combination h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hσ.det_ne)

/-! ### Lagrange interpolation with three nodes -/

/-- The Lagrange coefficients: `∑_j lag k F j (g₀ + F_j g₁ + F_j² g₂) = g_k`. -/
noncomputable def lag (F : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun k j => ![F (j + 1) * F (j + 2), -(F (j + 1) + F (j + 2)), 1] k
    / ((F j - F (j + 1)) * (F j - F (j + 2)))

theorem lag_sum {F : Fin 3 → ℝ} (hF : Function.Injective F) (g : Fin 3 → ℝ) (k : Fin 3) :
    ∑ j, lag F k j * (g 0 + F j * g 1 + F j ^ 2 * g 2) = g k := by
  have h01 : F 0 - F 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hF h) (by decide)
  have h02 : F 0 - F 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hF h) (by decide)
  have h12 : F 1 - F 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hF h) (by decide)
  have h10 : F 1 - F 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hF h) (by decide)
  have h20 : F 2 - F 0 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hF h) (by decide)
  have h21 : F 2 - F 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hF h) (by decide)
  simp only [lag, Fin.sum_univ_three]
  fin_cases k <;> simp <;> field_simp <;> ring

theorem contDiff_lag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Fin 3 → ℝ}
    (hF : ∀ j, ContDiff ℝ ∞ fun s => F s j) (hinj : ∀ s, Function.Injective (F s))
    (k j : Fin 3) : ContDiff ℝ ∞ fun s => lag (F s) k j := by
  simp only [lag]
  refine ContDiff.div ?_ (((hF j).sub (hF _)).mul ((hF j).sub (hF _))) fun s => ?_
  · fin_cases k
    · exact (hF _).mul (hF _)
    · exact ((hF _).add (hF _)).neg
    · exact contDiff_const
  · refine mul_ne_zero (sub_ne_zero.mpr fun h => ?_) (sub_ne_zero.mpr fun h => ?_)
    · have := hinj s h; revert this; fin_cases j <;> decide
    · have := hinj s h; revert this; fin_cases j <;> decide

/-! ### The network fields in logarithmic coordinates -/

variable {h : ℕ} {dd : Fin (h + 1) → ℕ} (hd1 : ∀ ℓ, dd ℓ = 1)

/-- The output vertex of the chain. -/
def outC (hh : 0 < h) : (layered dd False).Output :=
  ⟨vx hd1 h le_rfl, (layered.isOutput_iff (hpos hd1) hh _).mpr rfl⟩

/-- The constant input `x`. -/
def inC (x : ℝ) : (layered dd False).Input → ℝ := fun _ => x

theorem pre_outC (hh : 0 < h) (θ : (layered dd False).Param) (x : ℝ) :
    (layered dd False).pre σ θ (inC x) (outC hd1 hh)
      = chainU σ (wseq hd1 θ) x (h - 1) := by
  have e : (outC hd1 hh : LayeredVertex dd) = vx hd1 (h - 1 + 1) (by omega) :=
    vx_congr hd1 (by omega : h = h - 1 + 1) le_rfl (by omega)
  rw [e, pre_eq_chainU hd1 σ θ (inC x) (h - 1) (by omega)]
  rfl

theorem fderiv_outC (hh : 0 < h) (hσd : Differentiable ℝ σ) (θ ξ : (layered dd False).Param)
    (x : ℝ) :
    fderiv ℝ (fun θ' => (layered dd False).pre σ θ' (inC x) (outC hd1 hh)) θ ξ
      = chainDU σ (wseq hd1 θ) (wdseq hd1 ξ) x (h - 1) := by
  have e : (outC hd1 hh : LayeredVertex dd) = vx hd1 (h - 1 + 1) (by omega) :=
    vx_congr hd1 (by omega : h = h - 1 + 1) le_rfl (by omega)
  simp only [e]
  rw [fderiv_eq_chainDU hd1 hσd θ ξ (inC x) (h - 1) (by omega)]
  rfl

/-- The pulled-back network field at the input `x`. -/
noncomputable def netField (σ : ℝ → ℝ) (hh : 0 < h) (x : ℝ) : (Fin h → ℝ) → (Fin h → ℝ) :=
  pullback ℝ (expChart hd1) (((layered dd False).family σ ∅).gens (inC x, outC hd1 hh))

/-- **The pulled-back network field**: `f^{m-1} X̃_x = Y₀ + F Y₁ + F² Y₂`, `F = f^m`. -/
theorem pullback_field_identity (hσ : MobiusNormal σ m a b c d) (hσd : Differentiable ℝ σ)
    (hh : 0 < h) (x : ℝ) (s : Fin h → ℝ) (i : Fin h) :
    chainU σ (wseq hd1 (expChart hd1 s)) x (h - 1) ^ (m - 1) * netField hd1 σ hh x s i
      = chainField m a b c d h 0 s i
        + chainU σ (wseq hd1 (expChart hd1 s)) x (h - 1) ^ m * chainField m a b c d h 1 s i
        + (chainU σ (wseq hd1 (expChart hd1 s)) x (h - 1) ^ m) ^ 2
          * chainField m a b c d h 2 s i := by
  set w := wseq hd1 (expChart hd1 s) with hwdef
  set k := (Fin.rev i : ℕ) with hk
  have hkh : k < h := (Fin.rev i).isLt
  have hnet : netField hd1 σ hh x s i
      = Real.exp (-s i) * chainDU σ w (fun j => if j = k then 1 else 0) x (h - 1) := by
    rw [netField, pullback_expChart]
    simp only [Family.gens, Graph.family, Family.field]
    rw [wseq_gradient hd1 _ _ hkh, fderiv_outC hd1 hh hσd, ← hwdef]
    congr 2
    funext j
    exact wdseq_unitP hd1 hkh j
  have hid := (chain_identity hσ hσd (wseq_expChart hd1 s) x k (h - 1)).2 (by omega)
  have hwk : w k = Real.exp (s i) := by
    rw [hwdef, hk, wseq_expChart_rev]
  have hP : Pnet m a b c d w k (h - 1) = coef m a b c d h s i := by
    have := coef_rev_eq_Pnet (m := m) hσ.det_ne h s w (fun j => by
      rw [hwdef]
      have := wseq_expChart_rev hd1 s (Fin.rev j)
      rwa [Fin.rev_rev] at this) (Fin.rev i)
    rw [Fin.rev_rev] at this
    exact this.symm
  rw [← hwdef] at hid
  rw [hwk, hP] at hid
  rw [hnet]
  simp only [chainField]
  have e2 : Real.exp (-2 * s i) = Real.exp (-s i) * Real.exp (-s i) := by
    rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp (-s i) * Real.exp (s i) = 1 := by rw [← Real.exp_add]; simp
  calc chainU σ w x (h - 1) ^ (m - 1)
        * (Real.exp (-s i) * chainDU σ w (fun j => if j = k then 1 else 0) x (h - 1))
      = Real.exp (-s i) * Real.exp (-s i) * (Real.exp (s i) * chainU σ w x (h - 1) ^ (m - 1)
        * chainDU σ w (fun j => if j = k then 1 else 0) x (h - 1)) := by
        have e3 : Real.exp (-s i) * Real.exp (-s i) * (Real.exp (s i)
            * chainU σ w x (h - 1) ^ (m - 1) * chainDU σ w (fun j => if j = k then 1 else 0) x (h - 1))
            = (Real.exp (-s i) * Real.exp (s i)) * (Real.exp (-s i)
            * chainU σ w x (h - 1) ^ (m - 1) * chainDU σ w (fun j => if j = k then 1 else 0) x (h - 1))
            := by ring
        rw [e3, e1]
        ring
    _ = _ := by rw [hid, ← e2, quadEval]; ring

theorem contDiff_pullback_gens (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (k : ((layered dd False).Input → ℝ) × (layered dd False).Output) :
    ContDiff ℝ ∞ (pullback ℝ (expChart hd1) (((layered dd False).family σ ∅).gens k)) := by
  have e : pullback ℝ (expChart hd1) (((layered dd False).family σ ∅).gens k)
      = fun s i => Real.exp (-s i)
      * Graph.weight (((layered dd False).family σ ∅).gens k (expChart hd1 s))
        (vx hd1 (Fin.rev i) (Fin.rev i).isLt.le) (vx hd1 (Fin.rev i + 1) (Fin.rev i).isLt) := by
    funext s i
    rw [pullback_expChart]
    beta_reduce
    rw [wseq_eq_weight hd1 _ (Fin.rev i).isLt]
  rw [e]
  refine contDiff_pi.mpr fun i => ?_
  refine (Real.contDiff_exp.comp (contDiff_coord i).neg).mul ?_
  exact (Graph.contDiff_weight _ _).comp
    (((layered dd False).contDiff_field hσa _ _).comp (contDiff_expChart hd1))

/-- **The module lemma** (blueprint B2a): the evaluation of the Lie algebra generated by the
chain fields is at most the rank `K` of the network at the corresponding positive parameter. -/
theorem lieDim_chainField_le_lieRank (hσ : MobiusNormal σ m a b c d)
    (hσa : AnalyticOnNhd ℝ σ Set.univ) (hh : 0 < h) (s : Fin h → ℝ) :
    lieDim (chainField m a b c d h) s
      ≤ ((layered dd False).family σ ∅).lieRank (expChart hd1 s) := by
  have hσd : Differentiable ℝ σ := fun z => (hσa z (Set.mem_univ z)).differentiableAt
  set F := (layered dd False).family σ ∅ with hFdef
  have hB : ∀ k, ContDiff ℝ ∞ (F.gens k) := fun k => (layered dd False).contDiff_field hσa k.1 k.2
  set B' := fun k => pullback ℝ (expChart hd1) (F.gens k) with hB'def
  have hB' : ∀ k, ContDiff ℝ ∞ (B' k) := fun k => contDiff_pullback_gens hd1 hσa k
  have h1 : lieDim B' s ≤ lieDim F.gens (expChart hd1 s) :=
    lieDim_pullback_le ((contDiff_expChart hd1).of_le (by simp)) hB s
  rw [Family.lieRank_eq]
  refine le_trans ?_ h1
  -- three inputs
  set xs : Fin 3 → ℝ := fun j => (j : ℝ) + 1 with hxs
  set u : Fin 3 → (Fin h → ℝ) → ℝ :=
    fun j s => chainU σ (wseq hd1 (expChart hd1 s)) (xs j) (h - 1) with hu
  have hu' : ∀ j, u j = fun s => (layered dd False).pre σ (expChart hd1 s) (inC (xs j))
      (outC hd1 hh) := fun j => funext fun s => (pre_outC hd1 hh _ _).symm
  have hcu : ∀ j, ContDiff ℝ ∞ (u j) := fun j => by
    rw [hu' j]
    exact (Graph.contDiff_pre hσa.contDiff _ _).comp (contDiff_expChart hd1)
  set Fv : (Fin h → ℝ) → Fin 3 → ℝ := fun s j => u j s ^ m with hFv
  have hcF : ∀ j, ContDiff ℝ ∞ fun s => Fv s j := fun j => (hcu j).pow m
  have hm := hσ.one_le
  have hinj : ∀ s, Function.Injective (Fv s) := by
    intro s j j' hjj
    by_contra hne
    refine chainU_pow_injective hσ (wseq_expChart hd1 s) ?_ (h - 1) hjj
    intro hp
    apply hne
    have hp' := (pow_left_inj₀ (by simp [hxs]; positivity) (by simp [hxs]; positivity)
      (by omega : m ≠ 0)).mp hp
    simp only [hxs, add_left_inj, Nat.cast_inj] at hp'
    exact Fin.ext hp'
  have hloc : ∀ k, LocSpan B' Set.univ (chainField m a b c d h k) := by
    intro k
    have hψ : ∀ j, ContDiffOn ℝ ∞ (fun s => lag (Fv s) k j * u j s ^ (m - 1)) Set.univ :=
      fun j => ((contDiff_lag hcF hinj k j).mul ((hcu j).pow _)).contDiffOn
    have hg : ∀ j, LieSpan B' (B' (inC (xs j), outC hd1 hh)) := fun j => LieSpan.gen _
    refine .add (.add (.of (hψ 0) (hg 0) fun _ _ => rfl) (.of (hψ 1) (hg 1) fun _ _ => rfl)
      fun _ _ => rfl) (.of (hψ 2) (hg 2) fun _ _ => rfl) fun s' _ => ?_
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hid : ∀ j, u j s' ^ (m - 1) * B' (inC (xs j), outC hd1 hh) s' i
        = chainField m a b c d h 0 s' i + Fv s' j * chainField m a b c d h 1 s' i
          + Fv s' j ^ 2 * chainField m a b c d h 2 s' i :=
      fun j => pullback_field_identity hd1 hσ hσd hh (xs j) s' i
    have hl := lag_sum (hinj s') (fun k => chainField m a b c d h k s' i) k
    simp only [Fin.sum_univ_three, ← hid] at hl
    rw [← hl]
    ring
  exact Submodule.finrank_mono
    (TwoScale.lieEval_le_of_locSpan hB' isOpen_univ hloc (Set.mem_univ s))

end Paths

end ConservationLaws
