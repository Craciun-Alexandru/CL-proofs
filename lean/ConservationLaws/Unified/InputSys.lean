/-
The inputs as a feature system: the first layer in case (M).
Paper: Appendix D (sections/appendix/d-monomial.tex), `app-sec:cases`, Lemma `app-m-lem:forms`.

An input is a vector `x ∈ ℝ[δ]^n` whose constant coefficients do not vanish. The inputs form a
feature system without parameters and without balances; its readout is `∑_k w_k x_k`.

`inputSys.cov`: for the network `o · ⟨w, x⟩^r` with `⟨w, x_0⟩ = 0` and `w ≠ 0`, the constant
parts of the inputs near `x_0` are reached by moving `w` within its sphere so as to stay
orthogonal to them.
-/
import ConservationLaws.Unified.Cover

set_option linter.unusedSectionVars false

namespace ConservationLaws

namespace Unified

open MvPolynomial Filter Topology

/-- **Rotating a vector to stay orthogonal.** If `⟨w, a₀⟩ = 0`, `w ≠ 0` and `a₀ ≠ 0`, there is a
map `F`, continuous at `a₀` with `F a₀ = w`, such that near `a₀` the vector `F a` is orthogonal to
`a` and has the length of `w`. -/
theorem exists_orth_rotation {n : ℕ} {w a₀ : Fin n → ℝ} (hw : w ≠ 0) (ha₀ : a₀ ≠ 0)
    (h : ∑ k, w k * a₀ k = 0) :
    ∃ F : (Fin n → ℝ) → Fin n → ℝ, ContinuousAt F a₀ ∧ F a₀ = w ∧
      ∀ᶠ a in 𝓝 a₀, ∑ k, F a k * a k = 0 ∧ ∑ k, F a k * F a k = ∑ k, w k * w k := by
  let G : (Fin n → ℝ) → ℝ := fun v => ∑ k, v k * v k
  have hG : Continuous G := by fun_prop
  let p : (Fin n → ℝ) → Fin n → ℝ := fun a k => w k - (∑ i, w i * a i) / G a * a k
  have hS0 : G a₀ ≠ 0 := sum_mul_self_ne_zero ha₀
  have hp : ContinuousAt p a₀ := by
    refine continuousAt_pi.2 fun k => ?_
    have h1 : ContinuousAt (fun a : Fin n → ℝ => ∑ i, w i * a i) a₀ :=
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).continuousAt
    exact continuousAt_const.sub ((h1.div hG.continuousAt hS0).mul (continuous_apply k).continuousAt)
  have hpa₀ : p a₀ = w := by
    funext k; simp [p, h]
  have hN0 : G (p a₀) ≠ 0 := by rw [hpa₀]; exact sum_mul_self_ne_zero hw
  have hN : ContinuousAt (fun a => G (p a)) a₀ := hG.continuousAt.comp hp
  let F : (Fin n → ℝ) → Fin n → ℝ := fun a k => Real.sqrt (G w / G (p a)) * p a k
  refine ⟨F, ?_, ?_, ?_⟩
  · refine continuousAt_pi.2 fun k => ?_
    exact (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.div hN hN0)).mul
      ((continuous_apply k).continuousAt.comp hp)
  · funext k
    simp only [F, hpa₀]
    rw [div_self (show G w ≠ 0 from sum_mul_self_ne_zero hw), Real.sqrt_one, one_mul]
  · filter_upwards [hG.continuousAt.eventually_ne hS0, hN.eventually_ne hN0] with a hS hN'
    constructor
    · simp only [F, mul_assoc, ← Finset.mul_sum]
      refine mul_eq_zero_of_right _ ?_
      simp only [p, sub_mul, Finset.sum_sub_distrib]
      rw [show ∑ k, (∑ i, w i * a i) / G a * a k * a k = (∑ i, w i * a i) / G a * G a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        div_mul_cancel₀ _ hS, sub_self]
    · have hnn : 0 ≤ G w / G (p a) :=
        div_nonneg (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
          (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
      have e : ∑ k, F a k * F a k = Real.sqrt (G w / G (p a)) ^ 2 * G (p a) := by
        simp only [F, G, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, Real.sq_sqrt hnn, div_mul_cancel₀ _ hN']

/-- The inputs: all vectors of polynomials in `δ` whose constant coefficients do not vanish. -/
def Inputs (n : ℕ) : Type := {x : Fin n → Polynomial ℝ // ∀ k, (x k).coeff 0 ≠ 0}

/-- The constant input with the given nonvanishing entries. -/
noncomputable def Inputs.const {n : ℕ} (c : Fin n → ℝ) (hc : ∀ k, c k ≠ 0) : Inputs n :=
  ⟨fun k => Polynomial.C (c k), fun k => by simpa using hc k⟩

/-- The feature system of the inputs: no parameters, no balances. -/
noncomputable def inputSys (n : ℕ) : FeatSys Empty (Inputs n) n where
  a x k := Polynomial.map (C : ℝ →+* MvPolynomial Empty ℝ) (x.1 k)
  κ := Empty
  lower := Empty.elim
  τ := Empty
  nb := Empty.elim
  rho := Empty.elim

namespace inputSys

variable {n : ℕ}

theorem a_apply (x : Inputs n) (k : Fin n) :
    (inputSys n).a x k = Polynomial.map (C : ℝ →+* MvPolynomial Empty ℝ) (x.1 k) := rfl

instance : IsEmpty (inputSys n).κ := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty (inputSys n).τ := inferInstanceAs (IsEmpty Empty)

theorem coeff_a (x : Inputs n) (k : Fin n) (j : ℕ) :
    ((inputSys n).a x k).coeff j = C ((x.1 k).coeff j) := by
  rw [a_apply, Polynomial.coeff_map]

theorem laws (r : ℕ) : (inputSys n).Laws r where
  lower ν := isEmptyElim ν
  euler t := isEmptyElim t

theorem zeroBelow_one : (inputSys n).ZeroBelow 1 := fun _ _ _ h0 h1 => absurd h1 (by omega)

theorem coeff_zero_ne_zero (x : Inputs n) (k : Fin n) : ((inputSys n).a x k).coeff 0 ≠ 0 := by
  rw [coeff_a]; simpa using x.2 k

theorem lowerIndep (θ : Empty → ℝ) : (inputSys n).LowerIndep θ :=
  linearIndependent_empty_type

theorem free0 (x : Inputs n) (θ : Empty → ℝ) : (inputSys n).Free0 x θ :=
  FeatSys.free0_of_isEmpty

theorem nb_injective : Function.Injective (inputSys n).nb := fun t => isEmptyElim t

theorem A0_eq (x : Inputs n) (θ : Empty → ℝ) :
    (inputSys n).A0 x θ = fun k => (x.1 k).coeff 0 := by
  funext k; simp [FeatSys.A0, coeff_a]

theorem Ae_eq (e : ℕ) (x : Inputs n) (θ : Empty → ℝ) :
    (inputSys n).Ae e x θ = fun k => (x.1 k).coeff e := by
  funext k; simp [FeatSys.Ae, coeff_a]

/-- The input `x_k = 1 + k δ`. -/
noncomputable def linInput (n : ℕ) : Inputs n :=
  ⟨fun k => 1 + Polynomial.C (k : ℝ) * Polynomial.X, fun k => by simp⟩

/-- For `n ≥ 2` some input has linearly independent first two terms. -/
theorem exists_input_linearIndependent (hn : 2 ≤ n) (θ : Empty → ℝ) :
    ∃ x : Inputs n, LinearIndependent ℝ ![(inputSys n).A0 x θ, (inputSys n).Ae 1 x θ] := by
  refine ⟨linInput n, linearIndependent_pair_of_minor (k := ⟨0, by omega⟩) (k' := ⟨1, by omega⟩)
    ?_⟩
  rw [A0_eq, Ae_eq]
  simp [linInput, Polynomial.coeff_one, Polynomial.coeff_X]

/-- The coefficient field of the constant coefficient of the readout at an input: the constant
vector field `(x_k)_0` in the direction of the output weights. -/
theorem coeffFam_readout {N : ℕ} (hN : 0 < N) (x : Inputs n) (θ : Empty ⊕ Fin n → ℝ) :
    coeffFam N (inputSys n).readout (x, ⟨0, hN⟩) θ =
      Sum.elim Empty.elim fun k => (x.1 k).coeff 0 := by
  funext i
  rcases i with e | k
  · exact e.elim
  · classical
    simp [coeffFam, gradCoeff, FeatSys.coeff_readout, coeff_a, pderiv_X, Pi.single_apply]

/-- The rank condition of Proposition `app-m-prop:main` for the inputs. -/
theorem complete {N : ℕ} (hN : 1 ≤ N) : (inputSys n).Complete N := by
  classical
  refine ⟨0, ?_⟩
  have hmem : ∀ (c : Fin n → ℝ) (hc : ∀ k, c k ≠ 0),
      (Sum.elim Empty.elim c : Empty ⊕ Fin n → ℝ) ∈
        lieEval (coeffFam N (inputSys n).readout) 0 := by
    intro c hc
    have := (LieSpan.gen (B := coeffFam N (inputSys n).readout)
      (Inputs.const c hc, ⟨0, hN⟩)).mem_lieEval 0
    rw [coeffFam_readout] at this
    simpa [Inputs.const] using this
  have htop : lieEval (coeffFam N (inputSys n).readout) 0 = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Empty ⊕ Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with e | j
    · exact e.elim
    · have h1 := hmem (fun _ => 1) fun _ => one_ne_zero
      have h2 := hmem (fun k => if k = j then 2 else 1) fun k => by split_ifs <;> norm_num
      have := Submodule.sub_mem _ h2 h1
      rw [SetLike.mem_coe]
      convert this using 1
      funext i
      rcases i with e | k
      · exact e.elim
      · by_cases hk : k = j
        · subst hk; simp; norm_num
        · simp [hk]
  unfold lieDim
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
  simp

/-- **The constant parts of the inputs cover an open set** (Lemma `app-m-lem:forms`, first
layer of case (M)): at a parameter `θ₀ = (w, o)` of the network `o · ⟨w, x⟩^r` with `w ≠ 0` and
`⟨w, x_0⟩ = 0` for an input `x`. -/
theorem cov {r : ℕ} {θ₀ : (Empty ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ} {x : Inputs n}
    (hu : ∑ k, θ₀ (Sum.inl (Sum.inr (0, k))) * (x.1 k).coeff 0 = 0)
    (hw : (fun k => θ₀ (Sum.inl (Sum.inr (0, k)))) ≠ 0) : (inputSys n).Cov r θ₀ := by
  set w : Fin n → ℝ := fun k => θ₀ (Sum.inl (Sum.inr (0, k)))
  set a₀ : Fin n → ℝ := fun k => (x.1 k).coeff 0
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hw
  have ha₀ : a₀ ≠ 0 := fun h0 => x.2 k₀ (congrFun h0 k₀)
  obtain ⟨F, hFc, hFa₀, hF⟩ := exists_orth_rotation hw ha₀ hu
  let Θ : (Fin n → ℝ) → (Empty ⊕ Fin 1 × Fin n) ⊕ Fin 1 → ℝ := fun a =>
    Sum.elim (Sum.elim (θ₀ ∘ Sum.inl ∘ Sum.inl) fun q => F a q.2) (θ₀ ∘ Sum.inr)
  have hΘ : ContinuousAt Θ a₀ := by
    refine continuousAt_pi.2 fun j => ?_
    rcases j with (e | q) | j
    · exact e.elim
    · exact (continuous_apply q.2).continuousAt.comp hFc
    · exact continuousAt_const
  have hΘa₀ : Θ a₀ = θ₀ := by
    funext j
    rcases j with (e | q) | j
    · exact e.elim
    · obtain ⟨i, k⟩ := q
      change F a₀ k = θ₀ (Sum.inl (Sum.inr (i, k)))
      rw [hFa₀, Fin.fin_one_eq_zero i]
    · rfl
  intro U hU
  have hU' : Θ ⁻¹' U ∈ 𝓝 a₀ := hΘ.preimage_mem_nhds (by rw [hΘa₀]; exact hU)
  have hopen : {a : Fin n → ℝ | ∀ k, a k ≠ 0} ∈ 𝓝 a₀ := by
    have : IsOpen {a : Fin n → ℝ | ∀ k, a k ≠ 0} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_ne_fun (continuous_apply k) continuous_const
    exact this.mem_nhds fun k => x.2 k
  refine ⟨a₀, mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [hU', hopen, hF] with a haU ha ⟨horth, hlen⟩
  refine ⟨Inputs.const a ha, Θ a, haU, fun b => ?_, ?_, ?_⟩
  · rcases b with ν | t
    · rcases ν with e | e <;> exact isEmptyElim e
    · rw [FeatSys.readoutBal_inr, map_sub, map_sub, eval_rename, eval_rename,
        FeatSys.layer_rho (𝔞 := inputSys n) r 1 t]
      have h1 : ∀ i : Fin 1, ∑ k, (Θ a ∘ Sum.inl) (Sum.inr (i, k)) ^ 2 =
          ∑ k, (θ₀ ∘ Sum.inl) (Sum.inr (i, k)) ^ 2 := by
        intro i
        rw [Fin.fin_one_eq_zero i]
        change ∑ k, F a k ^ 2 = ∑ k, w k ^ 2
        simpa only [sq] using hlen
      simp only [map_mul, map_sum, map_pow, eval_X, eval_C]
      rw [h1 t]
      rfl
  · change eval (Sum.elim (θ₀ ∘ Sum.inl ∘ Sum.inl) fun q => F a q.2)
      (((inputSys n).pre 1 (Inputs.const a ha) 0).coeff 0) = 0
    rw [FeatSys.eval_coeff_pre]
    have e : ∀ k, eval (θ₀ ∘ Sum.inl ∘ Sum.inl)
        (((inputSys n).a (Inputs.const a ha) k).coeff 0) = a k := fun k => by
      rw [coeff_a]; simp [Inputs.const]
    simp only [e]
    exact horth
  · rw [A0_eq]
    funext k
    simp [Inputs.const]

end inputSys

end Unified

end ConservationLaws
