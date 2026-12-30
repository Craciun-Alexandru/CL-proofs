/-
Multivariate tools for Theorem `app-s-thm:two` (i) (sections/appendix/c-no-laws.tex), on a real
vector space `E` with linear functionals in place of the vectors `w_k`.

* `DV v F x = F (x + v) - 2 F x + F (x - v)`, iterated as `PV vs F`: the finite-difference version
  of the paper's operator `P = ∏_{j ≠ k} ∂²_{v_j}`. It kills every function which is affine along
  one of the `v ∈ vs` (`PV_eq_zero_of_mem`, `DV_affine`), it only sees the values of `F` on the box
  `NearBox vs x` (`PV_eq_zero_of_box`), and on functions of `φ x` it is the one-dimensional
  operator `Dl` (`PV_comp`).
* `exists_ker_one`, `exists_generic`: linear algebra for non-parallel functionals.
-/
import ConservationLaws.TwoLayer.FiniteDiff

namespace ConservationLaws

namespace TwoLayer

open Polynomial Filter Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The second difference along `v`. -/
def DV (v : E) (F : E → ℝ) : E → ℝ := fun x => F (x + v) - 2 * F x + F (x - v)

/-- Iterated second differences along the vectors `vs`. -/
def PV : List E → (E → ℝ) → E → ℝ
  | [], F => F
  | v :: vs, F => DV v (PV vs F)

theorem PV_add (vs : List E) (F G : E → ℝ) :
    PV vs (fun x => F x + G x) = fun x => PV vs F x + PV vs G x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => funext x; simp only [PV, DV, ih]; ring

theorem PV_sub (vs : List E) (F G : E → ℝ) :
    PV vs (fun x => F x - G x) = fun x => PV vs F x - PV vs G x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => funext x; simp only [PV, DV, ih]; ring

theorem PV_const_mul (vs : List E) (c : ℝ) (F : E → ℝ) :
    PV vs (fun x => c * F x) = fun x => c * PV vs F x := by
  induction vs with
  | nil => rfl
  | cons v vs ih => funext x; simp only [PV, DV, ih]; ring

theorem PV_zero (vs : List E) : PV vs (fun _ => (0 : ℝ)) = fun _ => 0 := by
  have := PV_const_mul vs 0 (fun _ => (0 : ℝ))
  simpa using this

theorem PV_sum {ι : Type*} (s : Finset ι) (vs : List E) (F : ι → E → ℝ) :
    PV vs (fun x => ∑ j ∈ s, F j x) = fun x => ∑ j ∈ s, PV vs (F j) x := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    simp only [PV, DV, ih, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem PV_shift (vs : List E) (F : E → ℝ) (y : E) :
    PV vs (fun x => F (x + y)) = fun x => PV vs F (x + y) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext x
    have e1 : x - v + y = x + y - v := by abel
    have e2 : x + v + y = x + y + v := by abel
    simp only [PV, DV, ih, e1, e2]

theorem PV_shift_sub (vs : List E) (F : E → ℝ) (y : E) :
    PV vs (fun x => F (x - y)) = fun x => PV vs F (x - y) := by
  have := PV_shift vs F (-y)
  simpa [← sub_eq_add_neg] using this

/-- The operators `DV v` and `PV vs` commute. -/
theorem PV_DV (vs : List E) (v : E) (F : E → ℝ) : PV vs (DV v F) = DV v (PV vs F) := by
  have e : DV v F = fun x => (F (x + v) - 2 * F x) + F (x - v) := rfl
  rw [e, PV_add, PV_sub, PV_const_mul, PV_shift, PV_shift_sub]
  rfl

/-- `PV vs F = 0` as soon as one `DV v`, `v ∈ vs`, kills `F`. -/
theorem PV_eq_zero_of_mem {vs : List E} {v : E} (hv : v ∈ vs) {F : E → ℝ}
    (hF : DV v F = fun _ => 0) : PV vs F = fun _ => 0 := by
  induction vs with
  | nil => simp at hv
  | cons w vs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · show DV v (PV vs F) = _
      rw [← PV_DV, hF, PV_zero]
    · show DV w (PV vs F) = _
      rw [ih hv]
      funext x
      simp [DV]

/-- A function of the form `A (φ x) + ψ x · B (φ x)` is killed by `DV w` if `φ w = 0`. -/
theorem DV_affine (φ ψ : E →ₗ[ℝ] ℝ) (A B : ℝ → ℝ) {w : E} (hw : φ w = 0) :
    DV w (fun x => A (φ x) + ψ x * B (φ x)) = fun _ => 0 := by
  funext x
  simp only [DV, map_add, map_sub, hw, add_zero, sub_zero]
  ring

/-- The box `x + ∑ t_i v_i`, `|t_i| ≤ 1`. -/
def NearBox : List E → E → E → Prop
  | [], x, x' => x' = x
  | v :: vs, x, x' => ∃ t : ℝ, |t| ≤ 1 ∧ NearBox vs (x + t • v) x'

/-- `PV vs F x` only depends on the values of `F` on the box around `x`. -/
theorem PV_eq_zero_of_box (vs : List E) (F : E → ℝ) :
    ∀ x, (∀ x', NearBox vs x x' → F x' = 0) → PV vs F x = 0 := by
  induction vs with
  | nil => intro x h; exact h x rfl
  | cons v vs ih =>
    intro x h
    show PV vs F (x + v) - 2 * PV vs F x + PV vs F (x - v) = 0
    rw [ih (x + v) fun x' hx' => h x' ⟨1, by simp, by simpa using hx'⟩,
      ih x fun x' hx' => h x' ⟨0, by simp, by simpa using hx'⟩,
      ih (x - v) fun x' hx' => h x' ⟨-1, by simp, by simpa [← sub_eq_add_neg] using hx'⟩]
    ring

/-- On the box, a linear functional moves by at most `∑ |φ v|`. -/
theorem NearBox.abs_sub_le (φ : E →ₗ[ℝ] ℝ) :
    ∀ (vs : List E) (x x' : E), NearBox vs x x' → |φ x' - φ x| ≤ rad (vs.map φ) := by
  intro vs
  induction vs with
  | nil => intro x x' h; simp [NearBox] at h; simp [h]
  | cons v vs ih =>
    intro x x' ⟨t, ht, hb⟩
    have h1 := ih _ _ hb
    rw [List.map_cons, rad_cons]
    have h2 : |φ (x + t • v) - φ x| ≤ |φ v| := by
      rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) ht
    calc |φ x' - φ x| = |(φ x' - φ (x + t • v)) + (φ (x + t • v) - φ x)| := by ring_nf
      _ ≤ |φ x' - φ (x + t • v)| + |φ (x + t • v) - φ x| := abs_add_le _ _
      _ ≤ |φ v| + rad (vs.map φ) := by linarith

/-- On functions of `φ x + c`, `PV vs` is the one-dimensional operator `Dl` with the steps
`φ v`, `v ∈ vs`. -/
theorem PV_comp (φ : E →ₗ[ℝ] ℝ) (c : ℝ) (f : ℝ → ℝ) :
    ∀ (vs : List E) (x : E), PV vs (fun x => f (φ x + c)) x = Dl (vs.map φ) f (φ x + c) := by
  intro vs
  induction vs with
  | nil => intro x; rfl
  | cons v vs ih =>
    intro x
    show PV vs _ (x + v) - 2 * PV vs _ x + PV vs _ (x - v) = D2 (φ v) (Dl (vs.map φ) f) _
    rw [ih, ih, ih]
    simp only [D2, map_add, map_sub]
    rw [show φ x + φ v + c = φ x + c + φ v by ring, show φ x - φ v + c = φ x + c - φ v by ring]

/-! ### Scaled lists of vectors -/

/-- The vectors `h_i v_i`. -/
def scale (hs : List ℝ) (vs : List E) : List E := List.zipWith (fun h v => h • v) hs vs

theorem rad_scale_le (φ : E →ₗ[ℝ] ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∀ (hs : List ℝ) (vs : List E), (∀ h ∈ hs, |h| ≤ η) →
      rad ((scale hs vs).map φ) ≤ η * rad (vs.map φ) := by
  intro hs
  induction hs with
  | nil => intro vs _; simp [scale]; exact mul_nonneg hη (rad_nonneg _)
  | cons h hs ih =>
    intro vs hh
    cases vs with
    | nil => simp [scale]
    | cons v vs =>
      have e : scale (h :: hs) (v :: vs) = (h • v) :: scale hs vs := rfl
      rw [e, List.map_cons, List.map_cons, rad_cons, rad_cons, map_smul, smul_eq_mul, abs_mul]
      have h1 := hh h List.mem_cons_self
      have h2 := ih vs fun x hx => hh x (List.mem_cons_of_mem h hx)
      have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ v))
      nlinarith

theorem map_scale_of_eq_one (φ : E →ₗ[ℝ] ℝ) :
    ∀ (hs : List ℝ) (vs : List E), hs.length = vs.length → (∀ v ∈ vs, φ v = 1) →
      (scale hs vs).map φ = hs := by
  intro hs
  induction hs with
  | nil => intro vs _ _; rfl
  | cons h hs ih =>
    intro vs hl hv
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have e : scale (h :: hs) (v :: vs) = (h • v) :: scale hs vs := rfl
      rw [e, List.map_cons, map_smul, hv v List.mem_cons_self, smul_eq_mul, mul_one,
        ih vs (by simpa using hl) fun w hw => hv w (List.mem_cons_of_mem v hw)]

/-- Every `v ∈ vs` appears, scaled, in `scale hs vs` (if the lengths agree). -/
theorem exists_mem_scale {hs : List ℝ} {vs : List E} (hl : hs.length = vs.length) {v : E}
    (hv : v ∈ vs) : ∃ h : ℝ, h • v ∈ scale hs vs := by
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hv
  have hp' : p < (scale hs vs).length := by simp [scale, hl, hp]
  refine ⟨hs[p]'(by omega), ?_⟩
  have := List.getElem_mem hp'
  simpa [scale, List.getElem_zipWith] using this

/-! ### Linear algebra of non-parallel functionals -/

theorem exists_eq_one {φ : Module.Dual ℝ E} (hφ : φ ≠ 0) : ∃ e, φ e = 1 := by
  obtain ⟨e, he⟩ : ∃ e, φ e ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext h)
  exact ⟨(φ e)⁻¹ • e, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ he]⟩

/-- If `ψ` is not a multiple of `φ`, some `v` has `φ v = 0` and `ψ v = 1`. -/
theorem exists_ker_one {φ ψ : Module.Dual ℝ E} (h : ∀ s : ℝ, ψ ≠ s • φ) :
    ∃ v, φ v = 0 ∧ ψ v = 1 := by
  by_contra hne
  push Not at hne
  have hker : ∀ v, φ v = 0 → ψ v = 0 := by
    intro v hv
    by_contra hψ
    refine hne ((ψ v)⁻¹ • v) (by rw [map_smul, hv, smul_zero]) ?_
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hψ]
  by_cases hφ : φ = 0
  · exact h 0 (by rw [zero_smul]; exact LinearMap.ext fun v => hker v (by simp [hφ]))
  · obtain ⟨e, he⟩ := exists_eq_one hφ
    refine h (ψ e) (LinearMap.ext fun x => ?_)
    have := hker (x - φ x • e) (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul] at this
    simp only [LinearMap.smul_apply, smul_eq_mul]
    linarith

/-- **A generic point**: if the `φ_j`, `j ≠ k`, are not multiples of `φ_k ≠ 0`, there is a
point on the hyperplane `φ_k x + c_k = z` which lies on no other hyperplane
`φ_j x + c_j = 0`. -/
theorem exists_generic {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → Module.Dual ℝ E)
    (c : ι → ℝ) (k : ι) (hφk : φ k ≠ 0) (hpar : ∀ j, j ≠ k → ∀ s : ℝ, φ j ≠ s • φ k) (z : ℝ) :
    ∃ x, φ k x + c k = z ∧ ∀ j, j ≠ k → φ j x + c j ≠ 0 := by
  obtain ⟨e, he⟩ := exists_eq_one hφk
  let y : ι → E := fun j => if hj : j ≠ k then (exists_ker_one (hpar j hj)).choose else 0
  have hyk : ∀ j, φ k (y j) = 0 := by
    intro j
    by_cases hj : j ≠ k
    · simp only [y, dif_pos hj]; exact (exists_ker_one (hpar j hj)).choose_spec.1
    · simp only [y, dif_neg hj, map_zero]
  have hyj : ∀ j, j ≠ k → φ j (y j) = 1 := by
    intro j hj
    simp only [y, dif_pos hj]; exact (exists_ker_one (hpar j hj)).choose_spec.2
  let ex : ι → ℕ := fun j => (Fintype.equivFin ι j : ℕ) + 1
  have hex : ∀ i j, ex i = ex j → i = j := by
    intro i j h
    have : (Fintype.equivFin ι i : ℕ) = Fintype.equivFin ι j := by simp only [ex] at h; omega
    exact (Fintype.equivFin ι).injective (Fin.ext this)
  let pt : ℝ → E := fun t => (z - c k) • e + ∑ j, t ^ ex j • y j
  let Q : ι → ℝ[X] := fun i =>
    C ((z - c k) * φ i e + c i) + ∑ j, C (φ i (y j)) * X ^ ex j
  have hQ : ∀ i t, φ i (pt t) + c i = (Q i).eval t := by
    intro i t
    simp only [pt, Q, map_add, map_smul, map_sum, smul_eq_mul, eval_add, eval_C,
      eval_finsetSum, eval_mul, eval_pow, eval_X]
    rw [Finset.sum_congr rfl fun j _ => mul_comm (t ^ ex j) (φ i (y j))]
    ring
  have hQne : ∀ i, i ≠ k → Q i ≠ 0 := by
    intro i hi hQ0
    have hc := congrArg (fun p => p.coeff (ex i)) hQ0
    simp only [Q, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [if_neg (by simp [ex]), zero_add, Finset.sum_eq_single i] at hc
    · rw [if_pos rfl, hyj i hi] at hc; exact one_ne_zero hc
    · intro j _ hji
      rw [if_neg fun h => hji (hex i j h).symm]
    · simp
  let bad : Set ℝ := ⋃ i ∈ (Finset.univ.erase k : Finset ι), {t | (Q i).IsRoot t}
  have hbad : bad.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
    exact Polynomial.finite_setOfPred_isRoot (hQne i (Finset.ne_of_mem_erase hi))
  obtain ⟨t, ht⟩ := hbad.exists_notMem
  refine ⟨pt t, ?_, fun j hj => ?_⟩
  · simp only [pt, map_add, map_smul, map_sum, he, hyk, smul_eq_mul, mul_zero,
      Finset.sum_const_zero]
    ring
  · rw [hQ]
    intro h0
    exact ht (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) h0)

end TwoLayer

end ConservationLaws
