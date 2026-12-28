import AnnalsGibbs.ClaudeTBAThm71

/-!
Supplements to Section 7.

(7.4): for Δ < 1 the kernel a(n, φ; ·) of (7.2) as a function of the angle θ = φ + nπα mod 2π, and its
transform, including the value zero at θ = 0.

The series (7.14) and the rates in the proof of Theorem 7.1.  For Δ ≥ 1: the mass of
M_ij = δ_ij δ_0 + B_ij, the decay of R_j, and the sums over j of ‖M_ij * R_j‖_∞ and ‖M_ij * ρ_j‖₁.
For Δ < 1: the decay of R_j, its sum over the rows between two interchanges, and the size of
y_j = h_j + z u_j at an interchange.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA

/-! ### The transform of a(n, φ; ·) for Δ < 1 -/

namespace Raw

/-- (7.4): let φ ∈ πℤ and let θ ∈ [0, 2π) be congruent to φ + nπα modulo 2π.  The kernel (7.2) is
sin θ/(2π(cosh x - cos θ)) for θ ≠ 0 and zero, also at x = 0, for θ = 0.  It is integrable, and its
transform is S_{1-θ/π} for 0 < θ < 2π and zero for θ = 0. -/
theorem rawA_angle {α φ θ : ℝ} {n m l : ℤ} (hφ : φ = m * π) (hθ : φ + n * (π * α) = θ + 2 * π * l)
    (h0 : 0 ≤ θ) (h1 : θ < 2 * π) :
    (∀ x : ℝ, rawA phiH (π * α) n φ x =
      ((if θ = 0 then 0 else Real.sin θ / (2 * π * (Real.cosh x - Real.cos θ)) : ℝ) : ℂ)) ∧
    Integrable (fun x : ℝ => rawA phiH (π * α) n φ x) ∧
    ∀ k : ℝ, ∫ x : ℝ, Complex.exp (k * x * Complex.I) * rawA phiH (π * α) n φ x =
      ((if θ = 0 then 0 else Plane.Sh (1 - θ / π) k : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h2 : 0 ≤ θ / π := by positivity
  have h3 : θ / π < 2 := by rw [div_lt_iff₀ hπ]; exact h1
  have e0 : π * (1 - θ / π) = π - θ := by field_simp
  have e1 : ∀ x : ℝ, rawA phiH (π * α) n φ x = (Plane.KK (1 - θ / π) x : ℂ) := fun x => by
    have h := Plane.aLog_eq_aK α n m x
    rw [← hφ] at h
    rw [← Plane.aK_eq (α := α) (φ := φ) (n := n) (m := l) (y := 1 - θ / π) (by rw [hθ, sub_sub_cancel,
      mul_div_cancel₀ _ hπ.ne']) x]
    exact h
  refine ⟨fun x => ?_, ?_, fun k => ?_⟩
  · rw [e1]
    congr 1
    split_ifs with h
    · rw [h, zero_div, sub_zero, Plane.KK_one]
    · unfold Plane.KK
      rw [e0, Real.sin_pi_sub, Real.cos_pi_sub, sub_eq_add_neg]
  · simp only [e1]
    exact (Plane.ci_KK (abs_le.2 ⟨by linarith, by linarith⟩)).int.ofReal
  · simp only [e1]
    split_ifs with h
    · rw [h, zero_div, sub_zero, Complex.ofReal_zero]
      exact Plane.ft_KK_one k
    · have h4 : 0 < θ / π := div_pos (lt_of_le_of_ne h0 (Ne.symm h)) hπ
      exact Plane.ft_KK (abs_lt.2 ⟨by linarith, by linarith⟩) k

end Raw

/-! ### The series (7.14) for Δ ≥ 1 -/

namespace Axis

section Statement
variable {X : Type*} [AddCommGroup X] [MeasurableSpace X]

/-- M_ij = σ_i δ_ij δ_0 + B_ij for Δ ≥ 1, where σ_i = 1 and B_ij ≥ 0, as a measure on X. -/
def Mij (μ : Measure X) (B : ℕ → ℕ → X → ℝ) (i j : ℕ) : Measure X :=
  (if i = j then Measure.dirac 0 else 0) + μ.withDensity fun x => ENNReal.ofReal (B i j x)

/-- (M_ij * f)(x) = ∫ f(x - y) dM_ij(y). -/
def Mconv (μ : Measure X) (B : ℕ → ℕ → X → ℝ) (i j : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ y, f (x - y) ∂(Mij μ B i j)

/-- The series (7.14) for Δ ≥ 1 with their norms, for the solution (l, T) of (4.2) and (4.3), ρ = T - H,
ℓ_j = log((T_j - ρ_j)/ρ_j) and R_j = log(1 + e^{-ℓ_j}).  Row j of the paper is the term j - 1 of the
sums. -/
structure RowNorms (μ : Measure X) (a : ℕ → X → ℝ) (B : ℕ → ℕ → X → ℝ) (g b z : ℝ) (l T : ℕ → X → ℝ) :
    Prop where
  /-- M_ij is positive with mass 2 min(i,j), which is its total variation norm -/
  mass : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (∀ x, 0 ≤ B i j x) ∧ Mij μ B i j univ = 2 * (min i j : ℕ)
  /-- y_i = 4πb g a_i + Σ_j M_ij * R_j with y_i = log(1 + e^{l_i}) + z i, at every point -/
  potential : ∀ i : ℕ, 1 ≤ i → ∀ x,
    HasSum (fun j => Mconv μ B i (j+1) (Rl (ell T (rho l T)) (j+1)) x)
      (Real.log (1 + Real.exp (l i x)) + z * i - 4 * π * b * g * a i x)
  /-- H_i = a_i - Σ_j M_ij * ρ_j, at every point -/
  density : ∀ i : ℕ, 1 ≤ i → ∀ x,
    HasSum (fun j => Mconv μ B i (j+1) (rho l T (j+1)) x) (a i x - holes l T i x)
  /-- ‖R_j‖_∞ = O((j+1)⁻²) and Σ_j ‖M_ij * R_j‖_∞ = O(1 + log(1+i)) -/
  potential_norm : ∃ C : ℝ,
    (∀ j : ℕ, 1 ≤ j → eLpNorm (Rl (ell T (rho l T)) j) ∞ μ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2)) ∧
    ∀ i : ℕ, 1 ≤ i → ∑' j : ℕ, eLpNorm (Mconv μ B i (j+1) (Rl (ell T (rho l T)) (j+1))) ∞ μ ≤
      ENNReal.ofReal (C * (1 + Real.log (1 + i)))
  /-- Σ_j ‖M_ij * ρ_j‖₁ ≤ 1 for all i -/
  density_norm : ∀ i : ℕ, 1 ≤ i → ∑' j : ℕ, eLpNorm (Mconv μ B i (j+1) (rho l T (j+1))) 1 μ ≤ 1

/-- Only the rows i, j ≥ 1 of the kernels enter. -/
theorem RowNorms.congr {μ : Measure X} {a a' : ℕ → X → ℝ} {B B' : ℕ → ℕ → X → ℝ} {g b z : ℝ}
    {l T : ℕ → X → ℝ} (h : RowNorms μ a B g b z l T) (ha : ∀ i, 1 ≤ i → a i = a' i)
    (hB : ∀ i, 1 ≤ i → ∀ j, 1 ≤ j → B i j = B' i j) : RowNorms μ a' B' g b z l T := by
  have e : ∀ i, 1 ≤ i → ∀ j, 1 ≤ j → Mij μ B i j = Mij μ B' i j := fun i hi j hj => by
    unfold Mij; rw [hB i hi j hj]
  have e' : ∀ i, 1 ≤ i → ∀ j f, Mconv μ B i (j+1) f = Mconv μ B' i (j+1) f := fun i hi j f => by
    funext x; unfold Mconv; rw [e i hi (j+1) (Nat.succ_le_succ (Nat.zero_le _))]
  obtain ⟨h1, h2, h3, ⟨C, h4, h5⟩, h6⟩ := h
  refine ⟨fun i j hi hj => ?_, fun i hi x => ?_, fun i hi x => ?_, ⟨C, h4, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [← hB i hi j hj, ← e i hi j hj]; exact h1 i j hi hj
  · simp only [← e' i hi, ← ha i hi]; exact h2 i hi x
  · simp only [← e' i hi, ← ha i hi]; exact h3 i hi x
  · simp only [← e' i hi]; exact h5 i hi
  · simp only [← e' i hi]; exact h6 i hi

end Statement

/-! #### The weighted sum -/

/-- Σ_n min(i, n+1)/((n+1)(n+3)) ≤ 1 + log(1+i). -/
theorem sum_min_wt (i m : ℕ) :
    ∑ n ∈ Finset.range m, ((min i (n+1) : ℕ) : ℝ) * wt n ≤ 1 + Real.log (1 + i) := by
  have h1 : ∀ i : ℕ, ∑ n ∈ Finset.range i, ((n:ℝ)+1) * wt n ≤ Real.log (1 + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have p1 : (0:ℝ) < 1 + i := by positivity
      have p2 : (0:ℝ) < 2 + i := by positivity
      have a1 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < (2 + i) / (1 + i) by positivity)
      rw [Real.log_div p2.ne' p1.ne', inv_div] at a1
      have a2 : ((i:ℝ)+1) * wt i ≤ 1 - (1 + i) / (2 + i) := by
        unfold wt
        rw [show 1 - (1 + (i:ℝ)) / (2 + i) = 1 / (2 + i) by field_simp; ring,
          show ((i:ℝ)+1) * (1 / (((i:ℝ)+1) * ((i:ℝ)+3))) = 1 / ((i:ℝ)+3) by field_simp]
        exact one_div_le_one_div_of_le p2 (by linarith)
      push_cast
      rw [show 1 + ((i:ℝ) + 1) = 2 + i by ring]
      linarith
  have h2 : ∀ k : ℕ, ∑ n ∈ Finset.range k, (i:ℝ) * wt (i+n) ≤
      i / 2 * (1 / ((i:ℝ)+1) + 1 / ((i:ℝ)+2)) -
        i / 2 * (1 / ((i:ℝ)+k+1) + 1 / ((i:ℝ)+k+2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have a1 : (i:ℝ) * wt (i+k) = i / 2 * (1 / ((i:ℝ)+k+1) + 1 / ((i:ℝ)+k+2)) -
          i / 2 * (1 / ((i:ℝ)+(k+1:ℕ)+1) + 1 / ((i:ℝ)+(k+1:ℕ)+2)) := by
        unfold wt
        push_cast
        have q1 : (i:ℝ) + k + 1 ≠ 0 := by positivity
        have q2 : (i:ℝ) + k + 2 ≠ 0 := by positivity
        have q3 : (i:ℝ) + k + 3 ≠ 0 := by positivity
        rw [show (i:ℝ) + (k + 1) + 1 = i + k + 2 by ring, show (i:ℝ) + (k + 1) + 2 = i + k + 3 by ring]
        field_simp
        ring
      rw [a1]; linarith
  have h3 : (i:ℝ) / 2 * (1 / ((i:ℝ)+1) + 1 / ((i:ℝ)+2)) ≤ 1 := by
    have b1 : (i:ℝ) * (1 / ((i:ℝ)+1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    have b2 : (i:ℝ) * (1 / ((i:ℝ)+2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    nlinarith
  have h4 : ∀ k : ℕ, 0 ≤ (i:ℝ) / 2 * (1 / ((i:ℝ)+k+1) + 1 / ((i:ℝ)+k+2)) := fun k => by positivity
  calc ∑ n ∈ Finset.range m, ((min i (n+1) : ℕ) : ℝ) * wt n
      ≤ ∑ n ∈ Finset.range (i + m), ((min i (n+1) : ℕ) : ℝ) * wt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left m i))
          fun n _ _ => mul_nonneg (Nat.cast_nonneg _) (wt_nonneg n)
    _ = ∑ n ∈ Finset.range i, ((min i (n+1) : ℕ) : ℝ) * wt n +
        ∑ n ∈ Finset.range m, ((min i (i+n+1) : ℕ) : ℝ) * wt (i+n) := Finset.sum_range_add _ _ _
    _ ≤ ∑ n ∈ Finset.range i, ((n:ℝ)+1) * wt n + ∑ n ∈ Finset.range m, (i:ℝ) * wt (i+n) := by
        refine add_le_add (Finset.sum_le_sum fun n _ => ?_) (Finset.sum_le_sum fun n _ => ?_)
        · refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg n)
          exact_mod_cast min_le_right _ _
        · refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg _)
          exact_mod_cast min_le_left _ _
    _ ≤ 1 + Real.log (1 + i) := by linarith [h1 i, h2 m, h4 m]

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-! #### Convolution with a finite measure -/

theorem conv_meas (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) :
    StronglyMeasurable fun x => ∫ y, f (x - y) ∂ν :=
  (hf.comp measurable_sub).stronglyMeasurable.integral_prod_right'

/-- ‖ν * f‖_∞ ≤ ν(X) sup |f|. -/
theorem conv_norm_sup (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    eLpNorm (fun x => ∫ y, f (x - y) ∂ν) ∞ μ ≤ ν univ * ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top (conv_meas ν hf).aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound (C := ν.real univ * C) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => hC _)
  · rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]

/-- ‖ν * f‖₁ ≤ ν(X) ‖f‖₁. -/
theorem conv_norm_one (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f) :
    eLpNorm (fun x => ∫ y, f (x - y) ∂ν) 1 μ ≤ ν univ * eLpNorm f 1 μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm (conv_meas ν hf).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  calc ∫⁻ x, ‖∫ y, f (x - y) ∂ν‖ₑ ∂μ ≤ ∫⁻ x, ∫⁻ y, ‖f (x - y)‖ₑ ∂ν ∂μ :=
        lintegral_mono fun x => eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, ∫⁻ x, ‖f (x - y)‖ₑ ∂μ ∂ν :=
        lintegral_lintegral_swap (hf.comp measurable_sub).eNorm.aemeasurable
    _ = ∫⁻ _ : X, ∫⁻ x, ‖f x‖ₑ ∂μ ∂ν := by
        refine lintegral_congr fun y => ?_
        exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) y
    _ = ν univ * ∫⁻ x, ‖f x‖ₑ ∂μ := by rw [lintegral_const, mul_comm]

/-! #### The measures M_ij -/

variable (M : Model X μ)

/-- ‖M_ij‖ = 2 min(i,j). -/
theorem Mij_univ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Mij μ (Bk M) i j univ = 2 * (min i j : ℕ) := by
  have hk := ker_Bk M i j
  have h1 : ∫⁻ x, ENNReal.ofReal (Bk M i j x) ∂μ =
      ENNReal.ofReal (2 * (min i j : ℕ) - if i = j then 1 else 0) := by
    rw [← mass_Bk M hi hj, ofReal_integral_eq_lintegral_ofReal hk.int (Eventually.of_forall hk.nonneg)]
  have h2 : (1:ℝ) ≤ (min i j : ℕ) := by exact_mod_cast le_min hi hj
  have h3 : (if i = j then Measure.dirac (0:X) else 0) univ = ENNReal.ofReal (if i = j then 1 else 0) := by
    split_ifs <;> simp
  have h4 : (0:ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
  have h5 : (if i = j then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  unfold Mij
  rw [add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1, h3,
    ← ENNReal.ofReal_add h4 (by linarith), add_sub_cancel, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

theorem Mij_finite {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : IsFiniteMeasure (Mij μ (Bk M) i j) :=
  ⟨by rw [Mij_univ M hi hj]; exact ENNReal.mul_lt_top (by simp) (ENNReal.natCast_lt_top _)⟩

/-- M_ij * f = δ_ij f + B_ij * f. -/
theorem Mconv_eq {i j : ℕ} {f : X → ℝ} (hf : Measurable f) (hf' : LX μ f) (x : X) :
    Mconv μ (Bk M) i j f x = (if i = j then f x else 0) + conv μ (Bk M i j) f x := by
  have hk := ker_Bk M i j
  have hs : StronglyMeasurable fun y => f (x - y) := (hf.comp (measurable_const.sub measurable_id)).stronglyMeasurable
  have hB : Measurable fun y => ENNReal.ofReal (Bk M i j y) := hk.cont.measurable.ennreal_ofReal
  have hlt : ∀ᵐ y ∂μ, ENNReal.ofReal (Bk M i j y) < ∞ := Eventually.of_forall fun y => ENNReal.ofReal_lt_top
  have hr : ∀ y, (ENNReal.ofReal (Bk M i j y)).toReal = Bk M i j y := fun y =>
    ENNReal.toReal_ofReal (hk.nonneg y)
  have i1 : Integrable (fun y => Bk M i j y * f (x - y)) μ := by
    have h := (hf'.int hk x).comp_sub_left x
    simpa only [sub_sub_cancel] using h
  have i2 : Integrable (fun y => f (x - y)) (μ.withDensity fun y => ENNReal.ofReal (Bk M i j y)) := by
    rw [integrable_withDensity_iff_integrable_smul' hB hlt]
    simpa only [hr, smul_eq_mul] using i1
  have i3 : Integrable (fun y => f (x - y)) (if i = j then Measure.dirac (0:X) else 0) := by
    split_ifs
    · exact integrable_dirac' hs (by simp)
    · exact integrable_zero_measure
  unfold Mconv Mij
  rw [integral_add_measure i3 i2, integral_withDensity_eq_integral_toReal_smul hB hlt]
  congr 1
  · split_ifs
    · rw [integral_dirac' _ _ hs, sub_zero]
    · exact integral_zero_measure _
  · simp only [hr, smul_eq_mul]; rfl

section Equilibrium
variable {z b : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
  (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T)
include hl hT

theorem rho_meas {j : ℕ} (hj : 1 ≤ j) : Measurable (rho l T j) := by
  have e : rho l T j = fun x => (1 + Real.exp (l j x))⁻¹ * T j x := funext (rho_eq M hl hT j)
  rw [e]
  exact ((measurable_const.add (hl.meas j hj).exp).inv).mul (hT.meas j hj)

theorem R_eq {j : ℕ} (hj : 1 ≤ j) : Rl (ell T (rho l T)) j = fun x => soft (-l j x) :=
  funext fun x => by unfold Rl soft; rw [ell_eq M hl hT hj]

theorem R_meas {j : ℕ} (hj : 1 ≤ j) : Measurable (Rl (ell T (rho l T)) j) := by
  rw [R_eq M hl hT hj]
  exact continuous_soft.measurable.comp (hl.meas j hj).neg

/-- (4.7) at equilibrium: Σ_j j ∫ρ_j ≤ 1/2. -/
theorem mass_rho : Summable (fun j : ℕ => ((j:ℝ)+1) * ∫ x, rho l T (j+1) x ∂μ) ∧
    ∑' j : ℕ, ((j:ℝ)+1) * ∫ x, rho l T (j+1) x ∂μ ≤ 1/2 := by
  obtain ⟨H', T', C', he⟩ := M.exists_comp (equilibrium_competitor M hl hT)
  obtain ⟨c, hc0, _, hc⟩ := C'.exists_limit
  have h := C'.hasSum_mass hc
  have e : (fun j : ℕ => ((j:ℝ)+1) * ∫ x, (T' (j+1) x - H' (j+1) x) ∂μ) =
      fun j : ℕ => ((j:ℝ)+1) * ∫ x, rho l T (j+1) x ∂μ := by
    funext j
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(he j).1, (he j).2] with x h1 h2
    unfold rho
    rw [h1, h2]
  rw [e] at h
  exact ⟨h.summable, by rw [h.tsum_eq]; linarith⟩

/-- (7.14) for Δ ≥ 1 at every point: y_i = 4πb g a_i + Σ_j M_ij * R_j with y_i = h_i + z i, and
H_i = a_i - Σ_j M_ij * ρ_j. -/
theorem rows_M (hz : z ≤ 0) {i : ℕ} (hi : 1 ≤ i) (x : X) :
    HasSum (fun j => Mconv μ (Bk M) i (j+1) (Rl (ell T (rho l T)) (j+1)) x)
      (Real.log (1 + Real.exp (l i x)) + z * i - 4 * π * b * M.g * M.a i x) ∧
    HasSum (fun j => Mconv μ (Bk M) i (j+1) (rho l T (j+1)) x) (M.a i x - holes l T i x) := by
  have D := coupled M hl hT hz
  obtain ⟨E, _, hE1, hE2⟩ := (class_of_solution M hl).R
  have diag : ∀ f : ℕ → X → ℝ, HasSum (fun j => if i = j + 1 then f (j+1) x else 0) (f i x) := by
    intro f
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have e : (fun j => if n + 1 = j + 1 then f (j+1) x else 0) = fun j => if j = n then f (n+1) x else 0 := by
      funext j
      by_cases h : j = n
      · rw [h, ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
    rw [e]
    exact hasSum_ite_eq n _
  constructor
  · have h1 := (diag (Rl (ell T (rho l T)))).add (D.potential i hi x)
    have e1 : ∀ j, (if i = j + 1 then Rl (ell T (rho l T)) (j+1) x else 0) +
        conv μ (Bk M i (j+1)) (Rl (ell T (rho l T)) (j+1)) x =
          Mconv μ (Bk M) i (j+1) (Rl (ell T (rho l T)) (j+1)) x := fun j => by
      have hj : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      refine (Mconv_eq M (R_meas M hl hT hj) ?_ x).symm
      rw [R_eq M hl hT hj]
      exact LX.of_ae (hE1 _ hj) (hE2 j)
    simp only [e1] at h1
    have e2 : Real.log (1 + Real.exp (l i x)) + z * i - 4 * π * b * M.g * M.a i x =
        Rl (ell T (rho l T)) i x + (ell T (rho l T) i x - (4 * π * b * M.g * M.a i x - z * i)) := by
      rw [congrFun (R_eq M hl hT hi) x, ell_eq M hl hT hi, ← soft_sub]
      unfold soft; ring
    rw [e2]
    exact h1
  · have h1 := (diag (rho l T)).add (D.density i hi x)
    have e1 : ∀ j, (if i = j + 1 then rho l T (j+1) x else 0) + conv μ (Bk M i (j+1)) (rho l T (j+1)) x =
          Mconv μ (Bk M) i (j+1) (rho l T (j+1)) x := fun j => by
      have hj : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      exact (Mconv_eq M (rho_meas M hl hT hj) (LX.of_int (rho_int M hl hT hj)) x).symm
    simp only [e1] at h1
    have e2 : M.a i x - holes l T i x = rho l T i x + (M.a i x - T i x) := by unfold rho; ring
    rw [e2]
    exact h1

/-- (7.14) with the norms of its series, on the rapidity spaces of Section 4.1. -/
theorem row_norms (hz : z ≤ 0) : RowNorms μ M.a (Bk M) M.g b z l T := by
  obtain ⟨D, hD⟩ := hl.bdd
  have hE : 0 < Real.exp D := Real.exp_pos D
  have hR : ∀ n x, |Rl (ell T (rho l T)) (n+1) x| ≤ Real.exp D * wt n := fun n x => by
    rw [R_eq M hl hT (Nat.succ_le_succ (Nat.zero_le n))]
    exact R_bound (hD (n+1) (Nat.succ_le_succ (Nat.zero_le n)) x)
  refine ⟨fun i j hi hj => ⟨(ker_Bk M i j).nonneg, Mij_univ M hi hj⟩,
    fun i hi x => (rows_M M hl hT hz hi x).1, fun i hi x => (rows_M M hl hT hz hi x).2,
    ⟨2 * Real.exp D, fun j hj => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [eLpNorm_exponent_top (R_meas M hl hT hj).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => (hR n x).trans ?_)
    unfold wt
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((n:ℝ) + 1 + 1)^2 ≤ 2 * (((n:ℝ) + 1) * ((n:ℝ) + 3)) := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    nlinarith
  · refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
    have h1 : ∀ j, eLpNorm (Mconv μ (Bk M) i (j+1) (Rl (ell T (rho l T)) (j+1))) ∞ μ ≤
        ENNReal.ofReal (maj (Real.exp D) i j) := fun j => by
      have := Mij_finite M hi (Nat.succ_le_succ (Nat.zero_le j))
      refine (conv_norm_sup (Mij μ (Bk M) i (j+1)) (R_meas M hl hT (Nat.succ_le_succ (Nat.zero_le j)))
        (hR j)).trans (le_of_eq ?_)
      have e : ENNReal.ofReal (maj (Real.exp D) i j) =
          2 * (min i (j+1) : ℕ) * ENNReal.ofReal (Real.exp D * wt j) := by
        unfold maj
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
      rw [Mij_univ M hi (Nat.succ_le_succ (Nat.zero_le j)), e]
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => maj_nonneg hE.le i j]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_le_mul_of_nonneg_left (sum_min_wt i m) (show 0 ≤ 2 * Real.exp D by positivity)
    refine le_trans (le_of_eq ?_) h2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold maj; ring
  · obtain ⟨hs, hle⟩ := mass_rho M hl hT
    have h0 : ∀ j, 0 ≤ ∫ x, rho l T (j+1) x ∂μ := fun j => integral_nonneg fun x =>
      (rho_pos M hl hT (Nat.succ_le_succ (Nat.zero_le j)) x).1.le
    refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
    have h1 : ∀ j, eLpNorm (Mconv μ (Bk M) i (j+1) (rho l T (j+1))) 1 μ ≤
        ENNReal.ofReal (2 * (((j:ℝ)+1) * ∫ x, rho l T (j+1) x ∂μ)) := fun j => by
      have hj : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have := Mij_finite M hi hj
      refine (conv_norm_one (Mij μ (Bk M) i (j+1)) (rho_meas M hl hT hj)).trans ?_
      have e : eLpNorm (rho l T (j+1)) 1 μ = ENNReal.ofReal (∫ x, rho l T (j+1) x ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (rho_meas M hl hT hj).aestronglyMeasurable,
          ofReal_integral_eq_lintegral_ofReal (rho_int M hl hT hj)
            (Eventually.of_forall fun x => (rho_pos M hl hT hj x).1.le)]
        exact lintegral_congr fun x => Real.eNorm_of_nonneg (rho_pos M hl hT hj x).1.le
      rw [Mij_univ M hi hj, e, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ENNReal.ofReal_ofNat]
      gcongr
      rw [show (j:ℝ) + 1 = ((j+1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      exact_mod_cast min_le_right _ _
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg zero_le_two (mul_nonneg (by positivity) (h0 j)),
      ← Finset.mul_sum, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hs.sum_le_tsum (Finset.range m) fun j _ => mul_nonneg (by positivity) (h0 j)
    linarith

end Equilibrium

end Axis

open Raw Axis

/-- (7.14) for Δ = 1, with the norms stated in the proof of Theorem 7.1: ‖M_ij‖ = 2 min(i,j),
‖R_j‖_∞ = O((j+1)⁻²), Σ_j ‖M_ij * R_j‖_∞ = O(1 + log(1+i)) and Σ_j ‖M_ij * ρ_j‖₁ = O(1). -/
theorem row_norms_isotropic {a : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ → ℝ}
    (ha : ∀ i : ℕ, 1 ≤ i → ∀ x, (a i x : ℂ) = rawA phiR 1 i 0 x)
    (hB : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ x, (B i j x : ℂ) = rawB phiR 1 i j 0 0 x)
    {b z : ℝ} (hz : z ≤ 0) {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) :
    RowNorms volume a B 1 b z l T := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  refine (row_norms lineModel hl hT hz).congr (fun i hi => funext fun x => ?_)
    fun i hi j hj => funext fun x => ?_
  · have h1 := ha i hi x
    rw [rawA_line] at h1
    exact (Complex.ofReal_injective h1).symm
  · have h1 := hB i j hi hj x
    rw [rawB_line hi hj] at h1
    exact (Complex.ofReal_injective h1).symm

/-- (7.14) for Δ > 1 on the circle, with the same norms as for Δ = 1. -/
theorem row_norms_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {a : ℕ → Circ → ℝ} {B : ℕ → ℕ → Circ → ℝ}
    (ha : ∀ i : ℕ, 1 ≤ i → ∀ x : ℝ, (a i (x : Circ) : ℂ) = rawA phiT (Real.arcosh Δ) i 0 x)
    (hB : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ x : ℝ,
      (B i j (x : Circ) : ℂ) = rawB phiT (Real.arcosh Δ) i j 0 0 x)
    {b z : ℝ} (hz : z ≤ 0) {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    RowNorms volume a B (Real.sinh (Real.arcosh Δ)) b z l T := by
  refine (row_norms (circleModel Δ hΔ) hl hT hz).congr (fun i hi => funext fun y => ?_)
    fun i hi j hj => funext fun y => ?_
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h1 := ha i hi x
    rw [rawA_circle (Real.arcosh_pos hΔ)] at h1
    exact (Complex.ofReal_injective h1).symm
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    have h1 := hB i j hi hj x
    rw [rawB_circle hΔ hi hj] at h1
    exact (Complex.ofReal_injective h1).symm

/-! ### Rates for Δ < 1 -/

namespace Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-- R_j ≤ e^D log(1 + v²/(u(u+2v))) in an ordinary row, D = 4π sin(πα)|b| C_α ≥ sup_j ‖l_j - l_j⁰‖_∞. -/
theorem RU_log (hL : IsLen α N) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) (x : ℝ) :
    RU N α b z j x ≤ Real.exp (4 * π * Real.sin (π * α) * |b| * bdC α) *
      Real.log (1 + rat (row α j).u (row α j).v) := by
  have h3 := lE_bd hL.pos hL.le_half b z j x
  have e0 : lP0 α z j = (row α j).refL z := ite_eq_right (hL.d_pos j h1 h2).ne'
  have h4 := exp_neg_refL z (u_pos α j h1) (v_pos α j)
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * π * Real.sin (π * α) * |b| * bdC α := ⟨_, rfl⟩
  rw [← hD] at h3 ⊢
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h3
  have hr : 0 ≤ rat (row α j).u (row α j).v := by unfold rat; positivity
  have h5 : Real.exp (-lE α b z j x) ≤ Real.exp D * rat (row α j).u (row α j).v := by
    calc Real.exp (-lE α b z j x) ≤ Real.exp (D + -(row α j).refL z) :=
          Real.exp_le_exp.2 (by rw [← e0]; linarith [(abs_le.1 h3).1])
      _ = Real.exp D * Real.exp (-(row α j).refL z) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
  unfold RU ellU soft
  rw [ite_eq_right h2.ne, sub_zero]
  calc Real.log (1 + Real.exp (-lE α b z j x))
      ≤ Real.log (1 + Real.exp D * rat (row α j).u (row α j).v) :=
        Real.log_le_log (by positivity) (by linarith)
    _ ≤ Real.log ((1 + rat (row α j).u (row α j).v) ^ Real.exp D) :=
        Real.log_le_log (by positivity) (one_add_mul_self_le_rpow_one_add (by linarith) (Real.one_le_exp hD0))
    _ = _ := Real.log_rpow (by positivity) _

/-- In rows without interchange v is constant and u grows by v. -/
theorem run_rows (h : α ≤ 1/2) (r : ℕ) : ∀ n : ℕ, (∀ i, r ≤ i → i < r + n → ¬ (row α i).d < (row α i).c) →
    (row α (r+n)).u = (row α r).u + n * (row α r).v ∧ (row α (r+n)).v = (row α r).v := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hr
    obtain ⟨h1, h2⟩ := ih fun i a b => hr i a (by omega)
    have h3 := Step.next_not _ (hr (r+n) (by omega) (by omega))
    rw [← row_succ h] at h3
    rw [← add_assoc, h3]
    exact ⟨by rw [h1, h2]; ring, h2⟩

/-- Σ_{i<n} log(1 + v²/(u_i(u_i+2v))) with u_i = u + i v telescopes. -/
theorem sum_log_run {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.log (1 + v^2 / ((u + i*v) * (u + i*v + 2*v))) =
      Real.log ((u + v) / u) - Real.log ((u + n*v + v) / (u + n*v)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨w, hw⟩ : ∃ w, w = u + n*v := ⟨_, rfl⟩
    have hw0 : 0 < w := by rw [hw]; positivity
    have e : u + ((n+1:ℕ):ℝ)*v = w + v := by rw [hw]; push_cast; ring
    rw [e, ← hw]
    have e1 : 1 + v^2 / (w * (w + 2*v)) = ((w + v) / w) / ((w + v + v) / (w + v)) := by
      field_simp; ring
    rw [e1, Real.log_div (x := (w + v) / w) (y := (w + v + v) / (w + v)) (by positivity) (by positivity)]
    ring

/-- The rates in the proof of Theorem 7.1 for Δ = cos(πα), 0 < α ≤ 1/2, with a constant that depends on
α, b, z only.  In an ordinary row ‖R_j‖_∞ ≤ C log(1 + v²/(u_j(u_j+2v))).  Over the rows of a run the sum
of ‖R_j‖_∞ is at most C(1 + log(1+v)).  At an interchange t one has ‖y_{t+1}‖_∞ ≤ C and
‖y_t‖_∞ ≤ C(1 + log(1+u_t)), where y_j = h_j + z u_j. -/
theorem rates (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) : ∃ C : ℝ,
    (∀ j : ℕ, 1 ≤ j → (j:ℕ∞) < N → eLpNorm (RU N α b z j) ∞ volume ≤ ENNReal.ofReal (C *
      Real.log (1 + ((row α j).v : ℝ)^2 / ((row α j).u * ((row α j).u + 2 * (row α j).v))))) ∧
    (∀ r n : ℕ, 1 ≤ r → ((r + n : ℕ) : ℕ∞) ≤ N → (∀ i, r ≤ i → i + 1 < r + n → ¬ (row α i).sw) →
      ∑ i ∈ Finset.range n, eLpNorm (RU N α b z (r+i)) ∞ volume ≤
        ENNReal.ofReal (C * (1 + Real.log (1 + (row α r).v)))) ∧
    ∀ t : ℕ, 1 ≤ t → (t:ℕ∞) < N → (row α t).sw →
      ‖yE α b z (t+1)‖ ≤ C ∧ ‖yE α b z t‖ ≤ C * (1 + Real.log (1 + (row α t).u)) := by
  have h0 := hL.pos
  have h := hL.le_half
  obtain ⟨D, hD⟩ : ∃ D, D = 4 * π * Real.sin (π * α) * |b| * bdC α := ⟨_, rfl⟩
  have hdev : ∀ j, ‖dev α b z j‖ ≤ D := fun j => by rw [hD]; exact dev_norm h0 h b z j
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hdev 0)
  have hexp := Real.exp_pos D
  have hrat : ∀ u v : ℕ, 0 ≤ rat u v := fun u v => by unfold rat; positivity
  have hlog : ∀ u v : ℕ, 0 ≤ Real.log (1 + rat u v) := fun u v => Real.log_nonneg (by linarith [hrat u v])
  have hR : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) < N → eLpNorm (RU N α b z j) ∞ volume ≤
      ENNReal.ofReal (Real.exp D * Real.log (1 + rat (row α j).u (row α j).v)) := fun j h1 h2 => by
    rw [eLpNorm_exponent_top (continuous_RU N α b z j).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ RU N α b z j x from (soft_pos _).le), hD]
    exact RU_log hL b z h1 h2 x
  refine ⟨2 + 2 * D + Real.exp D, fun j h1 h2 => ?_, fun r n h1 h2 hr => ?_, fun t h1 _ hs => ?_⟩
  · refine (hR j h1 h2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (hlog _ _)
  · have hu : (0:ℝ) < (row α r).u := by exact_mod_cast u_pos α r h1
    have hu1 : (1:ℝ) ≤ (row α r).u := by exact_mod_cast u_pos α r h1
    have hv : (0:ℝ) < (row α r).v := by exact_mod_cast v_pos α r
    have hlt : ∀ i, i < n → ((r + i : ℕ) : ℕ∞) < N := fun i hi =>
      lt_of_lt_of_le (by exact_mod_cast (by omega : r + i < r + n)) h2
    refine (Finset.sum_le_sum fun i hi => hR (r+i) (by omega) (hlt i (Finset.mem_range.1 hi))).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hexp.le (hlog _ _), ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∀ i ∈ Finset.range n, Real.log (1 + rat (row α (r+i)).u (row α (r+i)).v) =
        Real.log (1 + ((row α r).v : ℝ)^2 / (((row α r).u + i * (row α r).v) *
          ((row α r).u + i * (row α r).v + 2 * (row α r).v))) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨q1, q2⟩ := run_rows h r i fun k a b hk => hr k a (by omega)
        ⟨hL.d_pos k (by omega) (by
          have := hlt (k - r) (by omega)
          rwa [show r + (k - r) = k by omega] at this), hk⟩
      rw [q1, q2]
      unfold rat
      push_cast
      rfl
    rw [Finset.sum_congr rfl e, sum_log_run hu hv]
    have a1 : Real.log (((row α r).u + (row α r).v) / (row α r).u) ≤ Real.log (1 + (row α r).v) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hu]; nlinarith
    have a2 : 0 ≤ Real.log (((row α r).u + n * (row α r).v + (row α r).v) /
        ((row α r).u + n * (row α r).v)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity)]; linarith
    have a3 : 0 ≤ Real.log (1 + ((row α r).v : ℝ)) := Real.log_nonneg (by linarith)
    nlinarith
  · have hu' : (row α (t+1)).u = (row α t).v := by rw [row_succ h, Step.next_sw _ hs.2]
    have hv' : (row α (t+1)).v = (row α t).u + (row α t).v := by rw [row_succ h, Step.next_sw _ hs.2]
    have hv : (1:ℝ) ≤ (row α t).v := by exact_mod_cast v_pos α t
    have hu : (1:ℝ) ≤ (row α t).u := by exact_mod_cast u_pos α t h1
    have hlu : 0 ≤ Real.log (1 + (row α t).u) := Real.log_nonneg (by linarith)
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    have e : ∀ j x, yE α b z j x = hE α b z j x - |z| * (row α j).u := fun j x => by
      rw [yE_apply, abs_of_nonpos hz]; ring
    constructor
    · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      rw [Real.norm_eq_abs, e]
      refine (hE_ref α b z (t+1) x).trans ?_
      rw [hu', hv']
      have b1 : Real.log (((row α t).v + ((row α t).u + (row α t).v : ℕ)) /
          ((row α t).u + (row α t).v : ℕ)) ≤ Real.log 2 := by
        refine Real.log_le_log (by push_cast; positivity) ?_
        push_cast; rw [div_le_iff₀ (by positivity)]; linarith
      linarith [hdev (t+1)]
    · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      rw [Real.norm_eq_abs, e]
      refine (hE_ref α b z t x).trans ?_
      have b1 : Real.log (((row α t).u + (row α t).v) / (row α t).v) ≤ Real.log (1 + (row α t).u) := by
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith [hdev t]

end Plane

#print axioms Raw.rawA_angle
#print axioms row_norms_isotropic
#print axioms row_norms_easyAxis
#print axioms Plane.rates
end XXZ.AnnalsGibbs.TBA
end
