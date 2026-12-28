import CLTSummary
import PhysicalPressure
import StringsIX.ThermoCanonical

/-! The sector limit after eq:localclt, thermal/03_gibbs.tex:106.
We separate the magnetic field in the actual boundary Hamiltonian as
in MedianField.free_shift_diagonal and ThermoSector.sector_shift.
Taking logarithms of both probability bounds gives the term -log L / 2
with a bounded remainder at the moving field. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond Product
open Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

private theorem field_shift_ends (b x Δ gL gR φ : ℝ) (periodic : Bool)
    {n : ℕ} (w : Bits n) :
    (NormedSpace.exp (exponent b x Δ gL gR φ periodic n) w w).re =
      (NormedSpace.exp (exponent b 0 Δ gL gR φ periodic n) w w).re *
      Real.exp (x * ((Bethe.numberDown w : ℝ) - n/2)) := by
  have ht : Commute (totalSz n) (exponent b 0 Δ gL gR φ periodic n) := by
    rw [exponent]
    refine (totalSz_cutExponent ..).add_right ?_
    unfold Gibbs.Bond.boundary
    split
    · split
      · exact totalSz_pair _ _ _ (by omega) (by omega)
      exact ((totalSz_Sz n _).smul_right _).add_right ((totalSz_Sz n _).smul_right _)
    exact Commute.zero_right _
  have hc : Commute (exponent b 0 Δ gL gR φ periodic n) (x • centeredNumber n) := by
    rw [centeredNumber, ← totalSz_eq]
    exact ht.symm.neg_right.smul_right x
  rw [add_field, Matrix.exp_add_of_commute _ _ hc, number_diagonal, Matrix.exp_diagonal,
    Matrix.mul_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem sector_shift_ends (b x Δ gL gR φ : ℝ) (periodic : Bool) (n m : ℕ) :
    mass m (exponent b x Δ gL gR φ periodic n) =
    sectorZ m (exponent b 0 Δ gL gR φ periodic n) *
      Real.exp (x * ((m : ℝ) - n/2) -
        Real.log (partition (exponent b x Δ gL gR φ periodic n))) := by
  rw [sector_diagonal, sector_diag, Finset.sum_mul, Real.exp_sub,
    Real.exp_log (partition_pos (exponent_self _ _ _ _ _ _ _ _))]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold atCount diagProb
  split
  · rename_i hw
    rw [state_diagonal_re, field_shift_ends, hw]
    ring
  · simp

private theorem log_mass_error {c C A x P : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 0 < c) (hC : 0 < C)
    (hlo : c / Real.sqrt (n : ℝ) ≤ A * Real.exp (x - P))
    (hhi : A * Real.exp (x - P) ≤ C / Real.sqrt (n : ℝ)) :
    |Real.log A - (P - x) + Real.log n / 2| ≤ |Real.log c| + |Real.log C| := by
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  have hp := div_pos hc hs
  have ha := pos_of_mul_pos_left (hp.trans_le hlo) (Real.exp_pos _).le
  have hl := Real.log_le_log hp hlo
  have hu := Real.log_le_log (hp.trans_le hlo) hhi
  rw [Real.log_div hc.ne' hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  rw [Real.log_div hC.ne' hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp] at hu
  apply abs_le.mpr
  constructor
  · linarith only [hl, neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · linarith only [hu, le_abs_self (Real.log C), abs_nonneg (Real.log c)]

variable {b Δ gL gR φ ν : ℝ} {periodic : Bool} {M : ℕ → ℕ}

/-- The O(1) remainder applies at Z n and M n / n. Replacing either by
its limit before estimating the error would require a convergence rate. -/
theorem sector_log_remainder {z : ℝ} {Z : ℕ → ℝ} {c C : ℝ}
    (hZ : Tendsto Z atTop (𝓝 z)) (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop,
      c / Real.sqrt (n : ℝ) ≤ mass (M n) (exponent b (Z n) Δ gL gR φ periodic n) ∧
      mass (M n) (exponent b (Z n) Δ gL gR φ periodic n) ≤ C / Real.sqrt (n : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (sectorZ (M n) (exponent b 0 Δ gL gR φ periodic n)) -
        n * (pressure b Δ (Z n) - Z n * ((M n : ℝ) / n - 1/2)) +
        Real.log n / 2| ≤ K := by
  let B := bound b z Δ gL gR + 1
  have hb : Continuous (fun x => bound b x Δ gL gR) := by unfold bound Gibbs.Bond.size; fun_prop
  have hB : ∀ᶠ n in atTop, bound b (Z n) Δ gL gR < B :=
    ((hb.tendsto z).comp hZ).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨|Real.log c| + |Real.log C| + 2 * |uniformCost B| + 1, by positivity, ?_⟩
  filter_upwards [h, hB, eventually_gt_atTop (0 : ℕ)] with n hm hbn hn
  rw [sector_shift_ends] at hm
  have hlog := log_mass_error hn hc hC hm.1 hm.2
  have hbulk := (pressure_rate b Δ (Z n) ((le_bound _ _ _ _ _).trans hbn.le)).2 n hn
  unfold freeLog at hbulk
  have hend := split_logs (exponent_self _ _ _ _ _ _ _ _) (free_self _ _ _ _)
    (boundary_local b (Z n) Δ gL gR φ periodic n hbn.le)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [show (n : ℝ) * (pressure b Δ (Z n) - Z n * ((M n : ℝ) / n - 1/2)) =
      pressure b Δ (Z n) * n - Z n * ((M n : ℝ) - n/2) by field_simp]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hlog).1, (abs_le.mp hlog).2,
    (abs_le.mp hbulk).1, (abs_le.mp hbulk).2, (abs_le.mp hend).1, (abs_le.mp hend).2,
    le_abs_self (uniformCost B)]

/-- The field is fixed by the limiting density. Both the leading term
and the logarithmic correction come from the moving-field probability. -/
theorem LocalCLT.sector_expansion (h : LocalCLT b Δ gL gR φ periodic M ν) :
    ∃ (z : ℝ) (Z : ℕ → ℝ) (K : ℝ),
      z ≤ 0 ∧ HasDerivAt (pressure b Δ) (ν - 1/2) z ∧
      Tendsto Z atTop (𝓝 z) ∧
      (∀ᶠ n : ℕ in atTop, HasDerivAt (pressure b Δ) ((M n : ℝ) / n - 1/2) (Z n)) ∧
      0 < K ∧ (∀ᶠ n : ℕ in atTop,
        |Real.log (sectorZ (M n) (exponent b 0 Δ gL gR φ periodic n)) -
          n * (pressure b Δ (Z n) - Z n * ((M n : ℝ) / n - 1/2)) +
          Real.log n / 2| ≤ K) ∧
      Tendsto (canonical b Δ gL gR φ periodic M) atTop (𝓝 (pressure b Δ z - z * (ν - 1/2))) := by
  obtain ⟨z,Z,hz,hd,_,hZ,hdZ,_,_,c,C,hc,hC,hbounds⟩ := h
  obtain ⟨K,hK,he⟩ := sector_log_remainder hZ hc hC hbounds
  refine ⟨z,Z,K,hz,hd,hZ,hdZ,hK,he,?_⟩
  have hp := pressure_analytic_field b Δ z
  have hm : Tendsto (fun n : ℕ => (M n : ℝ) / n - 1/2) atTop (𝓝 (ν - 1/2)) := by
    have ht := hp.deriv.continuousAt.tendsto.comp hZ
    rw [hd.deriv] at ht
    exact ht.congr' (hdZ.mono fun _ hx => hx.deriv)
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  let q (n : ℕ) := pressure b Δ (Z n) - Z n * ((M n : ℝ) / n - 1/2)
  have hq : Tendsto q atTop (𝓝 (pressure b Δ z - z * (ν - 1/2))) :=
    (hp.continuousAt.tendsto.comp hZ).sub (hZ.mul hm)
  have ht := hq.sub (hl.div_const 2)
  rw [zero_div, sub_zero] at ht
  refine bounded_correction (C := K) (f := fun n : ℕ => n * q n - Real.log n / 2)
    (g := fun n => Real.log (sectorZ (M n) (exponent b 0 Δ gL gR φ periodic n))) ?_ ?_
  · refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change q n - Real.log n / n / 2 = _
    field_simp
  · filter_upwards [he] with n hn
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]

theorem LocalCLT.canonical_limit (h : LocalCLT b Δ gL gR φ periodic M ν)
    {z : ℝ} (hd : HasDerivAt (pressure b Δ) (ν - 1/2) z) :
    Tendsto (canonical b Δ gL gR φ periodic M) atTop
      (𝓝 (pressure b Δ z - z * (ν - 1/2))) := by
  obtain ⟨x,_,_,_,hx,_,_,_,_,ht⟩ := h.sector_expansion
  obtain ⟨w,_,_,_,hu,_⟩ := h
  rwa [(hu z hd).trans (hu x hx).symm]

end XXZ.AnnalsGibbs.Original
