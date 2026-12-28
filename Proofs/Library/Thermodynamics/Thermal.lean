import XXZ.PhaseFourMass
import XXZ.PhaseThreeFreeAmbient
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Steps 60, 69 and 70. Pass from the primitive integer polynomial in X
to the real spectral parameter Δ. Index k in jointLaw means n = k+2. -/
noncomputable section
open Filter Polynomial MeasureTheory Set
open scoped Topology Real
namespace XXZ.Step70
open Arithmetic Step37

def density (n : ℕ) : ℝ := (M n:ℝ) / Near.W n
def V (n : ℕ) (x : ℝ) := potential (xxzPoly n) x
def traceValue (n : ℕ) (x : ℝ) :=
  Real.log (Near.value n (2*x) / Near.value n 0) / Near.W n
def Gfinite (n : ℕ) (a : ℝ) := traceValue n (point a)

theorem analytic_Gfinite (n : ℕ) (a : ℝ) : AnalyticAt ℝ (Gfinite n) a := by
  have hv : AnalyticAt ℝ (fun t => Near.value n (2 * point t) / Near.value n 0) a := by
    unfold Near.value point
    apply AnalyticAt.div_const
    exact (show AnalyticAt ℝ (fun t => 2 * Real.cos (π*t)) a by fun_prop).aeval_polynomial _
  exact (hv.log (div_pos (Near.value_pos _ _) (Near.value_pos _ _))).div_const

theorem density_mem {n : ℕ} (hn : 2 ≤ n) : density n ∈ Icc (1/8:ℝ) 8 := by
  have hp : 0 < Near.W n := by
    have h : 0 < n := by omega
    exact mul_pos (Step22.states_pos _) (by positivity)
  have h := Near.W_le_degree n hn
  rw [xxzPoly_degree] at h
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (Near.degree_le_W n hn)⟩

theorem VN (n : ℕ) (x : ℝ) :
    V n x = (Real.log (Near.value n (2*x)) -
      Real.log ‖(polyC (xxzPoly n)).leadingCoeff‖) / (M n:ℝ) := by
  have hne := Near.center_ne n (2*x)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat] at hne
  have he : (polyC (xxzPoly n)).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun he => hne (by rw [he,eval_zero]))
  rw [V,potential,xxzPoly_degree,norm_div,Real.log_div (norm_ne_zero_iff.mpr hne)
    (norm_ne_zero_iff.mpr he)]
  have h := Near.value_coe n (2*x)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  rw [←h, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Near.value_pos _ _)]

theorem traceValue_eq {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    traceValue n x = density n * (V n x - V n 0) := by
  have hp : (M n:ℝ) ≠ 0 := by
    rw [←xxzPoly_degree]; exact_mod_cast (xxzPoly_pos hn).ne'
  rw [traceValue,density,VN,VN,mul_zero,
    Real.log_div (Near.value_pos _ _).ne' (Near.value_pos _ _).ne']
  field_simp
  ring

theorem at_origin : Tendsto (fun n => V n 0) atTop (𝓝 0) := by
  apply Step60.Free.free_limits.2.1.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := angleValue_eq_sum (P:=xxzPoly n) (s:=2)
    (leadingCoeff_ne_zero.mp (Step60.Free.leading_pos n).ne')
    (xxzPoly_noReal _) (by norm_num)
  rw [h,show Finset.Ico 1 2 = {1} by decide,Finset.sum_singleton]
  simp [V,Real.cos_pi_div_two]

theorem scaled_limit {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {q : ℝ}
    (hq : Tendsto (density ∘ j) atTop (𝓝 q)) {x A : ℝ}
    (ha : Tendsto (fun k => traceValue (j k) x) atTop (𝓝 A)) :
    Tendsto (fun k => V (j k) x) atTop (𝓝 (A / q)) := by
  have he : ∀ᶠ k in atTop, density (j k) ∈ Icc (1/8:ℝ) 8 :=
    (hj.eventually (eventually_ge_atTop 2)).mono (fun _ h => density_mem h)
  have hpos : 0 < q := (by norm_num : (0:ℝ)<1/8).trans_le (isClosed_Icc.mem_of_tendsto hq he).1
  have ht := (ha.div hq hpos.ne').add (at_origin.comp hj)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [he,hj.eventually (eventually_ge_atTop 2)] with k hk hn
  simp only [Pi.div_apply,Function.comp_apply,traceValue_eq hn,mul_div_cancel_left₀ _
    (((by norm_num : (0:ℝ)<1/8).trans_le hk.1).ne'),sub_add_cancel]

end XXZ.Step70

/-! Step 70, potential (2). Scale the distance rather than changing
the convention for log at zero in Arithmetic.log_of_truncated. -/
noncomputable section
open Filter Set MeasureTheory Polynomial
open scoped Topology
namespace XXZ.Step70
open Arithmetic

variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem rootPositive {p : ℤ[X]} (hr : NoRealRoots p) (x : ℝ)
    (z : ℂ) (hz : z ∈ (polyC p).roots) : 0 < ‖2*(x:ℂ)-2*(z/2)‖ := by
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr fun he => hr z hz (by rw [← he]; simp))

theorem lower_integral (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {x a : ℝ} (ht : Tendsto (fun i => potential (P i) x) atTop (𝓝 a)) :
    (∀ᵐ z ∂(μ : Measure ℂ), 0 < ‖2*(x:ℂ)-2*z‖) ∧
      Integrable (kernel x) (μ : Measure ℂ) ∧ a ≤ U μ x := by
  let f := fun z : ℂ => Real.exp (-a) * ‖2*(x:ℂ)-2*z‖
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC,hfin,hu⟩ := d.bounded f hf
  have hnon (z : ℂ) : 0 ≤ f z := by unfold f; positivity
  have hcut (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      0 ≤ ∫ z, Real.log (max r (f z)) ∂(μ : Measure ℂ) := by
    let F := cutLog f hf h0 (h1.le.trans hC)
    have heq : (∫ z, F z ∂(μ : Measure ℂ)) =
        ∫ z, Real.log (max r (f z)) ∂(μ : Measure ℂ) :=
      integral_congr_ae (hu.mono fun z hz => cutLog_eq hz)
    rw [←heq]
    have lt := ht.sub_const a
    rw [sub_self] at lt
    apply le_of_tendsto_of_tendsto lt (d.integrals F)
    refine Eventually.of_forall fun n => ?_
    have hp : P n ≠ 0 := fun he => by simpa [he] using d.positive n
    have hd : 0 < ((P n).natDegree:ℝ) := by exact_mod_cast d.positive n
    dsimp only
    rw [potential_eq hp (hr n),rootAvg,div_sub' hd.ne']
    apply div_le_div_of_nonneg_right _ hd.le
    rw [← nsmul_eq_mul,← card_roots_polyC,←Multiset.sum_replicate,←Multiset.map_const',
      ←Multiset.sum_map_sub]
    apply Multiset.sum_map_le_sum_map
    intro z hz
    have hpz := rootPositive (hr n) x z hz
    unfold F
    rw [cutLog_eq (hfin n z hz)]
    apply le_trans _ (Real.log_le_log (mul_pos (Real.exp_pos (-a)) hpz) (le_max_right _ _))
    rw [Real.log_mul (Real.exp_pos _).ne' hpz.ne',Real.log_exp]
    linarith
  obtain ⟨hne,hi,hb⟩ := log_of_truncated _ f hf hnon C hC hu hcut
  have hpos : ∀ᵐ z ∂(μ : Measure ℂ), 0 < ‖2*(x:ℂ)-2*z‖ := by
    filter_upwards [hne] with z hz
    exact lt_of_le_of_ne (norm_nonneg _) (right_ne_zero_of_mul hz).symm
  have he : (fun z => Real.log (f z) + a) =ᵐ[(μ : Measure ℂ)] kernel x := by
    filter_upwards [hpos] with z hz
    unfold f kernel
    rw [Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp]
    ring
  refine ⟨hpos,(hi.add (integrable_const a)).congr he,?_⟩
  rw [U,←integral_congr_ae he,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul]
  exact le_add_of_nonneg_left hb

end XXZ.Step70

