import StringsIX.ThermoMass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The finite free-end partition at a complex field. The coefficients
are the original sector traces with the field set to zero. The projection
in sectorZ and the probability mass are the ones in StringsIX.ThermoMass.
We use Mathlib's analytic exponential and finite sums (mathlib4 4.36.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0). -/
noncomputable section
open MeasureTheory Finset
open scoped Real Classical
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product Step61.Site.Fusion.Spin.Pass Bethe

/-- The complex field multiplies the centred number of down spins. -/
def complexFreeZ (b Δ : ℝ) (L : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ range (L+1), (sectorZ m (freeExponent b 0 Δ L) : ℂ) *
    Complex.exp (w * ((m : ℂ) - L/2))

/-- Each sector is taken at the real field z before inserting its phase. -/
def tiltZ (b Δ z θ : ℝ) (L : ℕ) : ℂ :=
  ∑ m ∈ range (L+1), (sectorZ m (freeExponent b z Δ L) : ℂ) *
    Complex.exp ((θ : ℂ) * Complex.I * ((m : ℂ) - L/2))

theorem complexFreeZ_analytic (b Δ : ℝ) (L : ℕ) :
    AnalyticOnNhd ℂ (complexFreeZ b Δ L) Set.univ := by
  intro w _
  exact Finset.analyticAt_fun_sum _ fun m _ =>
    analyticAt_const.mul (analyticAt_id.mul analyticAt_const).cexp'

theorem sectorZ_field (b Δ z : ℝ) (L m : ℕ) :
    sectorZ m (freeExponent b z Δ L) =
      sectorZ m (freeExponent b 0 Δ L) * Real.exp (z * ((m : ℝ) - L/2)) := by
  rw [sector_diag,sector_diag,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split
  next h => rw [free_shift_diagonal,h]
  next => exact (zero_mul _).symm

theorem mass_sectorZ (b Δ z : ℝ) (L m : ℕ) :
    mass m (freeExponent b z Δ L) =
      sectorZ m (freeExponent b z Δ L) / partition (freeExponent b z Δ L) := by
  rw [sectorZ_field,sector_shift,freeLog,Real.exp_sub,
    Real.exp_log (partition_pos (free_self _ _ _ _)),mul_div_assoc]

theorem sectorZ_outside (b Δ z : ℝ) (L m : ℕ) (hm : m ∉ range (L+1)) :
    sectorZ m (freeExponent b z Δ L) = 0 := by
  rw [sector_diag]
  refine sum_eq_zero fun x _ => ite_eq_right ?_
  exact fun h => hm (h ▸ range_number x)

theorem sectorZ_sum (b Δ z : ℝ) (L : ℕ) :
    ∑ m ∈ range (L+1), sectorZ m (freeExponent b z Δ L) =
      partition (freeExponent b z Δ L) := by
  have ht := mass_total (free_self b z Δ L)
  simp_rw [mass_sectorZ] at ht
  rw [← sum_div, div_eq_iff (partition_pos (free_self _ _ _ _)).ne',one_mul] at ht
  exact ht

theorem tiltZ_zero (b Δ z : ℝ) (L : ℕ) :
    tiltZ b Δ z 0 L = (partition (freeExponent b z Δ L) : ℂ) := by
  simp [tiltZ,← Complex.ofReal_sum,sectorZ_sum]

theorem tiltZ_complex (b Δ z θ : ℝ) (L : ℕ) :
    tiltZ b Δ z θ L = complexFreeZ b Δ L ((z : ℂ) + θ * Complex.I) := by
  unfold tiltZ complexFreeZ
  refine sum_congr rfl fun m _ => ?_
  rw [sectorZ_field,Complex.ofReal_mul, Complex.ofReal_exp,add_mul,Complex.exp_add,mul_assoc]
  push_cast
  rfl

theorem complexFreeZ_real (b Δ z : ℝ) (L : ℕ) :
    complexFreeZ b Δ L z = (partition (freeExponent b z Δ L) : ℂ) := by
  simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
    (tiltZ_complex b Δ z 0 L).symm.trans (tiltZ_zero b Δ z L)

theorem tiltZ_div (b Δ z θ : ℝ) (L : ℕ) :
    tiltZ b Δ z θ L / (partition (freeExponent b z Δ L) : ℂ) =
      ∑ m ∈ range (L+1), (mass m (freeExponent b z Δ L) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I * ((m : ℂ) - L/2)) := by
  rw [tiltZ,sum_div]
  refine sum_congr rfl fun m _ => ?_
  rw [mass_sectorZ,Complex.ofReal_div,div_mul_eq_mul_div]

theorem norm_tiltZ_div_le (b Δ z θ : ℝ) (L : ℕ) :
    ‖tiltZ b Δ z θ L / (partition (freeExponent b z Δ L) : ℂ)‖ ≤ 1 := by
  rw [tiltZ_div]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum ?_).trans (mass_total (free_self b z Δ L)).le
  intro m _
  have he : (θ : ℂ) * Complex.I * ((m : ℂ) - L/2) =
      ((θ * ((m : ℝ) - L/2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul,he,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (mass_nonneg (free_self _ _ _ _) _)]

end XXZ.AnnalsGibbs.Original
