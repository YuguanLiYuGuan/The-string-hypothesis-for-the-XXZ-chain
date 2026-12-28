import TauCeti.MeasureTheory.Integral.NormRpow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Group.Integral

/-!
# Uniform planar estimate for Lemma 5.4

The poles are an indexed family, with no separation or multiplicity
condition. The inverse at zero is assigned the value zero. This choice
does not affect area integrals.
-/

noncomputable section
open Finset MeasureTheory Metric Real
open scoped ENNReal
namespace XXZ.Paper93B.CT

def pole (a z : ℂ) : ℝ := ‖z-a‖ ^ (-(3/2 : ℝ))

private def near : ℂ → ℝ :=
  (ball (0:ℂ) 1).indicator fun z => ‖z‖ ^ (-(3/2 : ℝ))

private theorem near_nonneg (z : ℂ) : 0 ≤ near z := by
  unfold near
  exact Set.indicator_nonneg (fun x _ => by positivity) _

private theorem near_integrable : Integrable near := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  exact TauCeti.integrableOn_norm_rpow_ball (by norm_num [Complex.finrank_real_complex])

def poleBound (B : Set ℂ) := volume.real B + ∫ z, near z

theorem poleBound_nonneg (B : Set ℂ) : 0 ≤ poleBound B :=
  add_nonneg measureReal_nonneg (integral_nonneg near_nonneg)

variable {B : Set ℂ}

/-- Split at distance one before translating the near part. -/
theorem pole_integral (hB : volume B < ∞) (a : ℂ) :
    IntegrableOn (pole a) B ∧ (∫ z in B, pole a z) ≤ poleBound B := by
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB⟩
  have hi := near_integrable.comp_sub_right a
  have hb : IntegrableOn (fun z => 1 + near (z-a)) B :=
    (integrable_const _).add hi.restrict
  have h (z : ℂ) : pole a z ≤ 1 + near (z-a) := by
    by_cases hz : z-a ∈ ball (0:ℂ) 1
    · rw [near,Set.indicator_of_mem hz,pole]
      linarith
    · have ha : 1 ≤ ‖z-a‖ := by simpa [Metric.mem_ball] using hz
      rw [near,Set.indicator_of_notMem hz,add_zero,pole]
      exact rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hp : IntegrableOn (pole a) B := by
    refine hb.mono' (by apply Measurable.aestronglyMeasurable; unfold pole; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ pole a z by unfold pole; positivity)]
    exact h z
  refine ⟨hp,(integral_mono hp hb h).trans ?_⟩
  have hn : (∫ z in B, near (z-a)) ≤ ∫ z, near z := by
    refine (setIntegral_le_integral hi (ae_of_all _ fun _ => near_nonneg _)).trans_eq ?_
    exact integral_sub_right_eq_self (μ := volume) near a
  rw [integral_add (integrable_const _) hi.restrict,setIntegral_const,smul_eq_mul,mul_one]
  exact add_le_add le_rfl hn

variable {ι : Type} [Fintype ι]

def squareSum (a : ι → ℂ) (z : ℂ) := ∑ i, ‖(z-a i)⁻¹‖ ^ 2

theorem squareSum_nonneg (a : ι → ℂ) (z : ℂ) : 0 ≤ squareSum a z :=
  sum_nonneg fun _ _ => sq_nonneg _

def energy (a : ι → ℂ) (z : ℂ) := √(squareSum a z)

theorem energy_nonneg (a : ι → ℂ) (z : ℂ) : 0 ≤ energy a z := sqrt_nonneg _

omit [Fintype ι] in
private theorem sum_three_quarters (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∑ i ∈ s, u i) ^ (3/4:ℝ) ≤ ∑ i ∈ s, u i ^ (3/4:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hu i) (sum_nonneg fun j _ => hu j)
      (by norm_num) (by norm_num)).trans (add_le_add le_rfl ih)

theorem energy_pow (a : ι → ℂ) (z : ℂ) :
    energy a z ^ (3/2:ℝ) ≤ ∑ i, pole (a i) z := by
  unfold energy
  rw [sqrt_eq_rpow,← Real.rpow_mul (squareSum_nonneg a z),
    show (1/2:ℝ)*(3/2) = 3/4 by norm_num]
  refine (sum_three_quarters univ (fun i => ‖(z-a i)⁻¹‖ ^ 2)
    (fun _ => sq_nonneg _)).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [norm_inv,← Real.rpow_two,← Real.rpow_mul (by positivity),
    show (2:ℝ)*(3/4) = 3/2 by norm_num,Real.inv_rpow (norm_nonneg _),pole,
    Real.rpow_neg (norm_nonneg _)]

def areaBound (B : Set ℂ) := volume.real B ^ (1/3:ℝ) * poleBound B ^ (2/3:ℝ)

theorem areaBound_nonneg (B : Set ℂ) : 0 ≤ areaBound B :=
  mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg (poleBound_nonneg B) _)

/-- The estimate in lines 209–217, on any set of finite area. -/
theorem energy_integral (hB : volume B < ∞) (a : ι → ℂ) :
    IntegrableOn (energy a) B ∧
      (∫ z in B, energy a z) ≤ areaBound B * (Fintype.card ι:ℝ) ^ (2/3:ℝ) := by
  let _ : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB⟩
  have hi (i : ι) (_ : i ∈ univ) := (pole_integral hB (a i)).1
  have hp : IntegrableOn (fun z => energy a z ^ (3/2:ℝ)) B := by
    refine (integrable_finsetSum _ hi).mono' (by unfold energy squareSum; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (energy_nonneg a z) _)]
    exact energy_pow a z
  have hq : (∫ z in B, energy a z ^ (3/2:ℝ)) ≤ (Fintype.card ι:ℝ) * poleBound B := by
    refine (integral_mono hp (integrable_finsetSum _ hi) (energy_pow a)).trans ?_
    rw [integral_finsetSum _ hi]
    refine (sum_le_sum fun i _ => (pole_integral hB (a i)).2).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have he : MemLp (energy a) (ENNReal.ofReal (3/2:ℝ)) (volume.restrict B) := by
    apply (integrable_norm_rpow_iff (by unfold energy squareSum; fun_prop)
      (by positivity) ENNReal.ofReal_ne_top).mp
    simp only [Real.norm_of_nonneg (energy_nonneg a _),ENNReal.toReal_ofReal (by norm_num :
      (0:ℝ) ≤ 3/2)]
    exact hp
  have hcon : (3:ℝ).HolderConjugate (3/2) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hcon
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun z => energy_nonneg a z)
    (memLp_const (1:ℝ)) he
  simp only [one_mul,Real.one_rpow,setIntegral_const,smul_eq_mul,mul_one,
    show (1:ℝ)/(3/2) = 2/3 by norm_num] at hh
  refine ⟨he.integrable (by norm_num), hh.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (integral_nonneg fun z => Real.rpow_nonneg (energy_nonneg a z) _) hq (by norm_num :
    (0:ℝ) ≤ 2/3)) (Real.rpow_nonneg measureReal_nonneg (1/3))).trans_eq ?_
  rw [Real.mul_rpow (Nat.cast_nonneg _) (poleBound_nonneg B),areaBound]
  ring

end XXZ.Paper93B.CT
end
