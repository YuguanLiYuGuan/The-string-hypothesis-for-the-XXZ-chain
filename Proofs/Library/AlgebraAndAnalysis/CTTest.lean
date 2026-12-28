import XXZ.Paper93BCTPointwise
import XXZ.Paper93BDisc
import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# Pairing with compactly supported C¹ tests, Lemma 5.4

TauCeti's Cauchy–Pompeiu formula has kernel (w - z)⁻¹ / π.
Here w is the pole, so the function integrated against the derivative
of the test is minus the transform defined in CTPointwise.
-/

noncomputable section
open Finset MeasureTheory Real TauCeti
open scoped ENNReal NNReal
namespace XXZ.Paper93B.CT

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Fintype Ω]
  {φ : ℂ → ℂ}

def dbar (φ : ℂ → ℂ) (z : ℂ) := conjWirtingerDeriv φ z 1

theorem dbar_off {z : ℂ} (hz : z ∉ tsupport φ) : dbar φ z = 0 := by
  simp [dbar,conjWirtingerDeriv_of_notMem_tsupport hz]

theorem dbar_support (hc : HasCompactSupport φ) : HasCompactSupport (dbar φ) :=
  hc.mono' fun _ hz => by_contra fun h => hz (dbar_off h)

theorem dbar_bounded (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖dbar φ z‖ ≤ M := by
  have hg : Continuous (dbar φ) := hd.continuous_conjWirtingerDeriv_apply 1
  obtain ⟨M,hM⟩ := hg.bounded_above_of_compact_support (dbar_support hc)
  exact ⟨M,(norm_nonneg _).trans (hM 0),hM⟩

private theorem transform_test (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ)
    (a : ι → ℂ) :
    Integrable (fun z => -(transform a z) * dbar φ z) ∧
      (∑ i, φ (a i)) =
        (π:ℂ)⁻¹ * ∫ z, -(transform a z) * dbar φ z := by
  have hg : Continuous (dbar φ) := hd.continuous_conjWirtingerDeriv_apply 1
  have hi (i : ι) (_ : i ∈ univ) : Integrable (fun z => (a i - z)⁻¹ * dbar φ z) :=
    (Complex.locallyIntegrable_sub_inv (a i)).integrable_smul_right_of_hasCompactSupport
      hg (dbar_support hc)
  have he (z : ℂ) : -(transform a z) * dbar φ z = ∑ i, (a i - z)⁻¹ * dbar φ z := by
    rw [transform, ← Finset.sum_neg_distrib,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by rw [← inv_neg,neg_sub]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact sum_congr rfl fun i _ => (hc.cauchyTransform_conjWirtingerDeriv hd (a i)).symm

theorem test_identity (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ)
    (l : ι → ℂ) (b : κ → ℂ) :
    (∑ i, φ (b i)) - (∑ i, φ (l i))/2 =
      (π:ℂ)⁻¹ * ∫ z in tsupport φ, -(delta l b z) * dbar φ z := by
  obtain ⟨hb,he⟩ := transform_test hc hd b
  obtain ⟨hl,hf⟩ := transform_test hc hd l
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [dbar_off hz,mul_zero]),he,hf]
  have h (z) : -(delta l b z) * dbar φ z =
      -(transform b z) * dbar φ z - (-(transform l z) * dbar φ z) / 2 := by
    unfold delta
    ring
  simp_rw [h]
  rw [integral_sub hb (hl.div_const _),integral_div]
  ring

private theorem transform_integrable (hc : HasCompactSupport φ) (a : ι → ℂ) :
    IntegrableOn (transform a) (tsupport φ) := by
  unfold transform
  refine integrable_finsetSum _ (fun i _ => ?_)
  exact ((Complex.locallyIntegrable_sub_inv (a i)).integrableOn_isCompact
    hc.isCompact).neg.congr_fun (fun z _ => by rw [Pi.neg_apply,← inv_neg,neg_sub])
      hc.isCompact.measurableSet

theorem delta_integrable (hc : HasCompactSupport φ) (l : ι → ℂ) (b : κ → ℂ) :
    IntegrableOn (delta l b) (tsupport φ) :=
  (transform_integrable hc b).sub ((transform_integrable hc l).div_const _)

theorem test_bound (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ)
    {M : ℝ} (hm : ∀ z, ‖dbar φ z‖ ≤ M) (l : ι → ℂ) (b : κ → ℂ) :
    ‖(∑ i, φ (b i)) - (∑ i, φ (l i))/2‖ ≤
      π⁻¹ * M * ∫ z in tsupport φ, ‖delta l b z‖ := by
  rw [test_identity hc hd,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg pi_pos.le,
    mul_assoc,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((delta_integrable hc l b).norm.const_mul M)
  filter_upwards with z
  rw [norm_mul,norm_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right (hm z) (norm_nonneg _)

/-- Use the same finite counting measures as the discriminant limit. -/
def pairing (n : ℕ) (φ : ℂ → ℂ) (l : ι → ℂ) (b : κ → ℂ) :=
  (∫ z, φ z ∂(Disc.empirical n univ b : Measure ℂ)) -
    (∫ z, φ z ∂(Disc.empirical n univ l : Measure ℂ))/2

private theorem empirical_complex (n : ℕ) (a : ι → ℂ) :
    (∫ z, φ z ∂(Disc.empirical n univ a : Measure ℂ)) =
      (∑ i, φ (a i)) / (n:ℂ) := by
  change (∫ z, φ z ∂(Real.toNNReal (1/(n:ℝ)) • ∑ i, Measure.dirac (a i))) = _
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp)),
    NNReal.smul_def,Complex.real_smul,Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1/n)]
  simp [integral_dirac,div_eq_mul_inv,mul_comm]

theorem pairing_eq (n : ℕ) (φ : ℂ → ℂ) (l : ι → ℂ) (b : κ → ℂ) :
    pairing n φ l b = ((∑ i, φ (b i)) - (∑ i, φ (l i))/2) / (n:ℂ) := by
  rw [pairing,empirical_complex,empirical_complex]
  ring

theorem sum_transform (hc : HasCompactSupport φ)
    (l : ι → ℂ) (b : Ω → κ → ℂ) (hcard : Fintype.card ι = 2*Fintype.card κ)
    {C : ℝ} (hC : 0 ≤ C) (ht : TraceBound l b C) :
    (∑ w, ∫ z in tsupport φ, ‖delta l (b w) z‖) ≤
      (√C + 2) * ((Fintype.card Ω:ℝ) *
        (areaBound (tsupport φ) * (4*(Fintype.card κ:ℝ)) ^ (2/3:ℝ))) := by
  have hB : volume (tsupport φ) < ∞ := hc.isCompact.measure_lt_top
  have hi (w : Ω) (_ : w ∈ univ) := (delta_integrable hc l (b w)).norm
  have he (w : Ω) (_ : w ∈ univ) := (energy_integral hB (poles l (b w))).1
  rw [← integral_finsetSum _ hi]
  refine (integral_mono_ae (integrable_finsetSum _ hi)
    ((integrable_finsetSum _ he).const_mul (√C + 2))
    (ae_restrict_of_ae (sum_delta_bound l b hcard hC ht))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum fun w _ => (energy_integral hB (poles l (b w))).2).trans_eq ?_
  have hj : (Fintype.card ((ι ⊕ κ) ⊕ κ):ℝ) = 4*(Fintype.card κ:ℝ) := by
    simp only [Fintype.card_sum,hcard]
    push_cast
    ring
  rw [sum_const,card_univ,nsmul_eq_mul,hj]

def cost (φ : ℂ → ℂ) (C M : ℝ) :=
  π⁻¹ * M * (√C + 2) * areaBound (tsupport φ) * (4:ℝ) ^ (2/3:ℝ)

theorem sum_pairing (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ)
    {M : ℝ} (hm : 0 ≤ M) (hM : ∀ z, ‖dbar φ z‖ ≤ M)
    (l : ι → ℂ) (b : Ω → κ → ℂ) (hcard : Fintype.card ι = 2*Fintype.card κ)
    {C : ℝ} (hC : 0 ≤ C) (ht : TraceBound l b C)
    {n : ℕ} (hn : 0 < n) (hk : Fintype.card κ ≤ n) :
    (∑ w, ‖pairing n φ l (b w)‖) ≤
      (Fintype.card Ω:ℝ) * (cost φ C M * (n:ℝ) ^ (-(1/3:ℝ))) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ (w : Ω) : ‖pairing n φ l (b w)‖ ≤
      π⁻¹ * M * (∫ z in tsupport φ, ‖delta l (b w) z‖) / n := by
    rw [pairing_eq,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (test_bound hc hd hM _ _) hn'.le
  refine (sum_le_sum fun w _ => h₁ w).trans ?_
  rw [← Finset.sum_div, ← Finset.mul_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_transform hc l b hcard hC ht) (by positivity)) hn'.le).trans ?_
  have ha := areaBound_nonneg (tsupport φ)
  have h₂ : (4*(Fintype.card κ:ℝ)) ^ (2/3:ℝ) ≤ (4*(n:ℝ)) ^ (2/3:ℝ) := by
    gcongr
  have h₃ : (n:ℝ) ^ (-(1/3:ℝ)) = (n:ℝ) ^ (2/3:ℝ) / n := by
    rw [show -(1/3:ℝ) = 2/3-1 by norm_num,Real.rpow_sub hn',Real.rpow_one]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ ha) (Nat.cast_nonneg _)) (by positivity))
      (by positivity)) hn'.le).trans_eq ?_
  rw [cost,h₃,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hn'.le]
  ring

end XXZ.Paper93B.CT
end
