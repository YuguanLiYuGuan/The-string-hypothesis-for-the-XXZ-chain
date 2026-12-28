import FnAtom
import FnSpin
import MassVariance
import Variance
import VarianceLimit

/-! Thermal §3.1. Integrating the conditional inequality on separated
sites gives a lower bound on the variance of the number of down spins.
With lengths large compared to the excluded ends, we select at least
one quarter of all sites. The expansion identifies the limit of the
variance per site. Its strict positivity follows here from empty records.
The finite-sum and integral identities use Mathlib v4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical Topology Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Bond Bethe UnrestrictedRecord
set_option maxHeartbeats 1300000

namespace EmptySite

theorem moment (b z Δ : ℝ) (L : ℕ) (f : ℕ → ℝ) :
    (∫ B, ∑ x : Bits L, UnrestrictedRecord.amplitude b z Δ x x B * f (numberDown x)
       ∂UnrestrictedRecord.bonds L) =
    (∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * f m) *
      partition (freeExponent b z Δ L) := by
  have hz := (partition_pos (free_self b z Δ L)).ne'
  have hm (m : ℕ) :
      mass m (freeExponent b z Δ L) * f m * partition (freeExponent b z Δ L) =
        ∑ x : Bits L, (if numberDown x = m then
          (NormedSpace.exp (freeExponent b z Δ L) x x).re else 0) * f m := by
    rw [mass_sectorZ,mul_right_comm,div_mul_cancel₀ _ hz,sector_diag,sum_mul]
  rw [integral_finsetSum _ (fun x _ => (amplitude_integrable b z Δ x x).mul_const _),sum_mul]
  simp_rw [hm]
  rw [sum_comm (s := range (L+1))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (numberDown x) (range_number x),ite_eq_left rfl,free_entry,
    Complex.ofReal_re,integral_mul_const]
  intro m _ hn
  rw [ite_eq_right (Ne.symm hn),zero_mul]

def onEmpty (b z Δ : ℝ) {L : ℕ} (i : Fin L) (B : Fin L → UnrestrictedRecord) : ℝ :=
  ∑ x : Bits L, if UnrestrictedRecord.records B i.val = vacuum ∧
    UnrestrictedRecord.records B (i.val+1) = vacuum then
      UnrestrictedRecord.amplitude b z Δ x x B else 0

theorem integrated (b z Δ : ℝ) (L : ℕ) (s : Finset (Fin L))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val + 1 ≠ j.val) :
    spinConstant b z Δ * (∑ i ∈ s, ∫ B, onEmpty b z Δ i B ∂UnrestrictedRecord.bonds L)
      ≤ massVariance b Δ z L * partition (freeExponent b z Δ L) := by
  let a := ∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * (m : ℝ)
  let f := fun m : ℕ => ((m : ℝ)-a)^2
  have hi (i : Fin L) : Integrable (onEmpty b z Δ i) (UnrestrictedRecord.bonds L) :=
    two_empty_integrable b z Δ i
  have hv : massVariance b Δ z L = ∑ m ∈ range (L+1), mass m (freeExponent b z Δ L) * f m :=
    massVariance_sq b Δ z L
  rw [hv,← moment,← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  exact integral_mono ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
    (integrable_finsetSum _ (fun x _ => (amplitude_integrable b z Δ x x).mul_const _))
    (fun B => spin_variance b z Δ a B s hs)

end EmptySite

theorem massVariance_sites (b z Δ : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ,
    ∀ (L : ℕ) (s : Finset (Fin L)),
      (∀ i ∈ s, m ≤ i.val ∧ i.val + m < L) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val + 1 ≠ j.val) →
      c * s.card ≤ massVariance b Δ z L := by
  obtain ⟨c,hc,m,h⟩ := two_empty_bulk b z Δ
  have hp := spinConstant_pos b z Δ
  refine ⟨spinConstant b z Δ * c,mul_pos hp hc,m,?_⟩
  intro L s hs hsep
  apply le_of_mul_le_mul_right _ (partition_pos (free_self b z Δ L))
  refine le_trans ?_ (EmptySite.integrated b z Δ L s hsep)
  have hsum : (∑ _i ∈ s, c * partition (freeExponent b z Δ L)) ≤
      ∑ i ∈ s, ∫ B, EmptySite.onEmpty b z Δ i B ∂UnrestrictedRecord.bonds L :=
    sum_le_sum fun i hi => h L i (hs i hi).1 (hs i hi).2
  rw [sum_const,nsmul_eq_mul] at hsum
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hsum hp.le)

theorem massVariance_linear (b z Δ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop, c * L ≤ massVariance b Δ z L := by
  obtain ⟨c,hc,m,h⟩ := massVariance_sites b z Δ
  refine ⟨c / 4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4*m+4)] with L hL
  let f : Fin (L/4+1) → Fin L := fun k => ⟨m + 2*k.val,by omega⟩
  let s := Finset.univ.image f
  have hf : Function.Injective f := by
    intro i j hij
    have he : m + 2*i.val = m + 2*j.val := congrArg Fin.val hij
    exact Fin.ext (by omega)
  have hsize : s.card = L/4+1 := by
    rw [show s = Finset.univ.image f from rfl,card_image_of_injective _ hf,
      card_univ,Fintype.card_fin]
  have hs : ∀ i ∈ s, m ≤ i.val ∧ i.val + m < L := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    dsimp [f]
    omega
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val + 1 ≠ j.val := by
    intro i hi j hj _
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    dsimp [f]
    omega
  have hcard : (L:ℝ) ≤ 4 * (s.card:ℝ) := by
    exact_mod_cast (show L ≤ 4 * s.card by omega)
  refine le_trans ?_ (h L s hs hsep)
  linarith [mul_le_mul_of_nonneg_left hcard hc.le]

/-- Positivity follows from the finite-volume lower bound. For the limit
we use only the analytic expansion and the restriction to the real axis. -/
theorem variance_from_empty (b Δ z : ℝ) :
    Tendsto (fun n : ℕ => massVariance b Δ z n / n) atTop
      (𝓝 (deriv (deriv (pressure b Δ)) z)) ∧
    0 < deriv (deriv (pressure b Δ)) z := by
  obtain ⟨p,A,h⟩ := complex_expansion b Δ z
  have hl := h.variance_limit
  simp_rw [massVariance_eq_logDeriv,h.curvature_eq] at hl
  have hc (n : ℕ) : (massVariance b Δ z n : ℂ) / n =
      ((massVariance b Δ z n / n : ℝ) : ℂ) := by simp
  simp_rw [hc] at hl
  have ht : Tendsto (fun n : ℕ => massVariance b Δ z n / n) atTop
      (𝓝 (deriv (deriv (pressure b Δ)) z)) :=
    (Complex.continuous_re.tendsto _).comp hl
  obtain ⟨c,hc',hpos⟩ := massVariance_linear b z Δ
  refine ⟨ht,hc'.trans_le (ge_of_tendsto ht ?_)⟩
  filter_upwards [hpos,eventually_gt_atTop (0 : ℕ)] with n hn hn'
  exact (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr hn

#print axioms massVariance_sites
#print axioms massVariance_linear
#print axioms variance_from_empty
end XXZ.AnnalsGibbs.Original.Insertion
end
