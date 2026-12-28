import FnAtomLimit
import FnSpinFlip

/-! Thermal §3.1. Under the actual free spin trace, the probability of
two empty records at any site sufficiently far from both ends has a
strictly positive lower bound, uniform in the chain length and the site.
We keep only the term with initial occupation zero at that site. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Bond
set_option maxHeartbeats 1300000
namespace EmptySite

variable {b z Δ c : ℝ} {p q L : ℕ}

theorem unscale
    (h : c * ‖leftEnd b z ((normalized b Δ z ^ (q+p)) rightEnd)‖ ≤
      ‖readBase ((normalized b Δ z ^ q) rightEnd) *
        leftEnd b z ((normalized b Δ z ^ p) delta)‖) :
    c * ‖leftEnd b z ((oneStep b Δ z ^ (q+p)) rightEnd)‖ ≤
      ‖readBase ((oneStep b Δ z ^ q) rightEnd) *
        leftEnd b z ((oneStep b Δ z ^ p) delta)‖ := by
  let a := (lambda b Δ z : ℂ)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (lambda_pos _ _ _).ne')
  have he (f : StrongDual ℂ H) (x : H) (n : ℕ) :
      f ((normalized b Δ z ^ n) x) = a^n * f ((oneStep b Δ z ^ n) x) := by
    rw [normalized,smul_pow,_root_.smul_apply,map_smul,smul_eq_mul]
  have hmul (x y : ℂ) : a^q * x * (a^p * y) = a^(q+p) * (x*y) := by
    rw [pow_add]
    ring
  rw [he,he,he,hmul,norm_mul,norm_mul (a^(q+p)),mul_left_comm c] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (pow_ne_zero _ ha))

theorem value_nonneg (b z Δ : ℝ) (p : ℕ) (y : Bits L) (B : Fin L → UnrestrictedRecord) :
    0 ≤ value b z Δ p y B := by
  unfold value
  split
  · exact UnrestrictedRecord.spin_amplitude_nonneg b z Δ y B
  · exact le_rfl

theorem lower_mass
    (h : c * ‖leftEnd b z ((normalized b Δ z ^ (q+p)) rightEnd)‖ ≤
      ‖readBase ((normalized b Δ z ^ q) rightEnd) *
        leftEnd b z ((normalized b Δ z ^ p) delta)‖) :
    c * partition (freeExponent b z Δ (q+p+1)) ≤
      ∫ B, ∑ y : Bits (q+p+1), value b z Δ p y B ∂UnrestrictedRecord.bonds (q+p+1) := by
  have he : pairLeft (b,z) = leftEnd b z := by
    simp only [pairLeft,pairStep,left_read,complexLeft_real]
  have hd := den_spin_real b Δ z (q+p)
  rw [den,he,show pairStep Δ (b,z) = oneStep b Δ z from rfl] at hd
  have ht := mul_le_mul_of_nonneg_left (unscale h) (norm_nonneg (pref (b,z) (q+p)))
  have hpos : 0 ≤ ∫ B, ∑ y : Bits (q+p+1), value b z Δ p y B
      ∂UnrestrictedRecord.bonds (q+p+1) :=
    integral_nonneg fun B => Finset.sum_nonneg fun y _ => value_nonneg b z Δ p y B
  rw [mul_left_comm _ c,← norm_mul,← norm_mul,← hd,← mass_trace,
    Complex.norm_real,Real.norm_of_nonneg (partition_pos (free_self ..)).le,
    Complex.norm_real,Real.norm_of_nonneg hpos] at ht
  exact ht

theorem bulk_value (b z Δ : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ L p : ℕ,
    m ≤ p → p + m < L →
    c * partition (freeExponent b z Δ L) ≤
      ∫ B, ∑ y : Bits L, value b z Δ p y B ∂UnrestrictedRecord.bonds L := by
  obtain ⟨c,hc,m,h⟩ := lower b Δ z
  refine ⟨c,hc,m,?_⟩
  intro L p hp hL
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, L = q+p+1 := ⟨L-p-1,by omega⟩
  exact lower_mass (h p q hp (by omega))

end EmptySite

open UnrestrictedRecord

theorem two_empty_integrable (b z Δ : ℝ) {L : ℕ} (i : Fin L) :
    Integrable (fun B => ∑ x : Bits L,
      if UnrestrictedRecord.records B i.val = vacuum ∧ UnrestrictedRecord.records B (i.val+1) = vacuum then
        UnrestrictedRecord.amplitude b z Δ x x B else 0) (bonds L) := by
  have hm : MeasurableSet {B : Fin L → UnrestrictedRecord |
      UnrestrictedRecord.records B i.val = vacuum ∧ UnrestrictedRecord.records B (i.val+1) = vacuum} :=
    ((UnrestrictedRecord.records_measurable L _) (measurableSet_singleton _)).inter
      ((UnrestrictedRecord.records_measurable L _) (measurableSet_singleton _))
  refine integrable_finsetSum _ fun x _ => ?_
  refine ((amplitude_integrable b z Δ x x).indicator hm).congr (.of_forall fun B => ?_)
  by_cases h : UnrestrictedRecord.records B i.val = vacuum ∧
      UnrestrictedRecord.records B (i.val+1) = vacuum <;> simp [Set.indicator,h]

theorem two_empty_bulk (b z Δ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ (L : ℕ) (i : Fin L), m ≤ i.val → i.val + m < L →
      c * partition (freeExponent b z Δ L) ≤
        ∫ B, ∑ x : Bits L, if UnrestrictedRecord.records B i.val = vacuum ∧ UnrestrictedRecord.records B (i.val+1) = vacuum
          then UnrestrictedRecord.amplitude b z Δ x x B else 0 ∂bonds L := by
  obtain ⟨c,hc,m,h⟩ := EmptySite.bulk_value b z Δ
  refine ⟨c,hc,m,?_⟩
  intro L i hp hq
  refine (h L i.val hp hq).trans (integral_mono
    (integrable_finsetSum _ fun x _ => EmptySite.value_integrable b z Δ i.val x)
    (two_empty_integrable b z Δ i) ?_)
  intro B
  refine Finset.sum_le_sum fun x _ => ?_
  unfold EmptySite.value
  split
  · rename_i hmark
    have h₀ : UnrestrictedRecord.records B i.val = vacuum := congrArg Prod.fst hmark
    have h₁ : UnrestrictedRecord.records B (i.val+1) = vacuum := congrArg (fun s => s.2.1) hmark
    rw [ite_eq_left (And.intro h₀ h₁)]
  · split
    · exact spin_amplitude_nonneg b z Δ x B
    · exact le_rfl

#print axioms two_empty_bulk
#print axioms two_empty_integrable
end XXZ.AnnalsGibbs.Original.Insertion
end
