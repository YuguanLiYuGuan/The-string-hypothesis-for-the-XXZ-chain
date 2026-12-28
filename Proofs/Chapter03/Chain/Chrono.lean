import ChronoTrack
import Snoc

/-! Integrating the labelled Dyson terms over the ordered simplex.
The empty tuple has volume one. Integrating out the last coordinate
reproduces the recursion for the matrix entries. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass
namespace Chronology
open EventTimes

variable {L : ℕ}

theorem integral_snoc (b z Δ T s : ℝ) (k : ℕ) (x y : Bits L) :
    (∫⁻ t in EventTimes.simplex k s, allLabels b z Δ L (k+1) T x y (Fin.snoc t s)) =
      ENNReal.ofReal (Real.exp ((T-s) * diagonalEnergy b z Δ x)) *
        ∑ u : Bits L, ENNReal.ofReal (if ∃ i, HopAt i x u then b else 0) *
          ∫⁻ t in EventTimes.simplex k s, allLabels b z Δ L k s u y t := by
  simp_rw [allLabels_snoc]
  have hm (u : Bits L) (_ : u ∈ Finset.univ) :
      Measurable (fun t => ENNReal.ofReal (if ∃ i, HopAt i x u then b else 0) *
        allLabels b z Δ L k s u y t) :=
    measurable_const.mul (allLabels_measurable b z Δ s u y k)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hm), lintegral_finsetSum _ hm]
  congr 1
  exact Finset.sum_congr rfl fun u _ =>
    lintegral_const_mul _ (allLabels_measurable b z Δ s u y k)

theorem integral_density {b : ℝ} (hb : 0 ≤ b) (z Δ : ℝ) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (x y : Bits L) :
    ENNReal.ofReal (hopTerm b z Δ L k T x y) =
      ∫⁻ t in EventTimes.simplex k T, allLabels b z Δ L k T x y t := by
  induction k generalizing x T with
  | zero =>
    have h0 : EventTimes.simplex 0 T = univ := by
      ext t
      exact ⟨fun _ => trivial,fun _ => ⟨fun i => i.elim0,fun {i} => i.elim0⟩⟩
    have hv : (volume : Measure (Times 0)) univ = 1 := by
      rw [volume_pi,Measure.pi_univ]
      simp
    simp only [h0, Measure.restrict_univ, allLabels, Fintype.sum_unique, density,
      lintegral_const, hv, mul_one, hopTerm_zero]
  | succ k ih =>
    rw [step hb z Δ k hT, simplex_succ k T _ (allLabels_measurable b z Δ T x y _)]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [integral_snoc]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ih hs.1.le]

theorem ordered_of_nonneg {b : ℝ} (hb : 0 ≤ b) (z Δ : ℝ) (L k : ℕ) (x : Bits L) :
    ENNReal.ofReal (hopTerm b z Δ L k 1 x x) =
      ∑ a : Labels L k, ∫⁻ t in ordered (· < ·),
        if HopChain x x (word a t) then ENNReal.ofReal
          (b ^ k * Real.exp (∫ r in Icc (0:ℝ) 1, diagonalEnergy b z Δ (track x (word a t) r)))
        else 0 := by
  have h1 : EventTimes.simplex k 1 = ordered (· < ·) := by
    ext t
    simp [EventTimes.simplex,ordered,StrictMono]
  rw [integral_density hb z Δ k zero_le_one, h1]
  unfold allLabels
  rw [lintegral_finsetSum _ (fun a _ => density_measurable b z Δ 1 x x a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply setLIntegral_congr_fun (measurable_ordered _)
  intro t ht
  dsimp only
  split
  next h =>
    rw [integral_Icc_eq_integral_Ico]
    exact (density_chain hb z Δ zero_le_one a t ht.1 (fun {i j} => ht.2 i j) h).2
  next h => exact density_zero b z Δ _ _ _ h

end Chronology

/-- For even k the weight is nonnegative for either sign of b.
Each summand is indexed by a sequence of left endpoints and directions,
with the times in strictly increasing order. -/
theorem hopTerm_ordered (b z Δ : ℝ) (L k : ℕ) (hk : Even k) (x : Bits L) :
    ENNReal.ofReal (hopTerm b z Δ L k 1 x x) =
      ∑ tag : Fin k → Fin L × Bool, ∫⁻ t in EventTimes.ordered (· < ·),
        let w := List.ofFn fun j => (((tag j).1, t j, (tag j).2) : HopEvent L)
        if HopChain x x w then ENNReal.ofReal
          (b ^ k * Real.exp (∫ r in Icc (0:ℝ) 1, diagonalEnergy b z Δ (track x w r)))
        else 0 := by
  rcases le_total 0 b with h | h
  · exact Chronology.ordered_of_nonneg h z Δ L k x
  · have he := Chronology.ordered_of_nonneg (neg_nonneg.mpr h) z (-Δ) L k x
    simp only [hopTerm_neg_neg, hk.neg_one_pow, one_mul, hk.neg_pow, diagonalEnergy_neg_neg] at he
    exact he

end XXZ.AnnalsGibbs.Original
