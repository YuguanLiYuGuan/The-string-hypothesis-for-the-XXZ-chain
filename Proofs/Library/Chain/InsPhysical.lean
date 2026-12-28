import InsSum
import InsBalanceLaw

/-! Trace of the free exponential with an arbitrary insertion, and
replacement of the exterior laws by the original balanced measures. -/
noncomputable section
open MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
variable {L a c : ℕ}

def integrand (b z Δ : ℝ) (X : Physical L) (B : Fin L → UnrestrictedRecord) : ℂ :=
  ∑ x, ∑ y, (amplitude b z Δ x y B : ℂ) * X y x

theorem integrand_integrable (b z Δ : ℝ) (X : Physical L) :
    Integrable (integrand b z Δ X) (bonds L) := by
  unfold integrand
  refine integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_
  exact (amplitude_integrable b z Δ x y).ofReal.mul_const _

theorem free_trace_insert (b z Δ : ℝ) (X : Physical L) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ L) * X) =
      ∫ B, integrand b z Δ X B ∂bonds L := by
  have hi (x y : Bits L) :
      Integrable (fun B => (amplitude b z Δ x y B : ℂ) * X y x) (bonds L) :=
    (amplitude_integrable b z Δ x y).ofReal.mul_const _
  unfold integrand
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,free_entry]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_mul_const, integral_complex_ofReal]

theorem accept_net {x y : Bits L} {B : Fin L → UnrestrictedRecord} (h : Accept x y B)
    (i : Fin L) : (if x i then 1 else 0 : ℤ) =
      (if y i then 1 else 0) + total (records B i.val).events -
        total (records B (i.val+1)).events := by
  have ht := (h.2 i).1 1 (by simp)
  rw [← (h.2 i).2, terminal, ← through_one, ← through_one]
  change (if decide (atTime _ 1 = 1) then 1 else 0 : ℤ) =
    atTime (recordSite y (records B) i) 1
  simp only [mem_Icc] at ht
  split <;> simp_all only [decide_eq_true_eq]
  omega

def exterior (L a c : ℕ) : Set (Fin L) := {i | i.val + 1 ≤ a ∨ c < i.val + 1}

theorem accept_exterior {x y : Bits L} {B : Fin L → UnrestrictedRecord} (h : Accept x y B)
    (hoff : ∀ i : Fin L, i.val < a ∨ c < i.val → x i = y i)
    (j : Fin L) (hj : j ∈ exterior L a c) : total (B j).events = 0 := by
  let F := fun i => (records B i).events
  have step (i : ℕ) (hi : i < L) (ho : i < a ∨ c < i) :
      total (F i) - total (F (i+1)) = 0 := by
    have he := accept_net h ⟨i,hi⟩
    rw [hoff ⟨i,hi⟩ ho] at he
    dsimp only [F] at *
    omega
  let m := j.val + 1
  have hm : m ≤ L := j.isLt
  change m ≤ a ∨ c < m at hj
  rw [← records_succ B j]
  rcases hj with hl | hr
  · exact (balance (B:=F) (L:=m) rfl
      (fun i hi => step i (by omega) (by omega)) m le_rfl).1
  have rev (i : ℕ) (hi : i < L-m) :
      total (F (L-i)) - total (F (L-(i+1))) = 0 := by
    have he := step (L-(i+1)) (by omega) (by omega)
    rw [show L-(i+1)+1 = L-i by omega] at he
    omega
  have last : F (L-0) = [] := by simp only [F,Nat.sub_zero,h.1]; rfl
  have he := balance (B:=fun i => F (L-i)) (L:=L-m) last rev (L-m) le_rfl
  rw [show L-(L-m) = m by omega] at he
  exact he.1

/-- The exterior includes both crossing bonds and the dummy last bond. -/
def mixed (L a c : ℕ) :=
  Measure.pi (fun i : Fin L =>
    if i ∈ exterior L a c then pathMeasure.map ofBalanced else law)

theorem physical_insert {X : Physical L} (hX : ActsOn L a c X) (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ L) * X) =
      ∫ B, integrand b z Δ X B ∂mixed L a c := by
  rw [free_trace_insert,mixed,← pi_restrict_balance,← integral_indicator (measurable_balance_on _)]
  congr 1
  funext B
  by_cases h : ∀ i ∈ exterior L a c, total (B i).events = 0
  · exact (indicator_of_mem h _).symm
  rw [indicator_of_notMem h,integrand]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : X y x = 0
  · rw [hx,mul_zero]
  have hn : ¬Accept x y B := fun ha =>
    h (accept_exterior ha (exterior_agreement_of_entry hX hx))
  simp [amplitude, hn]

#print axioms free_trace_insert
#print axioms physical_insert
end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
