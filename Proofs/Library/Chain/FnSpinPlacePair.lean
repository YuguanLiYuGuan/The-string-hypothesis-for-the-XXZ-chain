import FnSpinPlace

/-! Trace of two disjoint insertions including the first and last sites.
The empty left end has bond index zero. The sampled bond with index j
then has physical index j+1 in the current identity. -/
noncomputable section
open MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond

variable {L n d e p u : ℕ}

def law (L p d u e : ℕ) : Law L := fun i => pairLaw (L+1) p d u e i.succ

instance lawFinite (p d u e : ℕ) (i : Fin L) : IsFiniteMeasure (law L p d u e i) :=
  pairFinite p d u e i.succ

def pairExterior (L p d u e : ℕ) : Set (Fin L) :=
  {j | (j.val+1 ≤ p ∨ p+d ≤ j.val+1) ∧ (j.val+1 ≤ u ∨ u+e ≤ j.val+1)}

theorem pair_restrict (L p d u e : ℕ) :
    Measure.pi (law L p d u e) = (UnrestrictedRecord.bonds L).restrict
      {B | ∀ j ∈ pairExterior L p d u e, total (B j).events = 0} := by
  rw [UnrestrictedRecord.bonds,UnrestrictedRecord.pi_restrict_balance (pairExterior L p d u e)]
  congr 1
  funext j
  by_cases h : j ∈ pairExterior L p d u e
  · rw [ite_eq_left h,law,pairLaw,Fin.val_succ]
    change (j.val+1 ≤ p ∨ p+d ≤ j.val+1) ∧ (j.val+1 ≤ u ∨ u+e ≤ j.val+1) at h
    exact ite_eq_left h
  · rw [ite_eq_right h,law,pairLaw,Fin.val_succ]
    change ¬ ((j.val+1 ≤ p ∨ p+d ≤ j.val+1) ∧ (j.val+1 ≤ u ∨ u+e ≤ j.val+1)) at h
    exact ite_eq_right h

/-- Summing the occupation changes cancels all interior currents. -/
theorem current_across {x y : Bits L} {B : Fin L → UnrestrictedRecord}
    (ha : UnrestrictedRecord.Accept x y B) (hlen : p+d ≤ L)
    (hc : (∑ i, if part d x p i then (1:ℤ) else 0) =
      ∑ i, if part d y p i then (1:ℤ) else 0) :
    total (UnrestrictedRecord.records B (p+d)).events =
      total (UnrestrictedRecord.records B p).events := by
  let F (j : ℕ) := total (UnrestrictedRecord.records B (p+j)).events
  have h (i : Fin d) : F i.val - F (i.val+1) =
      (if part d x p i then (1:ℤ) else 0) - (if part d y p i then (1:ℤ) else 0) := by
    have hi : p+i.val < L := by omega
    have ht := UnrestrictedRecord.accept_net ha ⟨p+i.val,hi⟩
    simp only [part,extend,dite_eq_left hi,F,← Nat.add_assoc]
    dsimp only at ht
    omega
  have hz : (∑ i : Fin d, (F i.val - F (i.val+1))) = 0 := by
    simp_rw [h]
    rw [Finset.sum_sub_distrib,hc,sub_self]
  rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)), Finset.sum_range_sub'] at hz
  have he := (sub_eq_zero.mp hz).symm
  simpa only [F,Nat.add_zero] using he

theorem accept_pair {x y : Bits L} {B : Fin L → UnrestrictedRecord}
    {X : Physical d} {Y : Physical e} (hc : conserving X)
    (hsep : p+d ≤ u) (hlen : u+e ≤ L) (ha : UnrestrictedRecord.Accept x y B)
    (hn : (place L p X * place L u Y) y x ≠ 0)
    (j : Fin L) (hj : j ∈ pairExterior L p d u e) : total (B j).events = 0 := by
  rw [place_mul X Y hsep hlen] at hn
  split at hn
  case isFalse => exact (hn rfl).elim
  rename_i hoff
  have hout (i : Fin L) (hi : i.val+1 ≤ p ∨ u+e ≤ i.val+1) : total (B i).events = 0 := by
    apply UnrestrictedRecord.accept_exterior (a := p) (c := u+e-1) ha
      (fun k hk => hoff k (by omega)) i
    change i.val+1 ≤ p ∨ u+e-1 < i.val+1
    omega
  by_cases ho : j.val+1 ≤ p ∨ u+e ≤ j.val+1
  · exact hout j ho
  have hzero : total (UnrestrictedRecord.records B p).events = 0 := by
    cases p with
    | zero => rfl
    | succ m =>
      let k : Fin L := ⟨m,by omega⟩
      rw [show m+1 = k.val+1 from rfl,UnrestrictedRecord.records_succ]
      exact hout k (Or.inl le_rfl)
  have hstart := (current_across ha (show p+d ≤ L by omega)
    (hc _ _ (mul_ne_zero_iff.mp hn).1)).trans hzero
  have hmid (m : ℕ) (hm : p+d ≤ m) (hu : m ≤ u) :
      total (UnrestrictedRecord.records B m).events = 0 := by
    induction m, hm using Nat.le_induction with
    | base => exact hstart
    | succ m hm ih =>
      let k : Fin L := ⟨m,by omega⟩
      have he := UnrestrictedRecord.accept_net ha k
      rw [hoff k (by dsimp [k]; omega)] at he
      have hz := ih (by omega)
      dsimp only [k] at he
      omega
  change (j.val+1 ≤ p ∨ p+d ≤ j.val+1) ∧ (j.val+1 ≤ u ∨ u+e ≤ j.val+1) at hj
  rw [← UnrestrictedRecord.records_succ B j]
  exact hmid (j.val+1) (by omega) (by omega)

theorem physical_insert_pair (X : Physical d) (Y : Physical e)
    (hc : conserving X) (hsep : p+d ≤ u) (hlen : u+e ≤ L) (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ L) *
      (place L p X * place L u Y)) =
      ∫ B, UnrestrictedRecord.integrand b z Δ (place L p X * place L u Y) B
        ∂Measure.pi (law L p d u e) := by
  rw [UnrestrictedRecord.free_trace_insert,pair_restrict,
    ← integral_indicator (UnrestrictedRecord.measurable_balance_on _)]
  congr 1
  funext B
  by_cases h : ∀ j ∈ pairExterior L p d u e, total (B j).events = 0
  · exact (indicator_of_mem h _).symm
  rw [indicator_of_notMem h,UnrestrictedRecord.integrand]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : (place L p X * place L u Y) y x = 0
  · rw [hx,mul_zero]
  have hn : ¬UnrestrictedRecord.Accept x y B :=
    fun ha => h (accept_pair hc hsep hlen ha hx)
  simp [UnrestrictedRecord.amplitude,hn]

theorem spinWeight_integrable_pair (b z Δ : ℝ) (X : Physical (n+1)) (p d u e : ℕ)
    (y : Bits (n+1)) :
    Integrable (spinWeight b z Δ X y) (Measure.pi (law (n+1) p d u e)) := by
  rw [pair_restrict]
  exact (spinWeight_integrable_unrestricted b z Δ X y).restrict

/-- Trace of two separated insertions as a sum over initial spins and
an integral over the bond records. The intervals may be adjacent. -/
theorem trace_pair (X : Physical d) (Y : Physical e)
    (hc : conserving X) (hsep : p+d ≤ u) (hlen : u+e ≤ n+1) (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ (n+1)) *
      (place (n+1) p X * place (n+1) u Y)) =
      Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) *
        evaluate (law (n+1) p d u e)
          (spinWeight b z Δ (place (n+1) p X * place (n+1) u Y)) := by
  let M := place (n+1) p X * place (n+1) u Y
  rw [physical_insert_pair X Y hc hsep hlen,evaluate,
    ← integral_finsetSum _ (fun y _ => spinWeight_integrable_pair b z Δ M p d u e y),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun B => ?_)
  change UnrestrictedRecord.integrand b z Δ M B =
    Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) * ∑ y, spinWeight b z Δ M y B
  rw [UnrestrictedRecord.integrand,Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => sum_terminal b z Δ M y B

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
