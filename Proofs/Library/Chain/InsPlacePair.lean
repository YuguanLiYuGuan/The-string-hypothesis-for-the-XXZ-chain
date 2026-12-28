import InsPlace

/-! Two disjoint insertions. A nonzero term determines the intermediate
spin configuration uniquely. The balance on the bonds between the two
insertions follows by summing the local current identity over the first
interval. Only its matrix element needs the number conservation test. -/
noncomputable section
open MeasureTheory Set
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond
set_option maxHeartbeats 1600000

variable {L n d e p u : ℕ}

theorem placed_mul (X : Physical d) (Y : Physical e) (hsep : p+d ≤ u)
    (hlen : u+e < L) (y x : Bits L) :
    (placed L p X * placed L u Y) y x =
      if ∀ j : Fin L, (j.val ≤ p ∨ p+d < j.val) ∧ (j.val ≤ u ∨ u+e < j.val) → x j = y j
      then X (spins d y p) (spins d x p) * Y (spins e y u) (spins e x u)
      else 0 := by
  let P (j : Fin L) := j.val ≤ p ∨ p+d < j.val
  let Q (j : Fin L) := j.val ≤ u ∨ u+e < j.val
  let t : Bits L := fun j => if P j then y j else x j
  have ht (j : Fin L) (h : P j) : t j = y j := ite_eq_left h
  have he : (∀ j, Q j → x j = t j) ↔ ∀ j, P j ∧ Q j → x j = y j := by
    constructor
    · exact fun h j hj => (h j hj.2).trans (ht j hj.1)
    · intro h j hj
      by_cases hp : P j
      · exact (h j ⟨hp,hj⟩).trans (ht j hp).symm
      · exact (ite_eq_right hp).symm
  have hx : spins d t p = spins d x p := by
    funext j
    have hj : p+1+j.val < L := by omega
    simp only [spins,extend,dite_eq_left hj]
    exact ite_eq_right (show ¬ P ⟨p+1+j.val,hj⟩ by unfold P; dsimp; omega)
  have hy : spins e t u = spins e y u := by
    funext j
    have hj : u+1+j.val < L := by omega
    simp only [spins,extend,dite_eq_left hj]
    exact ht _ (Or.inr (by dsimp; omega))
  rw [Matrix.mul_apply,Finset.sum_eq_single t]
  · simp only [placed,Matrix.of_apply]
    rw [ite_eq_left ht,hx,hy]
    by_cases hq : ∀ j, Q j → x j = t j
    · rw [ite_eq_left hq,ite_eq_left (he.mp hq)]
    · rw [ite_eq_right hq,ite_eq_right (mt he.mpr hq),mul_zero]
  · intro w _ hn
    simp only [placed,Matrix.of_apply]
    by_cases hp : ∀ j, P j → w j = y j
    · by_cases hq : ∀ j, Q j → x j = w j
      · apply (hn _).elim
        funext j
        by_cases hj : P j
        · exact (hp j hj).trans (ht j hj).symm
        · have hj' : Q j := Or.inl (by unfold P at hj; omega)
          exact (hq j hj').symm.trans (ite_eq_right hj).symm
      · rw [ite_eq_right hq,mul_zero]
    · rw [ite_eq_right hp,zero_mul]
  · simp

def pairExterior (L p d u e : ℕ) : Set (Fin L) :=
  {j | (j.val ≤ p ∨ p+d ≤ j.val) ∧ (j.val ≤ u ∨ u+e ≤ j.val)}

theorem pair_restrict (L p d u e : ℕ) :
    Measure.pi (pairLaw L p d u e) = (UnrestrictedRecord.bonds L).restrict
      {B | ∀ j ∈ pairExterior L p d u e, total (B j).events = 0} := by
  rw [UnrestrictedRecord.bonds,UnrestrictedRecord.pi_restrict_balance (pairExterior L p d u e)]
  congr 1
  funext j
  by_cases h : j ∈ pairExterior L p d u e
  · rw [ite_eq_left h,pairLaw]
    change (j.val ≤ p ∨ p+d ≤ j.val) ∧ (j.val ≤ u ∨ u+e ≤ j.val) at h
    exact ite_eq_left h
  · rw [ite_eq_right h,pairLaw]
    change ¬ ((j.val ≤ p ∨ p+d ≤ j.val) ∧ (j.val ≤ u ∨ u+e ≤ j.val)) at h
    exact ite_eq_right h

/-- Summing the occupation changes cancels all interior currents. -/
theorem current_across {x y : Bits L} {B : Fin L → UnrestrictedRecord}
    (ha : UnrestrictedRecord.Accept x y B) (hlen : p+d < L)
    (hc : (∑ i, if spins d x p i then (1:ℤ) else 0) =
      ∑ i, if spins d y p i then (1:ℤ) else 0) :
    total (UnrestrictedRecord.records B (p+d+1)).events =
      total (UnrestrictedRecord.records B (p+1)).events := by
  let F (j : ℕ) := total (UnrestrictedRecord.records B (p+1+j)).events
  have h (i : Fin d) : F i.val - F (i.val+1) =
      (if spins d x p i then (1:ℤ) else 0) - (if spins d y p i then (1:ℤ) else 0) := by
    have hi : p+1+i.val < L := by omega
    have ht := UnrestrictedRecord.accept_net ha ⟨p+1+i.val,hi⟩
    simp only [spins,extend,dite_eq_left hi,F,← Nat.add_assoc]
    dsimp only at ht
    omega
  have hz : (∑ i : Fin d, (F i.val - F (i.val+1))) = 0 := by
    simp_rw [h]
    rw [Finset.sum_sub_distrib,hc,sub_self]
  rw [Fin.sum_univ_eq_sum_range (fun i => F i - F (i+1)), Finset.sum_range_sub'] at hz
  have he := (sub_eq_zero.mp hz).symm
  simpa only [F,Nat.add_zero,show p+1+d = p+d+1 by omega] using he

theorem accept_pair {x y : Bits L} {B : Fin L → UnrestrictedRecord}
    {X : Physical d} {Y : Physical e} (hc : conserving X)
    (hsep : p+d ≤ u) (hlen : u+e < L) (ha : UnrestrictedRecord.Accept x y B)
    (hn : (placed L p X * placed L u Y) y x ≠ 0)
    (j : Fin L) (hj : j ∈ pairExterior L p d u e) : total (B j).events = 0 := by
  rw [placed_mul X Y hsep hlen] at hn
  split at hn
  case isFalse => exact (hn rfl).elim
  rename_i hoff
  have hout (i : Fin L) (hi : i.val ≤ p ∨ u+e ≤ i.val) : total (B i).events = 0 := by
    apply UnrestrictedRecord.accept_exterior (a := p+1) (c := u+e) ha
      (fun k hk => hoff k (by omega)) i
    change i.val + 1 ≤ p+1 ∨ u+e < i.val + 1
    omega
  by_cases ho : j.val ≤ p ∨ u+e ≤ j.val
  · exact hout j ho
  have hzero : total (UnrestrictedRecord.records B (p+1)).events = 0 := by
    let k : Fin L := ⟨p,by omega⟩
    rw [show p+1 = k.val+1 from rfl,UnrestrictedRecord.records_succ]
    exact hout k (Or.inl le_rfl)
  have hstart := (current_across ha (show p+d < L by omega)
    (hc _ _ (mul_ne_zero_iff.mp hn).1)).trans hzero
  have hmid (m : ℕ) (hm : p+d ≤ m) (hu : m ≤ u) :
      total (UnrestrictedRecord.records B (m+1)).events = 0 := by
    induction m, hm using Nat.le_induction with
    | base => exact hstart
    | succ m hm ih =>
      let k : Fin L := ⟨m+1,by omega⟩
      have he := UnrestrictedRecord.accept_net ha k
      rw [hoff k (by dsimp [k]; omega)] at he
      have hz := ih (by omega)
      dsimp only [k] at he
      omega
  change (j.val ≤ p ∨ p+d ≤ j.val) ∧ (j.val ≤ u ∨ u+e ≤ j.val) at hj
  rw [← UnrestrictedRecord.records_succ B j]
  exact hmid j.val (by omega) (by omega)

theorem physical_insert_pair (X : Physical d) (Y : Physical e)
    (hc : conserving X) (hsep : p+d ≤ u) (hlen : u+e < L) (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ L) *
      (placed L p X * placed L u Y)) =
      ∫ B, UnrestrictedRecord.integrand b z Δ (placed L p X * placed L u Y) B
        ∂Measure.pi (pairLaw L p d u e) := by
  rw [UnrestrictedRecord.free_trace_insert,pair_restrict,
    ← integral_indicator (UnrestrictedRecord.measurable_balance_on _)]
  congr 1
  funext B
  by_cases h : ∀ j ∈ pairExterior L p d u e, total (B j).events = 0
  · exact (indicator_of_mem h _).symm
  rw [indicator_of_notMem h,UnrestrictedRecord.integrand]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : (placed L p X * placed L u Y) y x = 0
  · rw [hx,mul_zero]
  have hn : ¬UnrestrictedRecord.Accept x y B :=
    fun ha => h (accept_pair hc hsep hlen ha hx)
  simp [UnrestrictedRecord.amplitude,hn]

theorem spinWeight_integrable_pair (b z Δ : ℝ) (X : Physical (n+1)) (p d u e : ℕ)
    (y : Bits (n+1)) :
    Integrable (spinWeight b z Δ X y) (Measure.pi (pairLaw (n+1) p d u e)) := by
  rw [pair_restrict]
  exact (spinWeight_integrable_unrestricted b z Δ X y).restrict

/-- Trace of two separated insertions as a sum over initial spins and
an integral over the bond records. The intervals may be adjacent. -/
theorem trace_pair (X : Physical d) (Y : Physical e)
    (hc : conserving X) (hsep : p+d ≤ u) (hlen : u+e < n+1) (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ (n+1)) *
      (placed (n+1) p X * placed (n+1) u Y)) =
      Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) *
        evaluate (pairLaw (n+1) p d u e)
          (spinWeight b z Δ (placed (n+1) p X * placed (n+1) u Y)) := by
  let M := placed (n+1) p X * placed (n+1) u Y
  rw [physical_insert_pair X Y hc hsep hlen,evaluate,
    ← integral_finsetSum _ (fun y _ => spinWeight_integrable_pair b z Δ M p d u e y),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun B => ?_)
  change UnrestrictedRecord.integrand b z Δ M B =
    Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) * ∑ y, spinWeight b z Δ M y B
  rw [UnrestrictedRecord.integrand,Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => sum_terminal b z Δ M y B

#print axioms spinWeight_integrable_pair
#print axioms trace_pair
#print axioms placed_mul
#print axioms accept_pair
end XXZ.AnnalsGibbs.Original.Insertion
