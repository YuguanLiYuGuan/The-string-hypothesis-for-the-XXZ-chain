import ProductWeight

/-! The finite-chain integrand at fixed total event count. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {L n : ℕ}

/-- The left boundary is empty. The outgoing record of site i is B i.
The right boundary condition will be imposed by rightWeight. -/
def records (B : Fin L → Record) : ℕ → Record
  | 0 => empty
  | m+1 => if h : m < L then B ⟨m,h⟩ else empty

@[simp] theorem records_zero (B : Fin L → Record) : records B 0 = empty := rfl

@[simp] theorem records_succ (B : Fin L → Record) (i : Fin L) :
    records B (i.val+1) = B i := by simp [records, i.isLt]

theorem records_measurable (L m : ℕ) :
    Measurable (fun B : Fin L → Record => records B m) := by
  cases m with
  | zero => exact measurable_const
  | succ m =>
    by_cases h : m < L
    · simp only [records, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [records, dite_eq_right h]
      exact measurable_const

theorem recordSite_measurable (x : Bits L) (i : Fin L) :
    Measurable (fun B : Fin L → Record => recordSite x (records B) i) :=
  (records_measurable L _).prodMk ((records_measurable L _).prodMk measurable_const)

theorem rate_pair_measurable {X : Type*} [MeasurableSpace X] (b Δ z : ℝ)
    {f g : X → Triple} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => rate b Δ z (f x) (g x)) := by
  simpa only [Function.comp_def, Function.uncurry] using
    (rate_measurable b Δ z).comp (hf.prodMk hg)

theorem siteFactor_measurable (b Δ z : ℝ) (x : Bits (n+1)) (i : Fin (n+1)) :
    Measurable (fun B : Fin (n+1) → Record => siteFactor x (records B) b Δ z i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [siteFactor, Fin.cases_zero]
    exact (left_measurable b z).comp (recordSite_measurable x 0)
  · simp only [siteFactor, Fin.cases_succ]
    exact rate_pair_measurable b Δ z (recordSite_measurable x j.castSucc)
      (recordSite_measurable x j.succ)

theorem eventCount_measurable (L : ℕ) :
    Measurable (fun B : Fin L → Record => ∑ i, (B i).events.length) := by
  apply Finset.measurable_fun_sum
  exact fun i _ => length_measurable.comp (measurable_pi_apply i)

def flatWeight (b Δ z : ℝ) (k : ℕ) (x : Bits (n+1)) (B : Fin (n+1) → Record) : ℝ≥0∞ :=
  if (∑ i, (B i).events.length) = k then
    ENNReal.ofReal (Real.exp (-z * ((n+1:ℕ):ℝ) / 2) *
      (∏ i, siteFactor x (records B) b Δ z i) *
        rightWeight (recordSite x (records B) (Fin.last n)))
  else 0

theorem flatWeight_measurable (b Δ z : ℝ) (k : ℕ) (x : Bits (n+1)) :
    Measurable (flatWeight b Δ z k x) := by
  have hp : Measurable (fun B : Fin (n+1) → Record =>
      ∏ i, siteFactor x (records B) b Δ z i) := by
    apply Finset.measurable_fun_prod
    exact fun i _ => siteFactor_measurable b Δ z x i
  have hr := right_measurable.comp (recordSite_measurable x (Fin.last n))
  exact Measurable.ite ((eventCount_measurable (n+1)) (measurableSet_singleton k))
    (((measurable_const.mul hp).mul hr).ennreal_ofReal) measurable_const

theorem flatWeight_support (b Δ z : ℝ) (k : ℕ) (x : Bits (n+1)) (B : Fin (n+1) → Record)
    (h : flatWeight b Δ z k x B ≠ 0) :
    (∑ i, (B i).events.length) = k ∧ (∀ i, legal (recordSite x (records B) i)) ∧
      B (Fin.last n) = empty := by
  have hk : (∑ i, (B i).events.length) = k := by
    by_contra he
    simp [flatWeight,he] at h
  rw [flatWeight, ite_eq_left hk] at h
  refine ⟨hk, fun i => ?_, ?_⟩
  · by_contra hi
    have hz : siteFactor x (records B) b Δ z i = 0 := by
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        simp [siteFactor,leftWeight,hi]
      · intro hi
        simp [siteFactor,rate,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, zero_mul,
      ENNReal.ofReal_zero] at h
    exact h rfl
  · by_contra he
    have hr : (recordSite x (records B) (Fin.last n)).2.1 ≠ empty := by
      change records B ((Fin.last n).val+1) ≠ empty
      rwa [records_succ]
    simp [rightWeight,hr] at h

end XXZ.AnnalsGibbs.Original
