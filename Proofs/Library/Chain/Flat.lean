import FlatIntegral
import FlatWeight

/-! Expand the recursively defined grade on n further sites, then impose the
left boundary at the initial site. The last record is counted because the
right boundary weight vanishes unless its length is zero. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {n : ℕ}

private def rowSites (s : Triple) (x : Bits n) (B : Fin n → Record) :
    Fin (n+1) → Triple :=
  Fin.cons s (fun j => ((Fin.cons s.2.1 B : Fin (n+1) → Record) j.castSucc, B j, x j))

private theorem rowSites_zero (s : Triple) (x : Bits n) (B : Fin n → Record) :
    rowSites s x B 0 = s := by simp [rowSites]

private theorem rowSites_cons (s : Triple) (i : Bool) (A : Record)
    (x : Bits n) (B : Fin n → Record) (j : Fin (n+1)) :
    rowSites s (Fin.cons i x) (Fin.cons A B) j.succ =
      rowSites (s.2.1,A,i) x B j := by
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [rowSites, Fin.castSucc_succ]

private theorem rowSites_measurable (s : Triple) (x : Bits n) (i : Fin (n+1)) :
    Measurable (fun B => rowSites s x B i) := by
  have hm (j : Fin (n+1)) : Measurable (fun B : Fin n → Record => (Fin.cons s.2.1 B : Fin (n+1) → Record) j) := by
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cons_zero]
      exact measurable_const
    · simp only [Fin.cons_succ]
      exact measurable_pi_apply _
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [rowSites_zero]
    exact measurable_const
  · simp only [rowSites, Fin.cons_succ]
    exact (hm j.castSucc).prodMk ((measurable_pi_apply j).prodMk measurable_const)

private def flatTail (b Δ z : ℝ) (k : ℕ) (s : Triple) (x : Bits n)
    (B : Fin n → Record) : ℝ≥0∞ :=
  if width s + (∑ i, (B i).events.length) = k then
    ENNReal.ofReal ((∏ j : Fin n, rate b Δ z (rowSites s x B j.castSucc)
      (rowSites s x B j.succ)) * rightWeight (rowSites s x B (Fin.last n)))
  else 0

private theorem flatTail_measurable (b Δ z : ℝ) (k : ℕ) (s : Triple) (x : Bits n) :
    Measurable (flatTail b Δ z k s x) := by
  have hp : Measurable (fun B : Fin n → Record =>
      ∏ j : Fin n, rate b Δ z (rowSites s x B j.castSucc) (rowSites s x B j.succ)) := by
    apply Finset.measurable_fun_prod
    exact fun j _ => rate_pair_measurable b Δ z (rowSites_measurable s x j.castSucc)
      (rowSites_measurable s x j.succ)
  have hr := right_measurable.comp (rowSites_measurable s x (Fin.last n))
  have hk := (measurable_const (a := width s)).add (eventCount_measurable n)
  exact Measurable.ite (hk (measurableSet_singleton k)) (hp.mul hr).ennreal_ofReal measurable_const

private theorem flatTail_cons (b Δ z : ℝ) (k : ℕ) (s : Triple) (i : Bool) (A : Record)
    (x : Bits n) (B : Fin n → Record) :
    flatTail b Δ z k s (Fin.cons i x) (Fin.cons A B) =
      if width s ≤ k then ENNReal.ofReal (rate b Δ z s (s.2.1,A,i)) *
        flatTail b Δ z (k - width s) (s.2.1,A,i) x B
      else 0 := by
  rw [flatTail, Fin.sum_univ_succ, Fin.prod_univ_succ, ← Fin.succ_last]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Fin.castSucc_succ,
    rowSites_zero, rowSites_cons]
  by_cases hk : width s ≤ k
  · rw [ite_eq_left hk, flatTail, show width (s.2.1,A,i) = A.events.length from rfl]
    have he (a : ℕ) : width s + a = k ↔ a = k - width s := by omega
    simp only [he]
    split
    · rw [mul_assoc, ENNReal.ofReal_mul (rate_nonneg _ _ _ _ _)]
    · rw [mul_zero]
  · rw [ite_eq_right hk, ite_eq_right (by omega)]

private theorem grade_flatTail (b Δ z : ℝ) (k : ℕ) (s : Triple) :
    grade b Δ z n k s = sumPaths (n := n) (flatTail b Δ z k s) := by
  induction n generalizing k s with
  | zero =>
    rw [grade, sumPaths_zero, flatTail]
    have he : Fin.last 0 = 0 := rfl
    by_cases h : s.2.1 = empty
    · simp [he, rowSites_zero, width, h, empty, eq_comm]
    · simp [he, rowSites_zero, rightWeight, h]
  | succ n ih =>
    rw [grade, sumPaths_succ _ (flatTail_measurable _ _ _ _ _)]
    by_cases hk : width s ≤ k
    · rw [ite_eq_left hk]
      have hs : Measurable (fun q : Record × Bool => (s.2.1,q)) :=
        measurable_const.prodMk measurable_id
      have hm : Measurable (fun q : Record × Bool => ENNReal.ofReal (rate b Δ z s (s.2.1,q)) *
          grade b Δ z n (k - width s) (s.2.1,q)) :=
        (rate_pair_measurable b Δ z (measurable_const (a := s)) hs).ennreal_ofReal.mul
        ((grade_measurable b Δ z n (k - width s)).comp hs)
      rw [tailLaw_lintegral _ hm]
      refine Finset.sum_congr rfl fun i _ => lintegral_congr fun A => ?_
      simp only [flatTail_cons, ite_eq_left hk, sumPaths_const_mul _ ENNReal.ofReal_ne_top, ih]
    · simp [hk,flatTail_cons,sumPaths]

private theorem recordSite_cons (i : Bool) (A : Record) (x : Bits n) (B : Fin n → Record)
    (j : Fin (n+1)) :
    recordSite (Fin.cons i x) (records (Fin.cons A B : Fin (n+1) → Record)) j =
      rowSites (empty,A,i) x B j := by
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [recordSite, records_succ, rowSites_zero]
    simp
  · rw [recordSite, records_succ, show l.succ.val = l.castSucc.val+1 from rfl, records_succ]
    simp [rowSites]

private theorem flatWeight_cons (b Δ z : ℝ) (k : ℕ) (i : Bool) (A : Record)
    (x : Bits n) (B : Fin n → Record) :
    flatWeight b Δ z k (Fin.cons i x) (Fin.cons A B) =
      ENNReal.ofReal (Real.exp (-z * ((n+1:ℕ):ℝ) / 2)) *
      (ENNReal.ofReal (leftWeight b z (empty,A,i)) * flatTail b Δ z k (empty,A,i) x B) := by
  rw [flatWeight, Fin.sum_univ_succ, Fin.prod_univ_succ, flatTail]
  simp only [Fin.cons_zero, Fin.cons_succ, siteFactor, Fin.cases_zero, Fin.cases_succ,
    recordSite_cons, rowSites_zero, show width (empty,A,i) = A.events.length from rfl]
  split
  · rw [mul_assoc, mul_assoc (leftWeight b z _), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (leftWeight_nonneg _ _ _)]
  · rw [mul_zero, mul_zero]

/-- The transfer integral at fixed order equals the integral over all outgoing
bond records, summed over the initial occupations. The right endpoint is
empty on the support, as shown by flatWeight_support. -/
theorem pathGrade_flat (b Δ z : ℝ) (n k : ℕ) :
    pathGrade b Δ z n k = ∑ x : Bits (n+1),
      ∫⁻ B, flatWeight b Δ z k x B ∂Measure.pi (fun _ => pathMeasure) := by
  change pathGrade b Δ z n k = sumPaths (n := n+1) (flatWeight b Δ z k)
  rw [pathGrade, siteLaw_lintegral_left _ _ _ (grade_measurable b Δ z n k), Finset.mul_sum,
    sumPaths_succ _ (flatWeight_measurable b Δ z k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun A => ?_
  simp only [flatWeight_cons, sumPaths_const_mul _ ENNReal.ofReal_ne_top, grade_flatTail]

end XXZ.AnnalsGibbs.Original
