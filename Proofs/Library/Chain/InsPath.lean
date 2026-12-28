import InteriorMoment
import Path

/-! Local path formulas when the two boundary spins of a matrix element
may differ. Adapted from the project Path.lean without assuming zero flux.
The test at t=1 now determines the output bit. -/
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord

theorem length_measurable : Measurable (fun B : UnrestrictedRecord => B.events.length) :=
  measurable_fst.comp (comap_measurable code)

def event (B : UnrestrictedRecord) (i : ℕ) := (code B).2 i

theorem event_measurable (i : ℕ) : Measurable (fun B => event B i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp (comap_measurable code))

def emitted (t : ℝ) (e : ℝ × Bool) : ℤ := if e.1 ≤ t then sign e else 0

private theorem sum_events (B : Events) (t : ℝ) :
    through B t = (B.map (emitted t)).sum := by
  induction B with
  | nil => simp [through,total]
  | cons e B ih =>
    unfold through total at *
    by_cases h : e.1 ≤ t <;> simp [h, emitted, ih]

theorem through_sum (B : UnrestrictedRecord) (t : ℝ) :
    through B.events t = ∑ i ∈ Finset.range B.events.length, emitted t (event B i) := by
  rw [sum_events, ← Fin.sum_univ_eq_sum_range]
  have h : List.ofFn (fun i : Fin B.events.length => emitted t (event B i)) =
      B.events.map (emitted t) := by
    apply List.ext_getElem <;> simp [event,code]
  rw [← h, List.sum_ofFn]

theorem measurable_through :
    Measurable (fun p : UnrestrictedRecord × ℝ => through p.1.events p.2) := by
  let f (n : ℕ) (p : UnrestrictedRecord × ℝ) :=
    ∑ i ∈ Finset.range n, emitted p.2 (event p.1 i)
  have h : Measurable (Function.uncurry f) := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun p : UnrestrictedRecord × ℝ => ∑ i ∈ Finset.range n, emitted p.2 (event p.1 i))
    apply Finset.measurable_fun_sum
    intro i _
    have he : Measurable (fun p : UnrestrictedRecord × ℝ => event p.1 i) := (event_measurable i).comp measurable_fst
    exact Measurable.ite (measurableSet_le he.fst measurable_snd)
      ((measurable_of_countable (fun b : Bool => if b then (1:ℤ) else -1)).comp he.snd)
      measurable_const
  simp_rw [through_sum]
  exact h.comp ((length_measurable.comp measurable_fst).prodMk measurable_id)

abbrev Triple := UnrestrictedRecord × UnrestrictedRecord × Bool
def atTime (s : Triple) (t : ℝ) : ℤ :=
  (if s.2.2 then 1 else 0) + through s.1.events t - through s.2.1.events t

def legal (s : Triple) := ∀ t ∈ Icc (0:ℝ) 1, atTime s t ∈ Icc 0 1

theorem atTime_measurable {X : Type*} [MeasurableSpace X]
    {s : X → Triple} {t : X → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable fun x => atTime (s x) (t x) :=
  (((measurable_of_countable (fun b : Bool => if b then (1:ℤ) else 0)).comp hs.snd.snd).add
    (measurable_through.comp (hs.fst.prodMk ht))).sub
      (measurable_through.comp (hs.snd.fst.prodMk ht))

private theorem agree_through (B : Events) {t u : ℝ}
    (h : ∀ e ∈ B, e.1 ≤ t ↔ e.1 ≤ u) : through B t = through B u := by
  unfold through
  congr 1
  exact List.filter_congr (fun e he => by simp [h e he])

theorem legal_iff (s : Triple) : legal s ↔
    (atTime s 0 ∈ Icc 0 1) ∧
    (∀ i, atTime s (event s.1 i).1 ∈ Icc 0 1) ∧
    (∀ i, atTime s (event s.2.1 i).1 ∈ Icc 0 1) := by
  have ev (B : UnrestrictedRecord) (i : ℕ) : (event B i).1 ∈ Icc (0:ℝ) 1 := by
    by_cases hi : i < B.events.length
    · simpa [event,code,List.getElem?_eq_getElem hi] using
        Ioo_subset_Icc_self (B.times _ (List.getElem_mem hi))
    · simp [event,code,List.getElem?_eq_none (not_lt.mp hi)]
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i => h _ (ev _ i), fun i => h _ (ev _ i)⟩
  rintro ⟨h0,h1,h2⟩ t ht
  let T := insert (0:ℝ) ((s.1.events ++ s.2.1.events).map Prod.fst).toFinset
  let S := T.filter (· ≤ t)
  have hz : (0:ℝ) ∈ S := Finset.mem_filter.mpr ⟨by simp [T], ht.1⟩
  let u := S.max' ⟨_,hz⟩
  have hu := Finset.mem_filter.mp (S.max'_mem ⟨_,hz⟩)
  have hg (B : UnrestrictedRecord) (H : B = s.1 ∨ B = s.2.1) :
      through B.events t = through B.events u := by
    apply agree_through
    intro e he
    refine ⟨fun h => Finset.le_max' S _ (Finset.mem_filter.mpr ⟨?_,h⟩),
      fun h => le_trans h hu.2⟩
    apply Finset.mem_insert_of_mem
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_append.mpr
      (by rcases H with rfl|rfl; exact .inl he; exact .inr he),rfl⟩)
  change atTime s t ∈ _
  unfold atTime
  rw [hg s.1 (.inl rfl),hg s.2.1 (.inr rfl)]
  change atTime s u ∈ _
  have hh (B : UnrestrictedRecord) (h : ∀ i, atTime s (event B i).1 ∈ Icc 0 1)
      (e : ℝ × Bool) (he : e ∈ B.events) : atTime s e.1 ∈ Icc 0 1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
    simpa [event,code,List.getElem?_eq_getElem hi] using h i
  change u ∈ T ∧ u ≤ t at hu
  rcases Finset.mem_insert.mp hu.1 with h|h
  · exact h.symm ▸ h0
  obtain ⟨e,he,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  rw [← heq]
  exact (List.mem_append.mp he).elim (hh s.1 h1 e) (hh s.2.1 h2 e)

theorem legal_measurable : MeasurableSet {s | legal s} := by
  simp only [legal_iff, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ((atTime_measurable measurable_id measurable_const)
    measurableSet_Icc) (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun i => (atTime_measurable measurable_id
      ((event_measurable i).comp measurable_fst).fst) measurableSet_Icc
  · exact MeasurableSet.iInter fun i => (atTime_measurable measurable_id
      ((event_measurable i).comp measurable_snd.fst).fst) measurableSet_Icc

def interaction (s t : Triple) : ℝ :=
  ∫ u in Set.Icc (0:ℝ) 1, ((atTime s u : ℝ) - (atTime t u : ℝ))^2

theorem interaction_measurable : Measurable (Function.uncurry interaction) := by
  have h : Measurable (fun p : (Triple × Triple) × ℝ =>
      ((atTime p.1.1 p.2 : ℝ) - (atTime p.1.2 p.2 : ℝ))^2) :=
    by
      have c := (measurable_of_countable (fun j : ℤ => (j : ℝ)))
      exact ((c.comp (atTime_measurable measurable_fst.fst measurable_snd)).sub
        (c.comp (atTime_measurable measurable_fst.snd measurable_snd))).pow_const 2
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc (0:ℝ) 1))).measurable

theorem interaction_range {s t : Triple} (hs : legal s) (ht : legal t) :
    interaction s t ∈ Icc (0:ℝ) 1 := by
  have h (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      ‖((atTime s u : ℝ) - (atTime t u : ℝ))^2‖ ≤ 1 := by
    have ha : atTime s u ∈ Icc 0 1 := hs u hu
    have hb : atTime t u ∈ Icc 0 1 := ht u hu
    rw [norm_pow,Real.norm_eq_abs]
    have hl : |(atTime s u : ℝ) - atTime t u| ≤ 1 := by
      rw [abs_le]
      simp only [mem_Icc] at ha hb
      constructor <;> exact_mod_cast (by omega : _)
    nlinarith [abs_nonneg ((atTime s u : ℝ) - atTime t u)]
  constructor
  · exact integral_nonneg fun _ => sq_nonneg _
  · unfold interaction
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_setIntegral_le_of_norm_le_const (by simp) h) ?_
    simp [measureReal_def,Real.volume_Icc]

def lift (s : Original.Triple) : Triple := (ofBalanced s.1,ofBalanced s.2.1,s.2.2)

theorem lift_measurable : Measurable lift :=
  (measurable_ofBalanced.comp measurable_fst).prodMk
    ((measurable_ofBalanced.comp measurable_snd.fst).prodMk measurable_snd.snd)

theorem legal_lift (s : Original.Triple) : legal (lift s) ↔ Original.legal s := Iff.rfl

theorem interaction_lift (s t : Original.Triple) :
    interaction (lift s) (lift t) = Original.interaction s t := rfl

def terminal (s : Triple) := decide (atTime s 1 = 1)

theorem terminal_measurable : Measurable terminal :=
  (measurable_of_countable (fun u : ℤ => decide (u = 1))).comp
    (atTime_measurable measurable_id measurable_const)

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
