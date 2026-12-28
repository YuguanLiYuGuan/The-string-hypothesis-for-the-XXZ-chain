import Kernel

/-! Deletion of two opposite events, thermal/03_gibbs.tex:53–62.
For each retained event we choose an open time interval on the side
that keeps the intermediate occupation in {0,1}. The construction is
by induction on the original list, without any perturbation of a
representative of an L² class. List.pairwise_ofFn, IsOpen.measure_pos,
MeasurableEmbedding.comap_apply and Measure.le_sum are from Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

namespace Deletion

/-- Ordered events in the time interval (a,1). -/
def ordered (a : ℝ) (B : Events) : Prop :=
  B.Pairwise (fun x y => x.1 < y.1) ∧ ∀ e ∈ B, e.1 ∈ Ioo a 1

/-- The input record B starts at occupation k and ends at j after
subtracting the current of the new record D. -/
def valid (a : ℝ) (B : Events) (k j : ℤ) (D : Events) : Prop :=
  ordered a D ∧ k + total B - total D = j ∧
    ∀ t, k + through B t - through D t ∈ Icc (0 : ℤ) 1

def eventsOf {n : ℕ} (σ : Fin n → Bool) (t : Fin n → ℝ) : Events :=
  List.ofFn (fun i => (t i, σ i))

/-- A fixed sign sequence with a nonempty open set of times. -/
def windows (a : ℝ) (B : Events) (k j : ℤ) (n : ℕ) : Prop :=
  ∃ (σ : Fin n → Bool) (U : Set (Fin n → ℝ)), IsOpen U ∧ U.Nonempty ∧
    ∀ t ∈ U, valid a B k j (eventsOf σ t)

variable {a c : ℝ} {e : ℝ × Bool} {B D : Events} {k j : ℤ} {n : ℕ}

theorem total_cons (e : ℝ × Bool) (B : Events) :
    total (e :: B) = sign e + total B := by simp [total]

theorem through_cons (e : ℝ × Bool) (B : Events) (t : ℝ) :
    through (e :: B) t = (if e.1 ≤ t then sign e else 0) + through B t := by
  by_cases h : e.1 ≤ t <;> simp [through, total, h]

theorem through_before (h : ordered a B) {t : ℝ} (ht : t ≤ a) : through B t = 0 := by
  have hz : B.filter (fun x => decide (x.1 ≤ t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [not_le.mpr (ht.trans_lt (h.2 x hx).1)]
  rw [through, hz]
  rfl

theorem ordered_weaken (h : ordered c B) (hac : a ≤ c) : ordered a B :=
  ⟨h.1,fun x hx => ⟨hac.trans_lt (h.2 x hx).1, (h.2 x hx).2⟩⟩

theorem ordered_cons (h : ordered a (e :: B)) :
    a < e.1 ∧ e.1 < 1 ∧ ordered e.1 B := by
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h.1
  have he := h.2 e (by simp)
  exact ⟨he.1,he.2,h₂,fun x hx => ⟨h₁ x hx, (h.2 x (List.mem_cons_of_mem _ hx)).2⟩⟩

/-- There is room for a copied event strictly between e and the tail. -/
theorem gap (h : ordered a B) (ha : a < 1) :
    ∃ c : ℝ, a < c ∧ c < 1 ∧ ordered c B := by
  cases B with
  | nil =>
    obtain ⟨c,hc,hc'⟩ := exists_between ha
    exact ⟨c,hc,hc',by simp [ordered]⟩
  | cons e B =>
    obtain ⟨he,he',ht⟩ := ordered_cons h
    obtain ⟨c,hc,hc'⟩ := exists_between he
    refine ⟨c,hc,hc'.trans he',h.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hc',he'⟩
    · exact ⟨hc'.trans (ht.2 x hx).1,(ht.2 x hx).2⟩

theorem skip (h : ordered a (e :: B)) (hk : k ∈ Icc (0 : ℤ) 1)
    (hw : windows e.1 B (k + sign e) j n) : windows a (e :: B) k j n := by
  obtain ⟨he,_,ht⟩ := ordered_cons h
  obtain ⟨σ,U,ho,hu,hv⟩ := hw
  refine ⟨σ,U,ho,hu,fun t ht' => ?_⟩
  obtain ⟨hd,hn,hh⟩ := hv t ht'
  refine ⟨ordered_weaken hd he.le,by rw [total_cons]; omega,fun u => ?_⟩
  rw [through_cons]
  split
  · rw [← add_assoc]
    exact hh u
  · rename_i hn'
    have hu' := (not_le.mp hn').le
    simpa only [through_before ht hu', through_before hd hu', add_zero, sub_zero] using hk

/-- If B acts first the intermediate change is +sign e. If D acts first
the change is −sign e. Exactly one direction is needed. -/
theorem choose_side (ha : a < e.1) (hc : e.1 < c) (hk : k ∈ Icc (0 : ℤ) 1) :
    ∃ V : Set ℝ, IsOpen V ∧ V.Nonempty ∧
      ∀ y ∈ V, a < y ∧ y < c ∧ ∀ t : ℝ,
        k + (if e.1 ≤ t then sign e else 0) - (if y ≤ t then sign e else 0) ∈ Icc (0:ℤ) 1 := by
  by_cases hp : k + sign e ∈ Icc (0 : ℤ) 1
  · refine ⟨Ioo e.1 c,isOpen_Ioo,nonempty_Ioo.mpr hc,fun y hy =>
      ⟨ha.trans hy.1,hy.2,fun t => ?_⟩⟩
    by_cases hyt : y ≤ t
    · rw [ite_eq_left (hy.1.le.trans hyt),ite_eq_left hyt,add_sub_cancel_right]
      exact hk
    · rw [ite_eq_right hyt,sub_zero]
      split
      · exact hp
      · simpa only [add_zero] using hk
  · have hm : k - sign e ∈ Icc (0 : ℤ) 1 := by
      have hs : sign e = 1 ∨ sign e = -1 := by unfold sign; split <;> simp
      simp only [mem_Icc] at hk hp ⊢
      omega
    refine ⟨Ioo a e.1,isOpen_Ioo,nonempty_Ioo.mpr ha,fun y hy =>
      ⟨hy.1,hy.2.trans hc,fun t => ?_⟩⟩
    by_cases het : e.1 ≤ t
    · rw [ite_eq_left het,ite_eq_left (hy.2.le.trans het),add_sub_cancel_right]
      exact hk
    · rw [ite_eq_right het,add_zero]
      split
      · exact hm
      · simpa only [sub_zero] using hk

theorem copy_valid (hB : ordered c B) (hc : c < 1) (he : e.1 < c)
    (hd : valid c B k j D) {y : ℝ} (hay : a < y) (hy : y < c)
    (hy' : ∀ t : ℝ, k + (if e.1 ≤ t then sign e else 0) -
      (if y ≤ t then sign e else 0) ∈ Icc (0 : ℤ) 1) :
    valid a (e :: B) k j ((y,e.2) :: D) := by
  obtain ⟨ho,hn,ht⟩ := hd
  have hs : sign (y,e.2) = sign e := rfl
  refine ⟨⟨List.pairwise_cons.mpr ⟨fun x hx => hy.trans (ho.2 x hx).1,ho.1⟩,?_⟩,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hay,hy.trans hc⟩
    · exact (ordered_weaken ho (hay.trans hy).le).2 x hx
  · rw [total_cons,total_cons,hs]
    omega
  · intro t
    rw [through_cons,through_cons,hs]
    by_cases h : t ≤ c
    · rw [through_before hB h,through_before ho h,add_zero,add_zero]
      exact hy' t
    · have hct := (not_le.mp h).le
      rw [ite_eq_left (he.le.trans hct),ite_eq_left (hy.le.trans hct)]
      have h' := ht t
      simp only [mem_Icc] at h' ⊢
      omega

/-- Prepending a freely chosen time in V preserves openness. -/
theorem copy (ha : a < e.1) (he : e.1 < c) (hc : c < 1) (hB : ordered c B)
    (hk : k ∈ Icc (0 : ℤ) 1) (hw : windows c B k j n) :
    windows a (e :: B) k j (n+1) := by
  obtain ⟨V,hov,hv,hy⟩ := choose_side ha he hk
  obtain ⟨σ,U,hou,hu,ht⟩ := hw
  let tail := fun t : Fin (n+1) → ℝ => fun i : Fin n => t i.succ
  have hcont : Continuous tail := continuous_pi fun i => continuous_apply i.succ
  refine ⟨Fin.cons e.2 σ, (fun t : Fin (n+1) → ℝ => t 0) ⁻¹' V ∩ tail ⁻¹' U,
    (hov.preimage (continuous_apply 0)).inter (hou.preimage hcont),?_,?_⟩
  · obtain ⟨y,hyo⟩ := hv
    obtain ⟨t,hto⟩ := hu
    refine ⟨Fin.cons y t,?_⟩
    simp [tail,hyo,hto]
  · intro t ht'
    obtain ⟨hay,hc',hty⟩ := hy (t 0) ht'.1
    have ht'' := ht (tail t) ht'.2
    have hlist : eventsOf (Fin.cons e.2 σ) t = (t 0,e.2) :: eventsOf σ (tail t) := by
      simp [eventsOf,List.ofFn_succ,tail]
    rw [hlist]
    exact copy_valid hB hc he ht'' hay hc' hty

theorem copy_all (h : ordered a B) (hk : k ∈ Icc (0 : ℤ) 1) :
    windows a B k k B.length := by
  induction B generalizing a with
  | nil =>
    refine ⟨fun _ => false,univ,isOpen_univ,univ_nonempty,fun t _ => ?_⟩
    simpa [valid,eventsOf,ordered,total,through] using hk
  | cons e B ih =>
    obtain ⟨ha,he,ht⟩ := ordered_cons h
    obtain ⟨c,hc,hc',ht'⟩ := gap ht he
    exact copy ha hc hc' ht' hk (ih ht')

/-- A negative total when k = 1 guarantees a negative event, and likewise
for k = 0. Copy events only until the first event which returns k to 1 − k. -/
theorem skip_opposite (h : ordered a B)
    (htot : (k = 1 ∧ total B < 0) ∨ (k = 0 ∧ 0 < total B)) :
    ∃ n, n + 1 = B.length ∧ windows a B k (1-k) n := by
  induction B generalizing a with
  | nil => simp [total] at htot
  | cons e B ih =>
    have hk : k ∈ Icc (0 : ℤ) 1 := by rw [mem_Icc]; omega
    obtain ⟨ha,he,ht⟩ := ordered_cons h
    by_cases hflip : k + sign e = 1 - k
    · refine ⟨B.length,rfl,skip h hk ?_⟩
      rw [hflip]
      exact copy_all ht (by rw [mem_Icc]; omega)
    · have h' : (k = 1 ∧ total B < 0) ∨ (k = 0 ∧ 0 < total B) := by
        rw [total_cons] at htot
        have hs : sign e = 1 ∨ sign e = -1 := by unfold sign; split <;> simp
        omega
      obtain ⟨c,hc,hc',ht'⟩ := gap ht he
      obtain ⟨m,hm,hw⟩ := ih ht' h'
      exact ⟨m+1,by simp [hm],copy ha hc hc' ht' hk hw⟩

/-- Remove the first event and first opposite event. In particular, the
number of copied events is exactly two less than the original length. -/
theorem remove_pair (B : Record) (hne : B ≠ empty) :
    ∃ (l : Bool) (n : ℕ), n + 2 = B.events.length ∧
      windows 0 B.events (if l then 1 else 0) (if l then 1 else 0) n := by
  have h : ordered 0 B.events := ⟨B.increasing,B.times⟩
  have hb := B.balanced
  cases hB : B.events with
  | nil =>
    apply False.elim
    apply hne
    cases B
    simp_all [empty]
  | cons e B' =>
    rw [hB] at h hb
    rw [total_cons] at hb
    let k : ℤ := if e.2 then 1 else 0
    have htot : (k = 1 ∧ total B' < 0) ∨ (k = 0 ∧ 0 < total B') := by
      cases hs : e.2 <;> simp [k,sign,hs] at hb ⊢ <;> omega
    obtain ⟨n,hn,hw⟩ := skip_opposite (ordered_cons h).2.2 htot
    refine ⟨!e.2,n,by simp [hn],skip h ?_ ?_⟩
    · split <;> simp
    · have ha : (if !e.2 then 1 else 0 : ℤ) = 1-k := by cases hs : e.2 <;> simp [hs,k]
      have hc : 1-k + sign e = k := by cases hs : e.2 <;> simp [hs,k,sign]
      rw [ha,hc]
      exact hw

/-- A nonempty open set of ordered times for fixed signs gives positive
path measure. For length zero the measure uses the empty atom directly. -/
theorem open_times_pos {S : Set Record} (hS : MeasurableSet S)
    (σ : Fin n → Bool) (U : Set (Fin n → ℝ)) (ho : IsOpen U) (hu : U.Nonempty)
    (hs : U ⊆ simplex σ)
    (hf : ∀ t : simplex σ, t.val ∈ U → fromTimes σ t ∈ S) :
    0 < pathMeasure S := by
  cases n with
  | zero =>
    obtain ⟨t,ht⟩ := hu
    have he : fromTimes σ ⟨t,hs ht⟩ = empty := by simp [fromTimes,empty]
    have hmem : empty ∈ S := he ▸ hf ⟨t,hs ht⟩ ht
    refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.mpr hmem))
    rw [empty_mass]
    exact one_pos
  | succ m =>
    let M (r : ℕ) (η : Fin (r+1) → Bool) : Measure Record :=
      (volume.comap (Subtype.val : simplex η → Fin (r+1) → ℝ)).map (fromTimes η)
    have hle : M m σ ≤ pathMeasure := by
      rw [pathMeasure]
      apply Measure.le_add_left
      exact (Measure.le_sum (M m) σ).trans
        (Measure.le_sum (fun r => Measure.sum (M r)) m)
    refine lt_of_lt_of_le ?_ (hle S)
    unfold M
    rw [Measure.map_apply (measurable_times σ) hS,
      (MeasurableEmbedding.subtype_coe (measurable_simplex σ)).comap_apply]
    refine (ho.measure_pos volume hu).trans_le (measure_mono ?_)
    intro t ht
    exact ⟨⟨t,hs ht⟩,hf ⟨t,hs ht⟩ ht,rfl⟩

theorem pair_pos (B : Record) {l : Bool} (hn : n + 2 = B.events.length)
    (hw : windows 0 B.events (if l then 1 else 0) (if l then 1 else 0) n) :
    0 < pathMeasure {D | admissible B D l ∧ D.events.length + 2 = B.events.length} := by
  have hl : MeasurableSet {D | admissible B D l} :=
    (measurable_const.prodMk (measurable_id.prodMk measurable_const) :
      Measurable (fun D : Record => (B,D,l))) legal_measurable
  have hm : MeasurableSet {D : Record | D.events.length + 2 = B.events.length} :=
    (length_measurable.add_const 2) (measurableSet_singleton B.events.length)
  obtain ⟨σ,U,ho,hu,h⟩ := hw
  refine open_times_pos (hl.inter hm) σ U ho hu ?_ ?_
  · intro t ht
    obtain ⟨hd,he,_⟩ := h t ht
    have h₁ := List.pairwise_ofFn.mp hd.1
    have h₂ := List.forall_mem_ofFn_iff.mp hd.2
    refine ⟨h₁,h₂,?_⟩
    rw [B.balanced] at he
    change total (eventsOf σ t) = 0
    omega
  · intro t ht
    refine ⟨fun u _ => (h t.val ht).2.2 u,?_⟩
    simpa only [fromTimes,List.length_ofFn] using hn

end Deletion

/-- A positive-measure set of admissible successors obtained by deleting
two opposite events and moving each remaining time in an open interval. -/
theorem delete_two_events (B : Record) (hne : B ≠ empty) :
    ∃ l : Bool, 0 < pathMeasure
      {D | admissible B D l ∧ D.events.length + 2 = B.events.length} := by
  obtain ⟨l,n,hn,h⟩ := Deletion.remove_pair B hne
  exact ⟨l,Deletion.pair_pos B hn h⟩

theorem delete_record (B : Record) (hne : B ≠ empty) :
    ∃ l : Bool, 0 < pathMeasure
      {D | admissible B D l ∧ D.events.length < B.events.length} := by
  obtain ⟨l,hl⟩ := delete_two_events B hne
  refine ⟨l,hl.trans_le (measure_mono ?_)⟩
  rintro D ⟨had,hlen⟩
  exact ⟨had,by omega⟩

end XXZ.AnnalsGibbs.Original
end
