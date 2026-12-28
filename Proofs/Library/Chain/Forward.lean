import Reach

/-! Reaching a nonzero nonnegative function from the empty record.

Exchanging the two records and complementing the occupation converts
a shorter successor into a shorter predecessor. Fubini's theorem then
allows the choice of a predecessor outside the exceptional sets for all
iterates at once. We use Measure.measurePreserving_swap and
Measure.ae_prod_iff_ae_ae from leanprover-community/mathlib4,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Apache-2.0). -/

noncomputable section
open MeasureTheory Set

namespace XXZ.AnnalsGibbs.Original

theorem admissible_swap {B D : Record} {l : Bool} (h : admissible B D l) :
    admissible D B (!l) := by
  intro t ht
  specialize h t ht
  cases l <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true, mem_Icc] at h ⊢ <;> omega

/-- Fix the right record first. For almost every such record, each of the
two occupations admits the same almost-everywhere assertion on the left. -/
theorem ae_predecessors {p : Triple → Prop} (hp : ∀ᵐ s ∂siteLaw, p s) :
    ∀ᵐ B ∂pathMeasure, ∀ l : Bool, ∀ᵐ D ∂pathMeasure, p (D,B,l) := by
  have hs : ∀ᵐ t ∂tailLaw.prod pathMeasure, p (t.2,t.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
  have hq : ∀ᵐ q ∂tailLaw, ∀ᵐ D ∂pathMeasure, p (D,q) :=
    Measure.ae_ae_of_ae_prod hs
  filter_upwards [Measure.ae_ae_of_ae_prod hq] with B hB
  exact Measure.ae_count_iff.mp hB

/-- Propagate an almost-everywhere implication along legal successors.
An exceptional set of predecessors may depend on the shared record. The
strictly positive measure in the deletion hypothesis allows us to avoid it. -/
theorem all_legal_from_empty
    (hd : ∀ B : Record, B ≠ empty → ∃ l : Bool,
      0 < pathMeasure {D | admissible B D l ∧ D.events.length < B.events.length})
    {P : Triple → Prop} (hm : MeasurableSet {s | P s}) (h0 : P (base false))
    (hstep : ∀ᵐ s ∂siteLaw, legal s → P s →
      ∀ᵐ q ∂tailLaw, legal (s.2.1,q) → P (s.2.1,q)) :
    ∀ᵐ s ∂siteLaw, legal s → P s := by
  have hempty : ∀ᵐ q ∂tailLaw, legal (empty,q) → P (empty,q) :=
    at_atom (mass_base false) hstep (legal_base false) h0
  have bounded (k : ℕ) :
      ∀ᵐ s ∂siteLaw, s.1.events.length < k → legal s → P s := by
    induction k with
    | zero => exact .of_forall fun _ hk => (Nat.not_lt_zero _ hk).elim
    | succ k ih =>
      have hm' : MeasurableSet {s : Triple | s.1.events.length < k + 1} :=
        measurableSet_lt (length_measurable.comp measurable_fst) measurable_const
      apply (Measure.ae_prod_iff_ae_ae (hm'.imp (legal_measurable.imp hm))).mpr
      filter_upwards [ae_predecessors (hstep.and ih)] with B hB
      by_cases hk : B.events.length < k + 1
      · have htail : ∀ᵐ q ∂tailLaw, legal (B,q) → P (B,q) := by
          by_cases h : B = empty
          · subst B
            exact hempty
          obtain ⟨l,hpos⟩ := hd B h
          have hfreq : ∃ᵐ D ∂pathMeasure, admissible B D l ∧
              D.events.length < B.events.length := frequently_ae_iff.mpr hpos.ne'
          obtain ⟨D, ⟨ha, hlen⟩, hprop, hprev⟩ := (hfreq.and_eventually (hB (!l))).exists
          have hl : legal (D,B,!l) := admissible_swap ha
          exact hprop hl (hprev (hlen.trans_le (Nat.le_of_lt_succ hk)) hl)
        exact htail.mono fun _ hq _ => hq
      · exact .of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.mpr bounded] with s hs
  exact hs _ (Nat.lt_succ_self _)

theorem from_empty {b : ℝ} (hb : b ≠ 0) (Δ z : ℝ)
    (hd : ∀ B : Record, B ≠ empty → ∃ l : Bool,
      0 < pathMeasure {D | admissible B D l ∧ D.events.length < B.events.length}) :
    ∀ f : RSpace, 0 ≤ f → f ≠ 0 → Supported f →
      ∃ n : ℕ, 0 < ((realStep b Δ z ^ n) f) (base false) := by
  intro f hf hn hs
  let g (n : ℕ) := (realStep b Δ z ^ n) f
  let P (s : Triple) := ∀ n, g n s ≤ 0
  have hm : MeasurableSet {s | P s} := by
    unfold P
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le (Lp.stronglyMeasurable (g n)).measurable measurable_const
  by_contra h
  have h0 : P (base false) := fun n => le_of_not_gt (fun ht => h ⟨n,ht⟩)
  have hprop : ∀ᵐ s ∂siteLaw, legal s → P s →
      ∀ᵐ q ∂tailLaw, legal (s.2.1,q) → P (s.2.1,q) := by
    have hall := ae_all_iff.mpr fun n : ℕ =>
      realStep_zero_tail hb Δ z (realStep_pow_nonneg b Δ z n hf)
    filter_upwards [hall] with s hrow
    intro hl hP
    have ht : ∀ᵐ q ∂tailLaw, ∀ n, legal (s.2.1,q) → g n (s.2.1,q) = 0 := by
      apply ae_all_iff.mpr
      intro n
      apply hrow n hl
      simpa only [g, pow_succ', mul_apply_eq_comp] using hP (n+1)
    filter_upwards [ht] with q hq
    exact fun hlegal n => (hq n hlegal).le
  apply hn
  apply Lp.ext
  filter_upwards [all_legal_from_empty hd hm h0 hprop, hs, (Lp.coeFn_nonneg f).mpr hf,
    Lp.coeFn_zero ℝ 2 siteLaw] with s hP hz hp he
  rw [he, Pi.zero_apply]
  by_cases hl : legal s
  · exact le_antisymm (by simpa [g] using hP hl 0) hp
  · exact hz hl

theorem access_of_deletion {b : ℝ} (hb : b ≠ 0) (Δ z : ℝ)
    (hd : ∀ B : Record, B ≠ empty → ∃ l : Bool,
      0 < pathMeasure {D | admissible B D l ∧ D.events.length < B.events.length}) :
    Access (realStep b Δ z) :=
  ⟨from_empty hb Δ z hd, reach_empty hb Δ z hd⟩

end XXZ.AnnalsGibbs.Original
