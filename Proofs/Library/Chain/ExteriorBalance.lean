import Return
import AnnalsGibbs.TailCluster
import StringsIX.CumulIXSupport

/-! Thermal/03_gibbs.tex, lines 137–139. Sites are numbered from zero.
For an insertion on [a,b], bond a is the left cut and b+1 is the right
cut. The occupations at the ends of the path agree outside [a,b].
The current there is constant from one bond to the next and vanishes
at each free end. No condition is imposed on the interior records.
We use List.pairwise_map from Lean v4.36.0 (Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Finset Product Gibbs.Bond Step61.Site.Fusion.Spin.Pass
open Distinct.ColumnTrace.Charge.Grid.Cumulant (away_entry)

variable {L a b : ℕ} {x y : Bits L} {w : List (HopEvent L)}

/-- A hop path may change the configuration on the insertion interval.
Every bond from a free end up to and including the cut is balanced. -/
theorem HopChain.exterior_balance (h : HopChain x y w)
    (hoff : ∀ i : Fin L, i.val < a ∨ b < i.val → x i = y i)
    (m : ℕ) (hm : m ≤ L) (hout : m ≤ a ∨ b < m) :
    total (bondEvents w m) = 0 ∧ Even (bondEvents w m).length := by
  have step (i : ℕ) (hi : i < L) (ho : i < a ∨ b < i) :
      total (bondEvents w i) - total (bondEvents w (i+1)) = 0 := by
    have he := h.site_balance ⟨i,hi⟩
    rw [hoff ⟨i,hi⟩ ho] at he
    dsimp only at he
    omega
  rcases hout with hl | hr
  · exact balance (B:=bondEvents w) (L:=m) (bondEvents_left w)
      (fun i hi => step i (by omega) (by omega)) m le_rfl
  have rev (i : ℕ) (hi : i < L-m) :
      total (bondEvents w (L-i)) - total (bondEvents w (L-(i+1))) = 0 := by
    have he := step (L-(i+1)) (by omega) (by omega)
    rw [show L-(i+1)+1 = L-i by omega] at he
    omega
  have he := balance (B:=fun i => bondEvents w (L-i)) (L:=L-m)
    (by simpa only [Nat.sub_zero] using h.bondEvents_right) rev (L-m) le_rfl
  simpa only [show L-(L-m) = m by omega] using he

/-- In chronological order these exterior words are records, and the
sites outside the insertion satisfy the ordinary occupation constraint.
Only the exterior values of the family B are specified. -/
theorem HopChain.exterior_records (h : HopChain x y w)
    (hoff : ∀ i : Fin L, i.val < a ∨ b < i.val → x i = y i)
    (ho : w.Pairwise fun u v => u.2.1 < v.2.1)
    (ht : ∀ e ∈ w, e.2.1 ∈ Set.Ioo (0:ℝ) 1) :
    ∃ B : ℕ → Record,
      (∀ m ≤ L, m ≤ a ∨ b < m → (B m).events = bondEvents w m) ∧
      (∀ i : Fin L, i.val < a ∨ b < i.val →
        admissible (B i.val) (B (i.val+1)) (y i)) := by
  have make (m : ℕ) (hm : m ≤ L ∧ (m ≤ a ∨ b < m)) :
      ∃ R : Record, R.events = bondEvents w m := by
    refine ⟨⟨bondEvents w m,?_,?_,(h.exterior_balance hoff m hm.1 hm.2).1⟩,rfl⟩
    · exact List.Pairwise.map Prod.snd (fun _ _ hlt => hlt)
        (ho.filter (fun e => decide (e.1.val + 1 = m)))
    intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact ht e (List.mem_filter.mp he).1
  let B : ℕ → Record := fun m =>
    if hm : m ≤ L ∧ (m ≤ a ∨ b < m) then (make m hm).choose else empty
  have he (m : ℕ) (hm : m ≤ L) (hg : m ≤ a ∨ b < m) :
      (B m).events = bondEvents w m := by
    rw [show B m = _ from dite_eq_left (And.intro hm hg)]
    exact (make m ⟨hm,hg⟩).choose_spec
  refine ⟨B,he,?_⟩
  intro i hi t _
  obtain ⟨v,hv⟩ := h.through_balance ho t
  rw [he _ i.isLt.le (by omega),he _ i.isLt (by omega),← hv i]
  cases v i <;> simp

/-- In the trace the path starts at y and ends at x. The insertion has
row y and column x. The exterior identity forces agreement at each
exterior site, even when the insertion is off diagonal. -/
theorem exterior_agreement_of_entry {A : Physical L} (hA : ActsOn L a b A)
    (hne : A y x ≠ 0) (i : Fin L) (hi : i.val < a ∨ b < i.val) : x i = y i := by
  have ha : Away A i.val := hA.1 i.val (mem_range.mpr i.isLt) (by
    intro he
    have := (mem_filter.mp he).2
    omega)
  exact Classical.byContradiction fun hn => hne (away_entry i ha y x (Ne.symm hn))

theorem HopChain.inserted_balance (h : HopChain x y w) {A : Physical L}
    (hA : ActsOn L a b A) (hne : A y x ≠ 0) (m : ℕ) (hm : m ≤ L)
    (hout : m ≤ a ∨ b < m) :
    total (bondEvents w m) = 0 ∧ Even (bondEvents w m).length :=
  h.exterior_balance (exterior_agreement_of_entry hA hne) m hm hout

/-- Every nonzero summand in the inserted Dyson trace admits a hop
word with balanced records at both cuts. The given times only label
the word, as hopTerm has already integrated over the ordered times. -/
theorem hopTerm_exterior_records {A : Physical L} (hA : ActsOn L a b A)
    (hab : a ≤ b) (hb : b < L) (β z Δ : ℝ) (times : List ℝ)
    (ho : times.Pairwise (· < ·)) (ht : ∀ t ∈ times, t ∈ Set.Ioo (0:ℝ) 1)
    (hne : (hopTerm β z Δ L times.length 1 x y : ℂ) * A y x ≠ 0) :
    ∃ (w : List (HopEvent L)) (P Q : Record), HopChain x y w ∧
      w.map (fun e => e.2.1) = times ∧ P.events = bondEvents w a ∧
      Q.events = bondEvents w (b+1) := by
  have ha : A y x ≠ 0 := right_ne_zero_of_mul hne
  have hh : hopTerm β z Δ L times.length 1 x y ≠ 0 := fun he =>
    hne (by rw [he,Complex.ofReal_zero,zero_mul])
  obtain ⟨w,hw,he⟩ := hopTerm_chain β z Δ times hh
  have hord : w.Pairwise fun u v => u.2.1 < v.2.1 := by
    rw [← he,List.pairwise_map] at ho
    exact ho
  have htime (e : HopEvent L) (hm : e ∈ w) : e.2.1 ∈ Set.Ioo (0:ℝ) 1 :=
    ht _ (he ▸ List.mem_map_of_mem hm)
  obtain ⟨B,hB,_⟩ := hw.exterior_records (exterior_agreement_of_entry hA ha) hord htime
  exact ⟨w,B a,B (b+1),hw,he,hB a (by omega) (.inl le_rfl),
    hB (b+1) hb (.inr (Nat.lt_succ_self b))⟩

#print axioms HopChain.exterior_balance
#print axioms HopChain.exterior_records
#print axioms exterior_agreement_of_entry
#print axioms HopChain.inserted_balance
#print axioms hopTerm_exterior_records

end XXZ.AnnalsGibbs.Original
end
