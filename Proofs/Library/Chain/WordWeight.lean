import BondBoxes
import FlatWeight
import BatchShuffle

/-! The final bond is empty. Imbalanced words must have zero weight,
even if the default record would itself be legal. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace XXZ.AnnalsGibbs.Original.Batch
open Step61.Site.Fusion.Spin.Pass

variable {L k n : ℕ} {ℓ : Fin L → ℕ}

def word (a : Fin k → Fin L × Bool) (t : Fin k → ℝ) : List (HopEvent L) :=
  List.ofFn fun j => ((a j).1,t j,(a j).2)

def charge (b Δ z : ℝ) (x : Bits L) (a : Fin k → Fin L × Bool) (t : Fin k → ℝ) : ℝ≥0∞ :=
  if HopChain x x (word a t) then
    ENNReal.ofReal (b ^ k * Real.exp (∫ r in Icc (0:ℝ) 1,
      diagonalEnergy b z Δ (track x (word a t) r)))
  else 0

theorem record_inj {A B : Record} (he : A.events = B.events) : A = B := by
  cases A
  cases B
  simp_all

theorem packed (σ : Slot ℓ → Bool) {u : Slot ℓ → ℝ} (hu : u ∈ box σ) (i : Fin L) :
    (pack σ u i).events = List.ofFn fun j => (u ⟨i,j⟩,σ ⟨i,j⟩) := by
  rw [pack,packOne,dite_eq_left (hu i)]
  rfl

theorem packed_sum (σ : Slot ℓ → Bool) {u : Slot ℓ → ℝ} (hu : u ∈ box σ) :
    (∑ i, (pack σ u i).events.length) = ∑ i, ℓ i :=
  Finset.sum_congr rfl fun i _ => by rw [packed σ hu, List.length_ofFn]

theorem on_box {e : Fin k ≃ Slot ℓ} (he : Ordered e) (σ : Slot ℓ → Bool)
    (t : Fin k → ℝ) (hb : t ∘ e.symm ∈ box σ) :
    ∀ m ≤ L, bondEvents (word (tags ⟨ℓ,σ,e,he⟩) t) m =
      (records (pack σ (t ∘ e.symm)) m).events := by
  rintro (_|m) hm
  · exact bondEvents_left _
  · let i : Fin L := ⟨m,hm⟩
    rw [show m + 1 = i.val + 1 from rfl, records_succ, packed σ hb i]
    exact bondEvents_ofFn he σ t i

theorem last_empty {w : List (HopEvent L)} (B : ℕ → Record)
    (he : ∀ i ≤ L, bondEvents w i = (B i).events) (h : B L = empty) :
    ∀ a ∈ w, a.1.val + 1 < L := by
  intro a ha
  by_contra hn
  have hh : a.1.val + 1 = L := by omega
  have hx : a.2 ∈ bondEvents w L :=
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true hh⟩,rfl⟩
  rw [he _ le_rfl,h] at hx
  exact List.not_mem_nil hx

theorem eval_flat {w : List (HopEvent (n+1))} (b Δ z : ℝ) (x : Bits (n+1))
    (hw : HopChain x x w) (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : Fin (n+1) → Record)
    (he : ∀ i ≤ n+1, bondEvents w i = (records B i).events) :
    flatWeight b Δ z w.length x B =
      ENNReal.ofReal (b ^ w.length * Real.exp (∫ t in Icc (0:ℝ) 1,
        diagonalEnergy b z Δ (track x w t))) := by
  have hr : records B (n+1) = empty :=
    record_inj ((he _ le_rfl).symm.trans hw.bondEvents_right)
  have hl : (∑ i, (B i).events.length) = w.length := by
    rw [← length_bondEvents_sum w]
    exact Finset.sum_congr rfl fun i _ => by rw [he _ i.isLt,records_succ]
  have ha (i : Fin (n+1)) : legal (recordSite x (records B) i) := by
    intro t _
    obtain ⟨v,hv⟩ := hw.through_balance ho t
    have hh := hv i
    rw [he _ i.isLt.le, he _ i.isLt] at hh
    change (if x i then (1:ℤ) else 0) + through (records B i.val).events t -
        through (records B (i.val+1)).events t ∈ Icc 0 1
    rw [← hh]
    cases v i <;> simp
  rw [flatWeight,ite_eq_left hl,siteFactor_prod x (records B) b Δ z hw ho he (records_zero B) hr ha]

theorem pack_weight {ℓ : Fin (n+1) → ℕ} {e : Fin k ≃ Slot ℓ} (he : Ordered e)
    (σ : Slot ℓ → Bool) (b Δ z : ℝ) (x : Bits (n+1)) {t : Fin k → ℝ}
    (ht : t ∈ EventTimes.ordered (· < ·)) :
    (box σ).indicator (fun u => flatWeight b Δ z k x (pack σ u)) (t ∘ e.symm) =
      charge b Δ z x (tags ⟨ℓ,σ,e,he⟩) t := by
  let w := word (tags ⟨ℓ,σ,e,he⟩) t
  have ho : w.Pairwise fun a b => a.2.1 < b.2.1 :=
    List.pairwise_ofFn.mpr ht.2
  have hm : ∀ a ∈ w, a.2.1 ∈ Ioo (0:ℝ) 1 :=
    List.forall_mem_ofFn_iff.mpr ht.1
  let B := pack σ (t ∘ e.symm)
  by_cases hw : HopChain x x w
  · have hb : t ∘ e.symm ∈ box σ := by
      intro i
      refine ⟨fun _ _ hij => ht.2 _ _ (he i _ _ hij),fun j => ht.1 _,?_⟩
      have h := (hw.bond_balance (i.val+1) i.isLt).1
      change total (bondEvents (List.ofFn fun j => ((e j).1,t j,σ (e j))) (i.val+1)) = 0 at h
      rw [bondEvents_ofFn he] at h
      exact h
    have h := eval_flat b Δ z x hw ho B (on_box he σ t hb)
    rw [show w.length = k from List.length_ofFn] at h
    rw [indicator_of_mem hb,charge,ite_eq_left hw]
    exact h
  · rw [charge,ite_eq_right hw]
    by_cases hb : t ∘ e.symm ∈ box σ
    · rw [indicator_of_mem hb]
      by_contra hn
      obtain ⟨_,ha,hr⟩ := flatWeight_support b Δ z k x B hn
      have hr' : records B (n+1) = empty :=
        (records_succ B (Fin.last n)).trans hr
      have heq := on_box he σ t hb
      exact hw (closed_of_records (records B) ho (last_empty (records B) heq hr') hm heq ha)
    · exact indicator_of_notMem hb _

end XXZ.AnnalsGibbs.Original.Batch
