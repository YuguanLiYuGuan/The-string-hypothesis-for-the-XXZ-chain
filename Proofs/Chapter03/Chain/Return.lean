import Hopping
import Zero
import PathsDyson

/-! The word of exchanges is in chronological order. Matrix indices are
(row, column), so HopChain x y w starts at y and ends at x. Bond m separates
sites m-1 and m. Bonds 0 and L are the two free ends. -/
noncomputable section
open Finset
open scoped Classical

namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {L : ℕ}

/-- A left endpoint, time and direction. True means a hop to the right. -/
abbrev HopEvent (L : ℕ) := Fin L × ℝ × Bool

def IsHop (e : HopEvent L) (x y : Bits L) : Prop :=
  ∃ j : Fin L, e.1.val + 1 = j.val ∧
    if e.2.2 then Moves e.1 j x y else Moves j e.1 x y

theorem hopAt_iff_isHop (i : Fin L) (x y : Bits L) (t : ℝ) :
    HopAt i x y ↔ ∃ d : Bool, IsHop (i,t,d) x y := by
  constructor
  · rintro ⟨j,hj,h | h⟩
    · exact ⟨true,j,hj,h⟩
    · exact ⟨false,j,hj,h⟩
  · rintro ⟨d,j,hj,h⟩
    refine ⟨j,hj,?_⟩
    cases d
    · exact .inr h
    · exact .inl h

inductive HopChain : Bits L → Bits L → List (HopEvent L) → Prop
  | nil (x : Bits L) : HopChain x x []
  | cons {x y u : Bits L} {e : HopEvent L} {w : List (HopEvent L)}
      (step : IsHop e u y) (tail : HopChain x u w) : HopChain x y (e :: w)

variable {x y u : Bits L} {e : HopEvent L} {w : List (HopEvent L)}

/-- Append the last hop, as in the recursion defining hopTerm. -/
theorem HopChain.snoc (h : HopChain u y w) (he : IsHop e x u) :
    HopChain x y (w ++ [e]) := by
  induction h with
  | nil => exact .cons he (.nil _)
  | cons h _ ih => exact .cons h ih

theorem HopChain.split (h : HopChain x y w) (n : ℕ) :
    ∃ v : Bits L, HopChain v y (w.take n) ∧ HopChain x v (w.drop n) := by
  induction h generalizing n with
  | nil => exact ⟨x, by simp [HopChain.nil], by simp [HopChain.nil]⟩
  | @cons y u e w hstep htail ih =>
    cases n with
    | zero => exact ⟨y,.nil _,.cons hstep htail⟩
    | succ n =>
      obtain ⟨v,hv,hv'⟩ := ih n
      exact ⟨v,.cons hstep hv,hv'⟩

def bondEvents (w : List (HopEvent L)) (m : ℕ) : Events :=
  (w.filter fun e => decide (e.1.val + 1 = m)).map Prod.snd

theorem bondEvents_cons (e : HopEvent L) (w : List (HopEvent L)) (m : ℕ) :
    bondEvents (e :: w) m =
      if e.1.val + 1 = m then e.2 :: bondEvents w m else bondEvents w m := by
  by_cases h : e.1.val + 1 = m <;> simp [bondEvents,h]

theorem bondEvents_left (w : List (HopEvent L)) : bondEvents w 0 = [] := by
  induction w with
  | nil => rfl
  | cons e w ih => simp [bondEvents_cons,ih]

theorem HopChain.bondEvents_right (h : HopChain x y w) : bondEvents w L = [] := by
  induction h with
  | nil => rfl
  | @cons _ _ e w he _ ih =>
    obtain ⟨j,hj,_⟩ := he
    rw [bondEvents_cons, ite_eq_right (by omega), ih]

theorem total_bondEvents_cons (e : HopEvent L) (w : List (HopEvent L)) (m : ℕ) :
    total (bondEvents (e :: w) m) =
      (if e.1.val + 1 = m then sign e.2 else 0) + total (bondEvents w m) := by
  rw [bondEvents_cons]
  split <;> simp [total]

theorem length_bondEvents_sum (w : List (HopEvent L)) :
    ∑ i : Fin L, (bondEvents w (i.val + 1)).length = w.length := by
  induction w with
  | nil => simp [bondEvents]
  | cons e w ih =>
    have h (i : Fin L) : (bondEvents (e :: w) (i.val + 1)).length =
        (bondEvents w (i.val + 1)).length + if e.1 = i then 1 else 0 := by
      rw [bondEvents_cons]
      by_cases he : e.1 = i
      · simp [he]
      · simp [show e.1.val ≠ i.val from fun h => he (Fin.ext h), he]
    simp_rw [h]
    rw [sum_add_distrib, ih]
    simp

theorem Moves.int_occupation_eq {i j : Fin L} (h : Moves i j x y) (k : Fin L) :
    (if x k then 1 else 0 : ℤ) =
      (if y k then 1 else 0) + (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  have he := h.occupation_eq k
  unfold occupation at he
  exact_mod_cast he

theorem IsHop.site_balance (h : IsHop e x y) (k : Fin L) :
    (if x k then 1 else 0 : ℤ) = (if y k then 1 else 0) +
      (if e.1.val + 1 = k.val then sign e.2 else 0) -
      (if e.1.val + 1 = k.val + 1 then sign e.2 else 0) := by
  obtain ⟨j,hj,hm⟩ := h
  have h1 : e.1.val + 1 = k.val ↔ k = j := by omega
  have h2 : e.1.val + 1 = k.val + 1 ↔ k = e.1 := by omega
  simp only [h1,h2]
  split at hm
  next hd => simpa only [sign,ite_eq_left hd] using hm.int_occupation_eq k
  next hd =>
    have he := hm.int_occupation_eq k
    simp only [sign,ite_eq_right hd]
    split_ifs at * <;> omega

theorem HopChain.site_balance (h : HopChain x y w) (k : Fin L) :
    (if x k then 1 else 0 : ℤ) = (if y k then 1 else 0) +
      total (bondEvents w k.val) - total (bondEvents w (k.val + 1)) := by
  induction h with
  | nil => simp [total,bondEvents]
  | cons he _ ih =>
    rw [ih,he.site_balance k,total_bondEvents_cons,total_bondEvents_cons]
    omega

theorem HopChain.prefix_balance (h : HopChain x y w) (n : ℕ) :
    ∃ v : Bits L, HopChain v y (w.take n) ∧ HopChain x v (w.drop n) ∧
      ∀ k : Fin L, (if v k then 1 else 0 : ℤ) = (if y k then 1 else 0) +
        total (bondEvents (w.take n) k.val) - total (bondEvents (w.take n) (k.val+1)) := by
  obtain ⟨v,hv,hx⟩ := h.split n
  exact ⟨v,hv,hx,hv.site_balance⟩

theorem HopChain.bond_balance (h : HopChain x x w) (m : ℕ) (hm : m ≤ L) :
    total (bondEvents w m) = 0 ∧ Even (bondEvents w m).length := by
  refine balance (B := bondEvents w) (L := L) (bondEvents_left w) ?_ m hm
  intro i hi
  have he := h.site_balance ⟨i,hi⟩
  dsimp only at he
  omega

theorem HopChain.right_eq_left (h : HopChain x x w) (m : ℕ) (hm : m ≤ L) :
    ((bondEvents w m).filter Prod.snd).length =
      ((bondEvents w m).filter fun e => !e.2).length := by
  have h0 := (h.bond_balance m hm).1
  have h1 := net_count (bondEvents w m)
  have h2 := List.length_eq_length_filter_add (l := bondEvents w m) Prod.snd
  omega

theorem HopChain.even_length (h : HopChain x x w) : Even w.length := by
  refine ⟨∑ i : Fin L, ((bondEvents w (i.val + 1)).filter Prod.snd).length, ?_⟩
  rw [← length_bondEvents_sum w, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := List.length_eq_length_filter_add (l := bondEvents w (i.val + 1)) Prod.snd
  rw [← h.right_eq_left (i.val + 1) i.isLt] at he
  exact he

/-- Projection to a bond commutes with keeping events up to time t. -/
theorem bondEvents_filter_time (w : List (HopEvent L)) (m : ℕ) (t : ℝ) :
    bondEvents (w.filter fun a => decide (a.2.1 ≤ t)) m =
      (bondEvents w m).filter fun a => decide (a.1 ≤ t) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases ht : a.2.1 ≤ t <;> by_cases hm : a.1.val + 1 = m <;>
      simp [bondEvents_cons,ht,hm,ih]

theorem HopChain.time_prefix (h : HopChain x y w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1) (t : ℝ) :
    ∃ v : Bits L, HopChain v y (w.filter fun a => decide (a.2.1 ≤ t)) := by
  induction h with
  | nil => exact ⟨x,.nil x⟩
  | @cons y u e w he _ ih =>
    obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp ho
    by_cases ht : e.2.1 ≤ t
    · obtain ⟨v,hv⟩ := ih htail
      refine ⟨v,?_⟩
      simpa only [List.filter_cons,decide_eq_true ht,ite_true] using HopChain.cons he hv
    · have hn : w.filter (fun a => decide (a.2.1 ≤ t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a ha
        simp [(lt_of_not_ge ht).trans (hfirst a ha) |>.not_ge]
      exact ⟨y, by simp [ht,hn,HopChain.nil]⟩

/-- Occupations along the path are exactly the cumulative signed flows
at the two neighbouring bonds plus the initial occupation. -/
theorem HopChain.through_balance (h : HopChain x y w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1) (t : ℝ) :
    ∃ v : Bits L, ∀ k : Fin L, (if v k then 1 else 0 : ℤ) =
      (if y k then 1 else 0) + through (bondEvents w k.val) t -
        through (bondEvents w (k.val + 1)) t := by
  obtain ⟨v,hv⟩ := h.time_prefix ho t
  refine ⟨v,fun k => ?_⟩
  simpa only [through,bondEvents_filter_time] using hv.site_balance k

def HopChain.toRecord (h : HopChain x x w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (ht : ∀ a ∈ w, a.2.1 ∈ Set.Ioo (0:ℝ) 1) (m : ℕ) (hm : m ≤ L) : Record where
  events := bondEvents w m
  increasing := List.Pairwise.map Prod.snd (fun _ _ hlt => hlt)
    (ho.filter (fun e => decide (e.1.val + 1 = m)))
  times := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact ht e (List.mem_filter.mp he).1
  balanced := (h.bond_balance m hm).1

theorem HopChain.record_admissible (h : HopChain x x w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (ht : ∀ a ∈ w, a.2.1 ∈ Set.Ioo (0:ℝ) 1) (k : Fin L) :
    admissible (h.toRecord ho ht k.val k.isLt.le)
      (h.toRecord ho ht (k.val + 1) k.isLt) (x k) := by
  intro t _
  obtain ⟨v,hv⟩ := h.through_balance ho t
  simp only [HopChain.toRecord, ← hv k]
  cases v k <;> simp

/-- A nonzero Dyson entry requires an exchange word between its two
configurations. Its combinatorial steps can be labelled by any given list
of times of the correct length, since HopAt is independent of time. -/
theorem hopTerm_chain (b z Δ : ℝ) (times : List ℝ) {t : ℝ}
    (hn : hopTerm b z Δ L times.length t x y ≠ 0) :
    ∃ w : List (HopEvent L), HopChain x y w ∧ w.map (fun e => e.2.1) = times := by
  induction times using List.reverseRecOn generalizing x t with
  | nil =>
    by_cases he : x = y
    · subst y
      exact ⟨[],.nil x,rfl⟩
    · exact (hn (by simp [hopTerm_zero, he])).elim
  | append_singleton times τ ih =>
    by_contra hh
    apply hn
    have hs (s : ℝ) : (∑ v : Bits L, (if ∃ i, HopAt i x v then b else 0) *
        hopTerm b z Δ L times.length s v y) = 0 := by
      apply sum_eq_zero
      intro v _
      split
      next h =>
        obtain ⟨i,hi⟩ := h
        obtain ⟨d, hd⟩ := (hopAt_iff_isHop i x v τ).mp hi
        apply mul_eq_zero_of_right
        by_contra hv
        obtain ⟨u, hu, htime⟩ := ih hv
        exact hh ⟨u ++ [(i,τ,d)], hu.snoc hd, by simp [htime]⟩
      next => exact zero_mul _
    simp only [List.length_append, List.length_singleton, hopTerm_succ, hs, mul_zero]
    simp

theorem hopTerm_diagonal_even (b z Δ : ℝ) (k : ℕ) (t : ℝ) (x : Bits L)
    (hn : hopTerm b z Δ L k t x x ≠ 0) : Even k := by
  obtain ⟨w, hw, he⟩ := hopTerm_chain b z Δ (List.replicate k 0)
    (x := x) (y := x) (t := t) (by simpa using hn)
  have hl : w.length = k := by simpa using congrArg List.length he
  exact hl ▸ hw.even_length

theorem hopTraceTerm_odd (b z Δ : ℝ) (L k : ℕ) (hk : Odd k) :
    hopTraceTerm b z Δ L k = 0 := by
  apply sum_eq_zero
  intro x _
  by_contra hn
  exact (Nat.not_even_iff_odd.mpr hk) (hopTerm_diagonal_even b z Δ k 1 x hn)

end XXZ.AnnalsGibbs.Original
