import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Sets
import Mathlib.Basic.Real.Basic

/-! Step 42 §§1–2. A true bit denotes an original wall. At the current
edge, r is the increase in optimum weight if there is a wall. Between
walls it decreases by one at each step, stopping at zero. -/

noncomputable section
open Finset
namespace XXZ.Step42.WallMatch

/-- Total gain when the next wall, if present now, would pay r. -/
def score (h : ℕ) : ℕ → List Bool → ℕ
  | _, [] => 0
  | r, false :: w => score h (r-1) w
  | r, true :: w => r + score h (h-1-r) w

theorem gap (h r d : ℕ) (w : List Bool) :
    score h r (List.replicate d false ++ w) = score h (r-d) w := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,score,ih,show r-1-d = r-(d+1) by omega]

/-- Two consecutive walls at distance d+1 give precisely the transition
V ↦ (h−(d+1)−V)₊ of the manuscript. -/
theorem wall_step (h r d : ℕ) (w : List Bool) :
    score h r (true :: (List.replicate d false ++ w)) =
      r + score h (h-(d+1)-r) w := by
  rw [score,gap,show h-1-r-d = h-(d+1)-r by omega]

/-- Read the same future wall indicators from both initial states. -/
theorem coupled (h : ℕ) (w : List Bool) {a b : ℕ} (hab : a ≤ b) :
    score h a w ≤ score h b w ∧ score h b w ≤ score h a w + (b-a) := by
  induction w generalizing a b with
  | nil => simp [score]
  | cons c w ih =>
    cases c with
    | false =>
      have := ih (a := a-1) (b := b-1) (by omega)
      rw [score,score]
      omega
    | true =>
      have := ih (a := h-1-b) (b := h-1-a) (by omega)
      rw [score,score]
      omega

private theorem endpoints (h : ℕ) (w : List Bool) (r : ℕ) (hr : r ≤ h-1) :
    score h r w = max (score h 0 w) (score h (h-1) w - (h-1-r)) := by
  induction w generalizing r with
  | nil => simp [score]
  | cons c w ih =>
    cases c with
    | false =>
      have ha := ih (r-1) (by omega)
      have hb := ih (h-1-1) (by omega)
      have hc := coupled h w (Nat.zero_le (h-1))
      simp only [score,Nat.zero_sub]
      omega
    | true =>
      have ha := ih (h-1-r) (by omega)
      have hb := coupled h w (Nat.zero_le (h-1))
      simp only [score,Nat.sub_zero,Nat.sub_self,zero_add]
      omega

theorem pair_step (h d : ℕ) (w : List Bool) :
    score h 0 (true :: (List.replicate d false ++ (true :: w))) =
      max (score h 0 (true :: w)) (h-(d+1) + score h 0 w) := by
  rw [wall_step,Nat.sub_zero,zero_add,score,score,Nat.sub_zero,zero_add]
  have ha := endpoints h w (h-1-(h-(d+1))) (by omega)
  have hb := coupled h w (Nat.zero_le (h-1))
  omega

/-- A matching of adjacent original walls. After skipping one edge
or pairing the next two walls the remainder is disjoint. Negative
weights are allowed here. The empty matching has weight zero. -/
inductive Matching (h : ℕ) : List Bool → ℤ → Prop where
  | nil : Matching h [] 0
  | skip {w k} (b : Bool) : Matching h w k → Matching h (b :: w) k
  | pair {w k} (d : ℕ) : Matching h w k →
      Matching h (true :: (List.replicate d false ++ (true :: w))) ((h:ℤ) - (d+1) + k)

theorem Matching.le {h : ℕ} {w : List Bool} {k : ℤ} (hm : Matching h w k) :
    k ≤ (score h 0 w : ℤ) := by
  induction hm with
  | nil => simp
  | skip b _ ih =>
    cases b with
    | false => exact ih
    | true =>
      rw [score,Nat.sub_zero,zero_add]
      exact ih.trans (Int.ofNat_le.mpr (coupled _ _ (Nat.zero_le _)).1)
  | pair d _ ih =>
    rw [pair_step]
    omega

private theorem next_wall (w : List Bool) :
    (∃ k, w = List.replicate k false) ∨
      ∃ k u, w = List.replicate k false ++ true :: u := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons c w ih =>
    cases c with
    | true => exact .inr ⟨0,w,rfl⟩
    | false =>
      rcases ih with ⟨k,rfl⟩|⟨k,u,rfl⟩
      · exact .inl ⟨k+1,by rw [List.replicate_succ]⟩
      · exact .inr ⟨k+1,u,by rw [List.replicate_succ,List.cons_append]⟩

theorem optimal (h : ℕ) (w : List Bool) : Matching h w (score h 0 w) := by
  generalize e : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
  cases w with
  | nil => exact .nil
  | cons c w =>
    have hs := Matching.skip c (ih w.length (by simp at e; omega) w rfl)
    cases c with
    | false => exact hs
    | true =>
      rcases next_wall w with ⟨d,rfl⟩|⟨d,u,rfl⟩
      · have eq (r : ℕ) : score h r (List.replicate d false) = 0 := by
          simpa [score] using gap h r d []
        simpa [score,eq] using hs
      · rw [pair_step]
        rw [gap,Nat.zero_sub] at hs
        rcases le_total (h-(d+1) + score h 0 u) (score h 0 (true :: u)) with he|he
        · rw [max_eq_left he]
          exact hs
        rw [max_eq_right he]
        by_cases hd : d+1 ≤ h
        · have eq : ((h-(d+1)+score h 0 u : ℕ) : ℤ) =
              (h:ℤ) - (d+1) + score h 0 u := by omega
          rw [eq]
          exact .pair d (ih u.length (by simp at e; omega) u rfl)
        have hl := (coupled h u (Nat.zero_le (h-1))).1
        rw [show score h 0 (true :: u) = score h (h-1) u by simp [score]] at he hs
        rwa [show h-(d+1)+score h 0 u = score h (h-1) u by omega]

end XXZ.Step42.WallMatch

/-! Step 42 §1. The incoming bit in Pass says whether the preceding
edge exchanged opposite spins. This toggles exactly the next wall.
Count twice the orders, so that an exchange costs 2 and an unequal
pair staying in place costs h. -/

namespace XXZ.Step42.WallMatch

/-- The initial wall bits and the incoming swap determine the available
moves. The final bit has no condition after the last edge. -/
inductive Pass (h : ℕ) : Bool → List Bool → ℕ → Prop where
  | nil (a : Bool) : Pass h a [] 0
  | equal {w c} (a : Bool) : Pass h false w c → Pass h a (a :: w) c
  | stay {w c} (a : Bool) : Pass h false w c → Pass h a ((!a) :: w) (h+c)
  | swap {w c} (a : Bool) : Pass h true w c → Pass h a ((!a) :: w) (2+c)

variable {h c : ℕ} {a : Bool} {w : List Bool}

/-- Keeping the boundary term 2r−h when a preceding exchange has
occurred permits an induction over the edges, including the last one. -/
theorem Pass.boundary (p : Pass h a w c) (r : ℕ) (hr : r ≤ h-1) :
    h * w.count true + (if a then 2*r else 0) ≤
      c + 2*score h r w + (if a then h else 0) + h := by
  induction p generalizing r with
  | nil a =>
    cases a <;> simp [score]
    omega
  | equal a _ ih =>
    cases a
    · have hu := ih (r-1) (by omega)
      simpa [score,List.count_cons] using hu
    · have hu := ih (h-1-r) (by omega)
      simp [score,Nat.mul_add] at hu ⊢
      omega
  | stay a _ ih =>
    cases a
    · have hu := ih (h-1-r) (by omega)
      simp [score,Nat.mul_add] at hu ⊢
      omega
    · have hu := ih (r-1) (by omega)
      simp [score] at hu ⊢
      omega
  | swap a _ ih =>
    cases a
    · have hu := ih (h-1-r) (by omega)
      simp [score,Nat.mul_add] at hu ⊢
      omega
    · have hu := ih (r-1) (by omega)
      simp [score] at hu ⊢
      omega

theorem Pass.physical (p : Pass h a w c) :
    h * w.count true ≤ c + 2 * score h 0 w + 2*h := by
  have e := p.boundary 0 (Nat.zero_le _)
  split_ifs at e <;> omega

/-- Drop the auxiliary edge from the wall list. Its own cost is
nonnegative, and either incoming bit is allowed in the physical bound. -/
theorem Pass.auxiliary {b : Bool} (p : Pass h a (b :: w) c) :
    h * w.count true ≤ c + 2 * score h 0 w + 2*h := by
  cases p with
  | equal _ p => exact p.physical
  | stay _ p => have := p.physical; omega
  | swap _ p => have := p.physical; omega

end XXZ.Step42.WallMatch

/-! Step 42 §2. Read the spins themselves rather than stopping an
infinite sequence at the last wall. The finite uniform sum splits by
the first spin, as in PhaseThreeWeightWords. -/

namespace XXZ.Step42.WallMatch

/-- Starting just after spin a, read all remaining wall indicators. -/
def marks (a : Bool) : List Bool → List Bool
  | [] => []
  | b :: l => (a != b) :: marks b l

def walls : List Bool → List Bool
  | [] => []
  | a :: l => marks a l

/-- The optimum for a physical spin word, with no auxiliary edge. -/
def gain {L : ℕ} (h : ℕ) (x : Fin L → Bool) : ℕ :=
  score h 0 (walls (List.ofFn x))

/-- Unnormalized finite sum with the preceding spin and the current
increment specified. -/
def total (h n : ℕ) (a : Bool) (r : ℕ) : ℕ :=
  ∑ x : Fin n → Bool, score h r (marks a (List.ofFn x))

theorem total_zero (h r : ℕ) (a : Bool) : total h 0 a r = 0 := by
  simp [total,marks,score]

theorem total_succ (h n r : ℕ) (a : Bool) :
    total h (n+1) a r =
      total h n a (r-1) + total h n (!a) (h-1-r) + 2^n*r := by
  unfold total
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  cases a <;>
    simp [Fin.consEquiv_apply,marks,score,sum_add_distrib] <;> ring

theorem spin_symmetry (h n r : ℕ) (a : Bool) : total h n a r = total h n false r := by
  induction n generalizing r a with
  | zero => simp [total_zero]
  | succ n ih =>
    rw [total_succ,total_succ,ih _ a,ih _ (!a),ih _ (!false)]

theorem sum_gain (h n : ℕ) :
    (∑ x : Fin (n+1) → Bool, gain h x) = 2 * total h n false 0 := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,two_mul,← spin_symmetry h n 0 true]
  simp only [Fin.consEquiv_apply,gain,List.ofFn_cons,walls,total]
  rw [show (∑ x : Fin n → Bool, score h 0 (marks false (List.ofFn x))) =
       ∑ x : Fin n → Bool, score h 0 (marks true (List.ofFn x)) from
       (spin_symmetry h n 0 true).symm]

/-- Unnormalized stationary weights. The state 0 occurs twice. -/
def weighted (h : ℕ) (f : ℕ → ℕ) : ℕ := f 0 + ∑ i ∈ range h, f i

theorem stationary (h : ℕ) (hh : 0 < h) (f : ℕ → ℕ) :
    weighted h (fun r => f (r-1) + f (h-1-r)) = 2 * weighted h f := by
  cases h with
  | zero => omega
  | succ k =>
    unfold weighted
    rw [sum_add_distrib,sum_range_reflect,sum_range_succ' (fun r => f (r-1)),
      sum_range_succ f]
    simp only [Nat.add_sub_cancel,Nat.zero_sub,Nat.sub_zero]
    ring

private theorem weighted_add (h : ℕ) (f g : ℕ → ℕ) :
    weighted h (fun r => f r + g r) = weighted h f + weighted h g := by
  simp only [weighted,sum_add_distrib]
  ring

private theorem weighted_pay (h q : ℕ) :
    2 * weighted h (fun r => q*r) = q * (h*(h-1)) := by
  rw [weighted,mul_zero,zero_add,← Finset.mul_sum,← sum_range_id_mul_two]
  ring

/-- In stationarity the expected increase per physical edge is
h(h−1)/(4(h+1)), with denominators cleared. -/
theorem stationary_sum (h : ℕ) (hh : 0 < h) (n : ℕ) :
    4 * weighted h (total h n false) = 2^n * n * (h*(h-1)) := by
  induction n with
  | zero =>
    simp [weighted,total_zero]
  | succ n ih =>
    have he : total h (n+1) false =
        fun r => (total h n false (r-1) + total h n false (h-1-r)) + 2^n*r := by
      funext r
      rw [total_succ,spin_symmetry h n _ (!false)]
    rw [he,weighted_add,stationary _ hh]
    calc
      _ = 2 * (4 * weighted h (total h n false)) +
          2 * (2 * weighted h (fun r => 2^n*r)) := by ring
      _ = _ := by rw [ih,weighted_pay,pow_succ]; ring

theorem total_coupled (h n r : ℕ) :
    total h n false 0 ≤ total h n false r ∧
    total h n false r ≤ total h n false 0 + 2^n*r := by
  have hu (x : Fin n → Bool) := coupled h (marks false (List.ofFn x)) (Nat.zero_le r)
  constructor
  · exact sum_le_sum fun x _ => (hu x).1
  have he := sum_le_sum (s := univ) fun x _ => (hu x).2
  simpa [total,sum_add_distrib,Fintype.card_fun] using he

/-- Starting from zero can change the total reward by at most h for
each spin word, independently of the number of edges. -/
theorem weighted_bounds (h n : ℕ) :
    (h+1)*total h n false 0 ≤ weighted h (total h n false) ∧
    weighted h (total h n false) ≤ (h+1)*(total h n false 0 + 2^n*h) := by
  have lower := sum_le_sum (s := range h) fun r _ => (total_coupled h n r).1
  have upper := sum_le_sum (s := range h) fun r hr => (total_coupled h n r).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mem_range.mp hr).le) _)
  rw [sum_const,card_range,smul_eq_mul] at lower upper
  simp only [weighted,add_mul,one_mul]
  omega

end XXZ.Step42.WallMatch

/-! One wall indicator alters the optimum by at most h. One spin
changes at most two adjacent indicators, including the end cases. -/

namespace XXZ.Step42.WallMatch

private theorem bit_interval (h r : ℕ) (hr : r ≤ h-1) (b : Bool) (w : List Bool) :
    score h 0 w ≤ score h r (b::w) ∧ score h r (b::w) ≤ score h 0 w + h := by
  cases b
  · have := coupled h w (Nat.zero_le (r-1))
    rw [score]
    omega
  · have := coupled h w (Nat.zero_le (h-1-r))
    rw [score]
    omega

theorem one_wall (h r : ℕ) (hr : r ≤ h-1) (a b : Bool) (w : List Bool) :
    score h r (a::w) ≤ score h r (b::w) + h :=
  (bit_interval h r hr a w).2.trans (Nat.add_le_add_right (bit_interval h r hr b w).1 h)

private theorem previous (h r : ℕ) (hr : r ≤ h-1) (a b : Bool) (w : List Bool) :
    score h r (marks a w) ≤ score h r (marks b w) + h := by
  cases w with
  | nil => simp [marks,score]
  | cons c w => exact one_wall h r hr _ _ _

private theorem first_spin (h r : ℕ) (hr : r ≤ h-1) (a b c : Bool) (w : List Bool) :
    score h r (marks c (a::w)) ≤ score h r (marks c (b::w)) + 2*h := by
  rw [marks,marks]
  have hp := one_wall h r hr (c != a) (c != b) (marks a w)
  cases he : (c != b)
  · rw [he,score] at hp
    rw [score]
    have := previous h (r-1) (by omega) a b w
    omega
  · rw [he,score] at hp
    rw [score]
    have := previous h (h-1-r) (by omega) a b w
    omega

private theorem spin_after {n : ℕ} (h r : ℕ) (hr : r ≤ h-1) (a : Bool)
    (x y : Fin n → Bool) (j : Fin n) (he : ∀ k, k ≠ j → x k = y k) :
    score h r (marks a (List.ofFn x)) ≤ score h r (marks a (List.ofFn y)) + 2*h := by
  induction n generalizing a r with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    cases j using Fin.cases with
    | zero =>
      have ht : (fun i : Fin n => x i.succ) = fun i => y i.succ :=
        funext fun i => he _ (Fin.succ_ne_zero i)
      rw [ht]
      exact first_spin h r hr _ _ _ _
    | succ j =>
      have ht (i : Fin n) (hi : i ≠ j) : x i.succ = y i.succ :=
        he _ (fun eq => hi (Fin.succ_injective _ eq))
      rw [marks,marks,he 0 (Ne.symm (Fin.succ_ne_zero j))]
      cases hb : (a != y 0)
      · rw [score,score]
        exact ih (r-1) (by omega) _ _ _ j ht
      · rw [score,score]
        have hu := ih (h-1-r) (by omega) (y 0) (fun i => x i.succ) (fun i => y i.succ) j ht
        omega

theorem one_spin {L : ℕ} (h : ℕ) (x y : Fin L → Bool) (j : Fin L)
    (he : ∀ k, k ≠ j → x k = y k) : gain h x ≤ gain h y + 2*h := by
  cases L with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [gain,gain,List.ofFn_succ,List.ofFn_succ,walls,walls]
    cases j using Fin.cases with
    | zero =>
      have ht : (fun i : Fin n => x i.succ) = fun i => y i.succ :=
        funext fun i => he _ (Fin.succ_ne_zero i)
      rw [ht]
      exact (previous h 0 (Nat.zero_le _) (x 0) (y 0) (List.ofFn fun i : Fin n => y i.succ)).trans
        (by omega)
    | succ j =>
      rw [he 0 (Ne.symm (Fin.succ_ne_zero j))]
      exact spin_after h _ (Nat.zero_le _) _ _ _ j fun i hi =>
        he _ (fun eq => hi (Fin.succ_injective _ eq))

def spins (L : ℕ) : Finset (Fin L) ≃ (Fin L → Bool) where
  toFun s i := decide (i ∈ s)
  invFun x := univ.filter fun i => x i
  left_inv s := by ext; simp
  right_inv x := by funext i; simp

def B {L : ℕ} (h : ℕ) (s : Finset (Fin L)) : ℕ := gain h (spins L s)

theorem insert_bound {L : ℕ} (h : ℕ) (s : Finset (Fin L)) (i : Fin L) :
    |(B h (insert i s) : ℝ) - B h s| ≤ 2*h := by
  have he (j : Fin L) (hj : j ≠ i) : spins L (insert i s) j = spins L s j := by
    simp [spins,hj]
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast one_spin h _ _ i he),
    sub_le_iff_le_add'.mpr (by exact_mod_cast one_spin h _ _ i (fun j hj => (he j hj).symm))⟩

end XXZ.Step42.WallMatch
