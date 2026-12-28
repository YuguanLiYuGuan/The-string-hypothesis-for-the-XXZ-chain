import AFORun
import AFOCapRec

/-! An actual run of the finite or infinite easy-plane table. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {α b z : ℝ} {r ℓ i j : ℕ}


def nxt (α : ℝ) (t j : ℕ) (f : ℕ → BInt) : BInt :=
  if j < t then cvE (sM (row α (j+1)).c) (f (j+1)) else 0

def diagD (α : ℝ) (j : ℕ) (f : ℕ → BInt) : BInt :=
  if (row α j).sw then cvE (dM (row α j).c (row α j).d) (f j) else 0

def upperIn (hp : 0 < α) (b z : ℝ) (r j : ℕ) : BInt :=
  if r = j then inpT hp b z j else cvE (sM (row α j).c) (capT α b z r (j-1))

variable {t : ℕ} (hp : 0 < α) (ha : α ≤ 1/2) (b z : ℝ)
  (hr1 : 1 ≤ r) (hrj : r ≤ j) (hjt : j ≤ t) (ht : (t:ℕ∞) ≤ len α)
  (hr : ∀ i, r ≤ i → i < t → ¬ (row α i).sw)
  (he : (row α t).sw ∨ (t:ℕ∞) = len α)
include hp ha hr1 hrj hjt ht hr he

theorem source_subsolution :
    tot α b z j ≤ inpT hp b z j + nxt α t j (hole α b z) + diagD α j (hole α b z) := by
  have h1 := hr1.trans hrj
  have hL := isLen_len hp ha
  have hj : (j:ℕ∞) ≤ len α := (show (j:ℕ∞) ≤ t by exact_mod_cast hjt).trans ht
  rw [tot_eq hp ha b z h1 hj]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  unfold nxt
  by_cases hl : (j:ℕ∞) < len α
  · have hs := sg_succ (hL.adm (by omega) (hL.succ_le hl)) (Nat.lt_succ_self j)
    rw [ite_eq_left hl, hs]
    by_cases hjt' : j < t
    · rw [ite_eq_right (hr j hrj hjt'), ite_eq_left hjt', sg_sq, one_smul]
    · have hh : (row α j).sw := by
        rw [show t = j by omega] at he
        exact he.resolve_right hl.ne
      rw [ite_eq_left hh, ite_eq_right hjt', neg_mul, sg_sq, neg_one_smul]
      exact neg_nonpos.2 (cvE_pos _ _ (hole_nn hp ha b z _))
  · rw [ite_eq_right hl, ite_eq_right (show ¬ j < t from fun h =>
      hl ((show (j:ℕ∞) < t by exact_mod_cast h).trans_le ht))]

theorem cap_solution :
    capT α b z r j = mr α j • (upperIn hp b z r j +
      nxt α t j (capT α b z r) + diagD α j (capT α b z r)) := by
  have hL := isLen_len hp ha
  have hj : (j:ℕ∞) ≤ len α := (show (j:ℕ∞) ≤ t by exact_mod_cast hjt).trans ht
  have hr' : ∀ i, r ≤ i → i < j → ¬ (row α i).sw :=
    fun i h1 h2 => hr i h1 (h2.trans_le hjt)
  unfold upperIn nxt diagD
  rcases lt_or_eq_of_le hjt with hlt|heq
  · have hj' : (j:ℕ∞) < len α := (show (j:ℕ∞) < t by exact_mod_cast hlt).trans_le ht
    have hd := hL.d_pos _ (hr1.trans hrj) hj'
    rw [ite_eq_left hlt, ite_eq_right (hr j hrj hlt), add_zero, mr_ord hd, one_smul,
      ← cap_next hp ha b z hr1 hrj hj hr' hj' (hr j hrj hlt)]
    exact cap_step hp ha b z hr1 hrj hj hr' hd
  · subst t
    rw [ite_eq_right (lt_irrefl j), add_zero]
    rcases he with hs|he
    · rw [ite_eq_left hs, mr_ord hs.1, one_smul]
      exact cap_step hp ha b z hr1 hrj hj hr' hs.1
    · have hd := (hL.last j he.symm).2
      have hs : ¬ (row α j).sw := fun s => s.1.ne' hd
      rw [ite_eq_right hs, add_zero, show mr α j = 2 from ite_eq_left hd]
      exact cap_end hp ha b z hr1 hrj hj hr' hd

end XXZ.AnnalsGibbs.TBA.Plane.Direct
