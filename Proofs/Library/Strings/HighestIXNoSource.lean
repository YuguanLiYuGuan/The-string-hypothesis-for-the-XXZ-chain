import StringsIX.HighestIXSourceZero

/-! At zero source the projected trace is the ordinary one. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable (c : Resonance.Model) {n : ℕ}


theorem close_zero (v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (x : Singlet.State n)
    (m k : ℕ) (hk : k ≤ m) :
    close c 0 v u w (c.topHeight,x) m k =
    seg (c.eta 0) v m *
      ordered sinh m (c.eta 0) u (pairs n) (Spin.slot k (atTopHeight c w)) k x := by
  simp only [close,entry_zero,Nat.sub_add_cancel hk,ite_mul,zero_mul]
  rw [sum_eq_single k]
  · simp only [eq_self,true_and,sum_ite_eq,mem_univ,ite_true]
    rfl
  · intro j _ hj; simp [hj]
  intro h
  exact (h (mem_range.mpr (Nat.lt_succ_of_le hk))).elim

theorem raw_zero (v : ℂ) (u : Sites n → ℂ) (w : Vec c n) (x : Singlet.State n)
    (z : ℝ) (m : ℕ) :
    raw c 0 v u w (c.topHeight,x) z m =
      seg (c.eta 0) v m * (twist z m *
        action sinh m (c.eta 0) (exp z) u (pairs n) (atTopHeight c w) x) := by
  rw [raw,mul_left_comm _ (twist z m),action]
  apply congrArg (twist z m * ·)
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [close_zero c v u w x m k (Nat.le_of_lt_succ (mem_range.mp hk)),mul_left_comm]

theorem low_zero (r : ℂ) (hr : orbit c.s (c.eta 0) r ≠ 0)
    {z : ℝ} (a : Branch c z n) (u : Sites n → ℂ) (b : Fin n → ℂ) :
    lowValue c a r u b 0 =
      twist z (c.s-2) * action sinh (c.s-2) (c.eta 0) (exp z)
         (fun l => u l+c.eta 0) (pairs n) (a.top b) (Singlet.canonical n) := by
  rw [two_ends] at hr
  have hn := right_ne_zero_of_mul (left_ne_zero_of_mul hr)
  have hb : base c r 0+c.eta 0=(r-(((c.s-2:ℕ):ℂ)-1)*c.eta 0)/2 := by
    rw [base,Nat.cast_sub c.two_le];push_cast;ring
  rw [lowValue,innerTrace,distinguished,raw_zero,hb,product,mul_div_cancel_left₀ _ hn]
  rfl

#print axioms close_zero
#print axioms raw_zero
#print axioms low_zero
end XXZ.StringsIX.Highest.Ends
end
