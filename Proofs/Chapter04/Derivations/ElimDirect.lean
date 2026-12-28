import AFOElimRun

/-! The fixed point needed by the simultaneous iteration on a run.
Only the norm at the right end is needed to construct it. No row
comparison from the older elimination proof is used. -/
set_option autoImplicit false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
  [IsOrderedAddMonoid E] [NormedSpace ℝ E] [CompleteSpace E]
  {J r t : ℕ} (R : Rows E J)

theorem run_norm {j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t) (ht : t ≤ J)
    (hs : ∀ i, j ≤ i → i < t → ¬ R.sw i)
    (hb : ‖R.P (J-t) t‖ ≤ 1/2) :
    ‖R.q j * R.P (J-j) j‖ ≤ 1/2 ∧ ‖R.W (J-j) j‖ ≤ 1 := by
  induction hjt using Nat.decreasingInduction with
  | self =>
    rcases ht.eq_or_lt with rfl|h
    · rw [Nat.sub_self]
      have hp := R.P₀_norm
      exact ⟨hp, ((show Pos (R.W 0 _) from
        ((geo_pos ((R.q_pos _).mul R.P₀_pos) (hp.trans_lt (by norm_num))).mul
          (R.q_pos _)).mul (R.s_pos _)).opNorm_le R.last).trans (R.V_norm _)⟩
    · have hq := R.q_norm hj h
      have hn := (norm_mul_le _ _).trans
        ((mul_le_mul hq hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      refine ⟨hn, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_⟩
      change ‖geo (R.q t * R.P (J-t) t) (R.q t (R.s t x))‖ ≤ _
      have h₁ := (R.s t).le_of_opNorm_le (R.s_norm t) x
      have h₂ := (R.q _).le_of_opNorm_le hq (R.s t x)
      exact (geo_apply_norm hn _).trans (by linarith)
  | of_succ i hi ih =>
    have hv := (ih (by omega) (fun a ha => hs a (by omega))).2
    have hp : ‖R.P (J-i) i‖ ≤ 1/2 := by
      rw [show J-i = J-(i+1)+1 by omega, R.P_succ, ite_eq_right (hs i le_rfl hi)]
      exact (norm_mul_le _ _).trans
        ((mul_le_mul (R.s_norm _) hv (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
    have hq := R.q_norm hj (hi.trans_le ht)
    have hn := (norm_mul_le _ _).trans
      ((mul_le_mul hq hp (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    refine ⟨hn, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_⟩
    change ‖geo (R.q i * R.P (J-i) i) (R.q i (R.s i x))‖ ≤ _
    have h₁ := (R.s i).le_of_opNorm_le (R.s_norm i) x
    have h₂ := (R.q i).le_of_opNorm_le hq (R.s i x)
    exact (geo_apply_norm hn _).trans (by linarith)

def walk (r : ℕ) (f : E) : ℕ → E
 | 0 => f
 | i+1 => if i+1 < r then f else R.W (J-(i+1)) (i+1) (walk r f i)

theorem fixed_from_end (hr : 1 ≤ r) (ht : r ≤ t) (hJ : t ≤ J)
    (hs : ∀ i, r ≤ i → i < t → ¬ R.sw i)
    (hb : ‖R.P (J-t) t‖ ≤ 1/2) (f : E) :
    ∃ H : ℕ → E, H r = R.W (J-r) r f ∧
      ∀ j, r ≤ j → j ≤ t → H j = sweep R r t f H j := by
  have init : walk R r f (r-1) = f := by
    cases h : r-1 with
    | zero => rfl
    | succ n => rw [walk, ite_eq_left (by omega)]
  have step (i : ℕ) (hi : r ≤ i) :
      walk R r f i = R.W (J-i) i (walk R r f (i-1)) := by
    cases i with
    | zero => omega
    | succ i => rw [walk, ite_eq_right (by omega), Nat.add_sub_cancel]
  refine ⟨walk R r f, by rw [step r le_rfl,init], ?_⟩
  intro i hi hi'
  have hn := (run_norm R (hr.trans hi) hi' hJ (fun j h => hs j (hi.trans h)) hb).1
  have hleft : (if i = r then f else walk R r f (i-1)) = walk R r f (i-1) := by
    split
    · subst i; exact init.symm
    · rfl
  have hright : (if i < t then R.s (i+1) (walk R r f (i+1))
      else R.P (J-t) t (walk R r f t)) = R.P (J-i) i (walk R r f i) := by
    rcases hi'.eq_or_lt with rfl|hlt
    · rw [ite_eq_right (lt_irrefl _)]
    rw [ite_eq_left hlt, step (i+1) (by omega),Nat.add_sub_cancel]
    conv_rhs => rw [show J-i = J-(i+1)+1 by omega,R.P_succ,ite_eq_right (hs i hi hlt)]
    rfl
  unfold sweep
  rw [hleft,hright,map_add, step i hi]
  exact geo_eq (hn.trans_lt (by norm_num)) (R.q i (R.s i (walk R r f (i-1))))

#print axioms run_norm
#print axioms fixed_from_end
end XXZ.AnnalsGibbs.TBA.Plane.Direct
