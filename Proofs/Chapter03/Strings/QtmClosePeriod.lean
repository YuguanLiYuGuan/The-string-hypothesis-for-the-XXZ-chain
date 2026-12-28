import StringsIX.ReturnIXSimilarity
import StringsIX.ImpReflect

/-! The shift in the spectral variable contributes one factor
(-1)^p at a diagonal site. An off-diagonal site changes the
height by one. On a closed path these signs give the length
of the expanded column, which is even. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
variable (c : Resonance.Model) {ι : Type} [DecidableEq ι]

def weights := Q.hyperbolic c.t

theorem shift_eta : (weights c).η = c.eta 0 := c.eta_zero.symm

theorem shift_physical : Physical (weights c) := Physical.sinh c.t

theorem shift_nonzero : (weights c).s (weights c).η ≠ 0 := c.hn

theorem phase_double (k : ℕ) : c.phase^(k+k) = 1 := by
  rw [← two_mul,pow_mul,pow_two,c.phase_sq,one_pow]

theorem diag_period (v : ℂ) (k : ℕ) :
    sinh (v+c.s*c.eta 0 + k*c.eta 0) = c.phase*sinh (v+k*c.eta 0) := by
  rw [c.orbit,add_right_comm,Inversion.Reorder.Fusion.Ends.sinh_period]
  rfl

theorem ordered_period (m : ℕ) (v : ι → ℂ) (a : List ι) (w : SpinAmplitudes ι)
    (k l : ℕ) (x : ι → Bool) :
    ordered sinh m (c.eta 0) (fun i => v i + c.s*c.eta 0) a (slot k w) l x =
      c.phase^(a.length+k+l)*ordered sinh m (c.eta 0) v a (slot k w) l x := by
  induction a generalizing l x with
  | nil =>
    by_cases h : l = k
    · simp [ordered,slot,h,phase_double]
    simp [ordered,slot,h]
  | cons i a ih =>
    have hd : c.phase^(a.length+1+k+l) = c.phase*c.phase^(a.length+k+l) := by
      rw [show a.length+1+k+l = a.length+k+l+1 by omega,pow_succ,mul_comm]
    have hu : c.phase^(a.length+k+(l+1)) = c.phase^(a.length+1+k+l) := by
      rw [show a.length+k+(l+1) = a.length+1+k+l by omega]
    have hl (h : 0 < l) : c.phase^(a.length+k+(l-1)) = c.phase^(a.length+1+k+l) := by
      rw [show a.length+1+k+l = a.length+k+(l-1)+2 by omega,pow_add c.phase _ 2,pow_two,
        c.phase_sq,mul_one]
    change localAction sinh m (c.eta 0) (v i+c.s*c.eta 0) i
        (ordered sinh m (c.eta 0) (fun i => v i+c.s*c.eta 0) a (slot k w)) l x =
      c.phase^(a.length+1+k+l) * localAction sinh m (c.eta 0) (v i) i
        (ordered sinh m (c.eta 0) v a (slot k w)) l x
    by_cases h : 0 < l
    · simp only [localAction,ite_eq_left h,ih,diag_period,hu,hl h,hd]
      split_ifs <;> ring
    simp only [localAction,ite_eq_right h,ih,diag_period,hu,hd]
    split_ifs <;> ring

omit [DecidableEq ι] in
theorem shift_period (ξ : ι → ℂ) (m : ℕ) (y : ℂ) :
    shifted (weights c) ξ m (y-2*c.s*c.eta 0) =
      fun i => shifted (weights c) ξ m y i + c.s*c.eta 0 := by
  funext i
  unfold shifted
  ring

theorem column_period {n : ℕ} (z : ℝ) (ξ : ι → ℂ) (a : List ι) (ha : a.length = n+n)
    (m : ℕ) (y : ℂ) (w : SpinAmplitudes ι) (x : ι → Bool) :
    column (weights c) z ξ a m (y-2*c.s*c.eta 0) w x =
      column (weights c) z ξ a m y w x := by
  rw [column,column,shift_period,shift_eta]
  rw [show (weights c).s = sinh from rfl]
  apply congrArg (fun z' : ℂ => twist z m * z')
  rw [action,action]
  apply Finset.sum_congr rfl
  intro k _
  rw [ordered_period,ha,add_assoc (n+n),pow_add c.phase (n+n),phase_double,phase_double,one_mul,one_mul]

theorem q_period {n : ℕ} (z : ℝ) (B : Frame ι) (ha : B.a.length = n+n) (d : ℕ) (y : ℂ) :
    B.q (weights c) z d (y-2*c.s*c.eta 0) = B.q (weights c) z d y := by
  cases d with
  | zero => rw [B.zero,B.zero]
  | succ m => rw [B.succ,B.succ,column_period c z B.ξ B.a ha]

def height (a : Bool) := if a then c.s else 0
def spinCount (a : Bool) (l : List ι) (x : ι → Bool) : ℕ :=
  (l.map (fun i => if a = x i then 1 else 0)).sum

theorem end_step (v : ℂ) (i : ι) (w : Aux ι) (a : Bool) (x : ι → Bool) :
    localAction sinh c.s (c.eta 0) v i w (height c a) x =
      c.spinSign a (x i) * sinh v * w (height c a) x := by
  have h : sinh (v+c.s*c.eta 0) = c.phase * sinh v := by
    rw [c.orbit,Inversion.Reorder.Fusion.Ends.sinh_period]
    rfl
  cases a <;> cases hx : x i <;>
    simp [height,localAction,hx,Resonance.Model.spinSign,h,c.last_zero]

theorem end_product (v : ι → ℂ) (l : List ι) (w : Aux ι) (a : Bool) (x : ι → Bool) :
    ordered sinh c.s (c.eta 0) v l w (height c a) x =
      c.phase^(spinCount a l x) * (l.map (fun i => sinh (v i))).prod * w (height c a) x := by
  induction l with
  | nil => simp [spinCount,ordered]
  | cons i l ih =>
    change localAction sinh c.s (c.eta 0) (v i) i (ordered sinh c.s (c.eta 0) v l w)
      (height c a) x = _
    have hh : c.spinSign a (x i) = c.phase^(if a = x i then (1:ℕ) else 0) := by
      by_cases ha : a = x i <;> simp [Resonance.Model.spinSign,ha]
    rw [end_step,ih,hh]
    simp only [spinCount,List.map_cons,List.sum_cons,List.prod_cons,pow_add]
    ring

theorem end_slot (v : ι → ℂ) (l : List ι) (w : SpinAmplitudes ι) (a : Bool)
    (x : ι → Bool) {n : ℕ} (hc : spinCount a l x = n) :
    ordered sinh c.s (c.eta 0) v l (slot (height c a) w) (height c a) x =
      (-1:ℂ)^(c.p*n) * (l.map (fun i => sinh (v i))).prod * w x := by
  rw [end_product,hc,pow_mul]
  simp [slot,Resonance.Model.phase]

#print axioms XXZ.StringsIX.QtmClose.end_product
#print axioms XXZ.StringsIX.QtmClose.end_slot
#print axioms XXZ.StringsIX.QtmClose.ordered_period
#print axioms XXZ.StringsIX.QtmClose.column_period
#print axioms XXZ.StringsIX.QtmClose.q_period
end XXZ.StringsIX.QtmClose
end
