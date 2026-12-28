import XXZ.PhaseFourSiteFusionSpin

/-! Extra-site fusion in the proof of Proposition 5.6. The same
recursion works from either endpoint. We multiply by both quantum
factorials before specializing the anisotropy to a root of unity. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable (η d : ℂ)

def f (n : ℕ) := ∏ i ∈ range n, Spin.p η (i+1)
def seg (x : ℂ) (n : ℕ) := ∏ i ∈ range n, sinh (x+i*η)

theorem f_next (n : ℕ) : f η (n+1) = f η n * Spin.p η (n+1) := prod_range_succ _ _

theorem seg_next (x : ℂ) (n : ℕ) :
    seg η x (n+1) = seg η x n * sinh (x+n*η) := prod_range_succ _ _

theorem seg_first (x : ℂ) (n : ℕ) :
    seg η x (n+1) = sinh x * seg η (x+η) n := by
  rw [seg,prod_range_succ',mul_comm]
  simp only [Nat.cast_zero,zero_mul,add_zero]
  rw [seg]
  apply congrArg (sinh x * ·)
  refine prod_congr rfl fun i _ => ?_
  apply congrArg sinh
  push_cast
  ring

theorem add (a j : ℕ) (x : ℂ) :
    Spin.p η a * sinh (x-j*η) + Spin.p η j * sinh (x+a*η) =
    Spin.p η (a+j) * sinh x := by
  rw [Spin.p,Spin.p,Spin.p,Nat.cast_add,add_mul,sinh_add (a*η),sinh_sub,sinh_add x]
  ring

/-- A word of length m, j inputs different from the prescribed output.
In either orientation, d is the initial offset. At the first site the
final offset is d+jη. The first factor acts last. -/
def paths (m : ℕ) : ℂ → ℕ → ℂ :=
  Nat.rec (motive:=fun _ => ℂ → ℕ → ℂ)
  (fun _ j => if j = 0 then 1 else 0)
  (fun _ r v j => sinh (v-(d+j*η)) * r (v+η) j +
    if j = 0 then 0 else sinh (d+j*η) * r (v+η) (j-1)) m

theorem paths_succ (m : ℕ) (v : ℂ) (j : ℕ) :
    paths η d (m+1) v j = sinh (v-(d+j*η)) * paths η d m (v+η) j +
      if j = 0 then 0 else sinh (d+j*η) * paths η d m (v+η) (j-1) := rfl

theorem beyond (m j : ℕ) (v : ℂ) (h : m < j) : paths η d m v j = 0 := by
  induction m generalizing v j with
  | zero => exact ite_eq_right (by omega : ¬j=0)
  | succ m ih =>
    rw [paths_succ,ih j _ (by omega),ih (j-1) _ (by omega)]
    simp

theorem diagonal (m : ℕ) (v : ℂ) : paths η d m v 0 = seg η (v-d) m := by
  induction m generalizing v with
  | zero => simp [paths,seg]
  | succ m ih =>
    rw [paths_succ,ih,seg_first]
    simp [show v+η-d=v-d+η by ring]

theorem alternate (m : ℕ) (v : ℂ) : paths η d m v m = seg η (d+η) m := by
  induction m generalizing v with
  | zero => simp [paths,seg]
  | succ m ih =>
    rw [paths_succ,beyond _ _ _ _ _ (by omega),ite_eq_right (Nat.succ_ne_zero m),
      Nat.add_sub_cancel,ih,seg_next]
    rw [show d+((m+1:ℕ):ℂ)*η=d+η+↑m*η by push_cast;ring]
    ring

#print axioms add
#print axioms diagonal
#print axioms alternate
end XXZ.StringsIX.Highest.Ends
end
