import XXZ.PhaseFourSiteJacApprox
import XXZ.PhaseFourSmoothMain

/-! Compare the actual whole-string phase with the smooth field
of step 70, assignment §6. The roots outside this string remain
fixed and are retained with their original multiplicities. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Smooth
open Volume Volume.Window Angles.Phase
variable {n q b p a : ℕ} {w : Window n q b p a}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ} (A : w.Arrangement d)

def peers (x : Mark d) : Finset (Fin q) :=
  (univ.erase (A.member x)).filter fun j => (A.member.symm j).1=x.1

theorem peer_count (x : Mark d) : (peers A x).card ≤ d x.1 := by
  rw [←card_range (d x.1)]
  refine card_le_card_of_injOn (fun j => (A.member.symm j).2.val) ?_ ?_
  · intro j hj
    have h : (A.member.symm j).1=x.1 := (mem_filter.mp hj).2
    change (A.member.symm j).2.val ∈ range (d x.1)
    rw [mem_range,←h]
    exact (A.member.symm j).2.isLt
  intro j hj k hk he
  have h₁ : (A.member.symm j).1=x.1 := (mem_filter.mp hj).2
  have h₂ : (A.member.symm k).1=x.1 := (mem_filter.mp hk).2
  exact A.member.symm.injective (mark_ext (h₁.trans h₂.symm) he)

theorem separate (x : Mark d) (f g : Fin q → ℂ) :
    (∑ j ∈ univ.erase (A.member x),
      if (A.member.symm j).1=x.1 then f j else g j) =
        (∑ j ∈ peers A x, f j) + ∑ j ∈ others A x.1, g j := by
  have hh : ((univ.erase (A.member x)).filter fun j => ¬(A.member.symm j).1=x.1)
      = others A x.1 := by
    ext j
    simp only [mem_filter,mem_erase,others,mem_univ,and_true,true_and,ne_eq]
    exact and_iff_right_of_imp (fun hj he => hj (by rw [he,Equiv.symm_apply_apply]))
  rw [←sum_filter_add_sum_filter_not _ (fun j => (A.member.symm j).1=x.1),hh]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_)
  · exact ite_eq_left (mem_filter.mp hj).2
  exact ite_eq_right (mem_filter.mp hj).2

def selfTerm (x : Mark d) (e : Bool) :=
  let k := A.member x
  w.ySpeed k e/(1+Step68.Shift.y w.η (w.v k) e) +
    ∑ j ∈ peers A x, 2*halfCoth (w.fullArg k e+w.v j)

theorem position_source (w : Window n q b p a) (k : Fin q) (e : Bool) :
    2*w.v k+(if e then w.η else -w.η)=2*w.leftArg k e := by
  cases e <;> simp [leftArg] <;> ring

theorem position_other (w : Window n q b p a) (k : Fin q) (e : Bool) :
    2*w.v k+2*(if e then w.η else -w.η)=2*w.fullArg k e := by
  cases e <;> simp [fullArg] <;> ring

theorem force_exact (x : Mark d) (e : Bool) :
    A.slopeRow n x e = force A x.1 n (2*w.v (A.member x)) w.η e - selfTerm A x e := by
  let k := A.member x
  have hs := separate A x (fun j => 2*halfCoth (w.fullArg k e+w.v j))
    (fun j => w.zSpeed k e/(Step68.Shift.z w.η (w.v k) e-w.root j))
  unfold Arrangement.slopeRow force selfTerm
  dsimp only
  rw [hs,position_source,position_other]
  simp only [fixedLog,extensive,scatter,Angles.Phase.X,mul_div_cancel_left₀ _
    (two_ne_zero' ℂ),mul_one,k,ySpeed,zSpeed]
  change _ = 2*(n:ℂ)*(sinh (2*w.leftArg k e)/2/Step68.Shift.y w.η (w.v k) e)-
    (∑ j, w.zSpeed k e/(Step68.Shift.z w.η (w.v k) e-w.r j))-
    (∑ j ∈ others A x.1, w.zSpeed k e/(Step68.Shift.z w.η (w.v k) e-w.root j))-
    (w.ySpeed k e/(1+Step68.Shift.y w.η (w.v k) e)+
      ∑ j ∈ peers A x, 2*halfCoth (w.fullArg k e+w.v j))
  unfold ySpeed zSpeed
  ring

end XXZ.Step70.Smooth
end

/-! Uniform bound for the terms omitted by force. In particular
the cost here depends only on the strip and the string length.
The polynomial separation parameter K does not occur on the right. -/
noncomputable section
open Complex Finset
namespace XXZ.Step70.Smooth
open Volume Volume.Window Angles.Phase
variable {n q b p a : ℕ} {w : Window n q b p a} {l H K : ℝ}
  {ι : Type} [DecidableEq ι] {d : ι → ℕ} (A : w.Arrangement d)

def selfCost (l H : ℝ) := Real.exp (2*H)*(2/l)

theorem selfCost_pos (hl : 0 < l) (H : ℝ) : 0 < selfCost l H := by
  unfold selfCost;positivity

theorem single_source {u : ℂ} (hl : 0 < l) (hu : l ≤ u.re) (hh : u.re ≤ 2*H) :
    ‖sinh (2*u)/2/(1+Step68.Shift.base u)‖ ≤ selfCost l H := by
  have hm := hyperbolic (hl.le.trans hu)
  have hb : l/2 ≤ ‖cosh u‖ := by
    linarith only [Real.add_one_le_exp u.re,hm.2.2.1,hu]
  have hn := norm_pos_iff.mp ((half_pos hl).trans_le hb)
  have hi := inv_anti₀ (half_pos hl) hb
  rw [inv_div] at hi
  have he : 1+Step68.Shift.base u = cosh u^2 := eq_sub_iff_add_eq.mp (cosh_sq_sub_sinh_sq u).symm
  rw [he,show sinh (2*u)/2/(cosh u^2)=sinh u/cosh u by
    rw [sinh_two_mul];field_simp,div_eq_mul_inv,norm_mul,norm_inv]
  exact mul_le_mul (hm.2.1.trans (Real.exp_le_exp.mpr hh)) hi
    (by positivity) (Real.exp_pos _).le

theorem single_peer {u : ℂ} (hl : 0 < l) (hu : l ≤ u.re) (hh : u.re ≤ 2*H) :
    ‖2*halfCoth u‖ ≤ selfCost l H := by
  have h := (hyperbolic (hl.le.trans hu)).2.2.2.trans (Real.exp_le_exp.mpr hh)
  rw [halfCoth,←mul_div_assoc,mul_div_mul_left _ _ (two_ne_zero' ℂ),div_eq_mul_inv,norm_mul]
  exact mul_le_mul h (inverse_sinh hl hu) (norm_nonneg _) (Real.exp_pos _).le

theorem self_bound (r : w.Strip l H K) (x : Mark d) (e : Bool) :
    ‖selfTerm A x e‖ ≤ selfCost l H+d x.1*selfCost l H := by
  let k := A.member x
  have he : l ≤ (w.leftArg k e).re := by rw [r.left_real];exact r.lower k
  have hf : (w.leftArg k e).re ≤ 2*H := by
    rw [r.left_real];linarith only [r.upper k,r.high]
  unfold selfTerm
  dsimp only
  apply (norm_add_le _ _).trans
  refine add_le_add (single_source r.low he hf) ((norm_sum_le _ _).trans ?_)
  have h (j : Fin q) (_ : j ∈ peers A x) :
      ‖2*halfCoth (w.fullArg k e+w.v j)‖ ≤ selfCost l H := by
    apply single_peer r.low
    · rw [add_re,r.full_real];linarith only [r.lower k,r.lower j,r.low]
    rw [add_re,r.full_real];linarith only [r.upper k,r.upper j]
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (peer_count A x)) (selfCost_pos r.low H).le

end XXZ.Step70.Smooth
end

