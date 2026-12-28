import XXZ.PhaseFourGAngleAssignmentGeometry
import XXZ.PhaseFourFusionMovement

/-! Step 70, step70_fusion.md §§5–6. On the two angular intervals
selected by a Euclidean subtraction, identify the first strictly
closer edges to the left and to the right. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
open Fusion StringAngles
local instance period : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

variable {α x : ℝ} {j : ℕ}

private theorem eq_period {s t : ℝ} (m : ℤ) (h : s = t + m*(2*π)) :
    (s:CircleAngle) = (t:CircleAngle) := by
  rw [h,← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,
    smul_zero,add_zero]

private theorem coe_small {y : ℝ} (h : |y| ≤ π) : ‖(y:CircleAngle)‖ = |y| := by
  rw [AddCircle.norm_coe_eq_abs_iff (2*π) two_pi_pos.ne',abs_of_pos two_pi_pos]
  linarith

private theorem edge_score (α x : ℝ) (k : ℤ) :
    score α ((π+π*x:ℝ):CircleAngle) k =
      ‖((π+π*x+2*(k:ℝ)*(π*α):ℝ):CircleAngle) - (π:CircleAngle)‖ := by
  rw [score,turn,show 2*(k:ℝ)*(π*α) = k*(2*π*α) by ring,
    ← zsmul_eq_mul]
  simp only [AddCircle.coe_add,AddCircle.coe_zsmul]
  congr 1
  abel

private theorem large_score {y : ℝ} (hp : 0 < x) (hy : |y| < π*(1-x)) :
    π*x < ‖(y:CircleAngle)-(π:CircleAngle)‖ := by
  have hb := norm_sub_norm_le (π:CircleAngle) (y:CircleAngle)
  rw [norm_sub_rev,coe_small (by rw [abs_of_pos pi_pos]),abs_of_pos pi_pos,
    coe_small (by nlinarith [mul_pos pi_pos hp] : |y| ≤ π)] at hb
  linarith

private theorem middle_bound {w A B : ℝ} (hx : A < x) (hu : x < A+B)
    (hw : |w| ≤ π*(1-A-2*B)) : |w+π*(x-A)| < π*(1-x) := by
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_of_pos (mul_pos pi_pos (sub_pos.mpr hx))]
  linarith [mul_lt_mul_of_pos_left hu pi_pos]

private theorem right_edge_score {p : Pair} (hs : PairInterior α p)
    (ha : 0 < p.a α) (hx : p.a α < x) (hu : x < p.a α+p.b α)
    {k : ℕ} (hk : 0 < k) (hk' : k < p.u) :
    π*x < score α ((π+π*x:ℝ):CircleAngle) k := by
  let w := node α p.u (π*(1-p.m)) k
  have hh := middle_bound hx hu (hs.1 k hk hk')
  rw [edge_score,eq_period (t:=principal w+π*(x-p.a α))
    (⌊(w+π)/(2*π)⌋+p.m) (by
      have ht := principal_add w
      have hw : w = π*(1-p.m)+(2*(k:ℝ)-p.u)*(π*α) := rfl
      rw [Pair.a]
      push_cast
      linarith)]
  exact large_score (ha.trans hx) hh

private theorem left_edge_score {p : Pair} (hs : PairInterior α p)
    (hb : 0 < p.b α) (hx : p.b α < x) (hu : x < p.a α+p.b α)
    {k : ℕ} (hk : 0 < k) (hk' : k < p.v) :
    π*x < score α ((π+π*x:ℝ):CircleAngle) (-(k:ℤ)) := by
  let w := node α p.v (π*(1-p.n)) k
  have hh : |-principal w| ≤ π*(1-p.b α-2*p.a α) := by
    rw [abs_neg]
    exact hs.2 k hk hk'
  rw [edge_score,eq_period (t:= -principal w+π*(x-p.b α))
    (1-p.n-⌊(w+π)/(2*π)⌋) (by
      have ht := principal_add w
      have hw : w = π*(1-p.n)+(2*(k:ℝ)-p.v)*(π*α) := rfl
      rw [Pair.b]
      push_cast
      linarith)]
  exact large_score (hb.trans hx) (middle_bound hx (by linarith) hh)

private theorem side_score {s A : ℝ} (ha : 0 < A) (hx : A < x) (hu : x < 1)
    (h : (s:CircleAngle) = ((π+π*(x-2*A):ℝ):CircleAngle)) :
    ‖(s:CircleAngle)-(π:CircleAngle)‖ = π*|x-2*A| ∧ π*|x-2*A| < π*x := by
  have hh : |x-2*A| < x := abs_lt.mpr ⟨by linarith,by linarith⟩
  refine ⟨?_,mul_lt_mul_of_pos_left hh pi_pos⟩
  rw [h,AddCircle.coe_add,add_sub_cancel_left,coe_small,
    abs_mul,abs_of_pos pi_pos]
  rw [abs_mul,abs_of_pos pi_pos]
  exact (mul_lt_of_lt_one_right pi_pos (hh.trans hu)).le

private theorem three_allowed {f : ℤ → ℝ} {a b : ℤ} (ha : a < 0) (hb : 0 < b)
    (hl : f a < f 0) (hr : f b < f 0)
    (hh : ∀ k, a < k → k < b → k ≠ 0 → f 0 < f k) :
    Allowed f a 0 ∧ Allowed f 0 b ∧ Allowed f a b := by
  have hv : Allowed f a b := by
    refine ⟨ha.trans hb,fun k h₁ h₂ => ?_⟩
    by_cases hk : k = 0
    · subst k
      exact ⟨hl,hr⟩
    · exact ⟨hl.trans (hh k h₁ h₂ hk),hr.trans (hh k h₁ h₂ hk)⟩
  have hp : Pivot f a 0 b := ⟨ha,hb,hh⟩
  exact ⟨(hp.children hv).1,(hp.children hv).2,hv⟩

theorem firstEdges_plus (hα : α ∈ Ioo (0:ℝ) 1)
    (hx : (state α j).larger α < x) (hs : x < (state α j).a α + (state α j).b α) :
    let p := state α j
    let f := score α ((π+π*x:ℝ):CircleAngle)
    Allowed f (-(p.v:ℤ)) 0 ∧ Allowed f 0 p.u ∧ Allowed f (-(p.v:ℤ)) p.u ∧
    f (-(p.v:ℤ)) = π*|x-2*p.b α| ∧ f 0 = π*x ∧ f p.u = π*|x-2*p.a α| := by
  let p := state α j
  let f := score α ((π+π*x:ℝ):CircleAngle)
  have ht := state_active hα j
  have hu : x < 1 := hs.trans_le (active_sum ht)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hx
  have hz : f 0 = π*x := by
    simp only [f,score,zero_smul,add_zero,AddCircle.coe_add,add_sub_cancel_left]
    have he : |π*x| = π*x := abs_of_pos (mul_pos pi_pos (ht.1.1.trans ha))
    rw [coe_small (he.trans_le (mul_lt_of_lt_one_right pi_pos hu).le),he]
  have hl : f (-(p.v:ℤ)) = π*|x-2*p.b α| ∧ π*|x-2*p.b α| < π*x := by
    unfold f
    rw [edge_score]
    apply side_score ht.2.1 hb hu
    apply eq_period (-(p.n:ℤ))
    unfold Pair.b p
    push_cast
    ring
  have hr : f p.u = π*|x-2*p.a α| ∧ π*|x-2*p.a α| < π*x := by
    unfold f
    rw [edge_score]
    apply side_score ht.1.1 ha hu
    apply eq_period p.m
    unfold Pair.a p
    push_cast
    ring
  have hd := stateInterior hα j
  have hall := three_allowed (f:=f) (neg_neg_of_pos (show (0:ℤ) < p.v by exact_mod_cast p.hv))
    (show (0:ℤ) < p.u by exact_mod_cast p.hu) (hl.1.trans_lt (hl.2.trans_eq hz.symm))
    (hr.1.trans_lt (hr.2.trans_eq hz.symm)) (by
      intro k hk hk' hne
      rw [hz]
      rcases lt_or_gt_of_ne hne with h|h
      · rw [show k = -(((-k).toNat):ℤ) by omega]
        exact left_edge_score hd ht.2.1 hb hs (by omega) (by change _ < p.v; omega)
      · rw [show k = (k.toNat:ℤ) by omega]
        exact right_edge_score hd ht.1.1 ha hs (by omega) (by change _ < p.u; omega))
  exact ⟨hall.1,hall.2.1,hall.2.2,hl.1,hz,hr.1⟩

theorem score_reflection (α x : ℝ) (k : ℤ) :
    score α ((π-π*x:ℝ):CircleAngle) k = score α ((π+π*x:ℝ):CircleAngle) (-k) := by
  rw [score,score,AddCircle.coe_sub,AddCircle.coe_add,neg_smul,← norm_neg]
  congr 1
  abel

private theorem allowed_reflection {α x : ℝ} {a b : ℤ}
    (h : Allowed (score α ((π+π*x:ℝ):CircleAngle)) a b) :
    Allowed (score α ((π-π*x:ℝ):CircleAngle)) (-b) (-a) := by
  refine ⟨neg_lt_neg h.1,fun k hk hk' => ?_⟩
  have hh := h.2 (-k) (by omega) (by omega)
  simp only [score_reflection,neg_neg]
  exact ⟨hh.2,hh.1⟩

theorem firstEdges_minus (hα : α ∈ Ioo (0:ℝ) 1)
    (hx : (state α j).larger α < x) (hs : x < (state α j).a α + (state α j).b α) :
    let p := state α j
    let f := score α ((π-π*x:ℝ):CircleAngle)
    Allowed f (-(p.u:ℤ)) 0 ∧ Allowed f 0 p.v ∧ Allowed f (-(p.u:ℤ)) p.v ∧
    f (-(p.u:ℤ)) = π*|x-2*p.a α| ∧ f 0 = π*x ∧ f p.v = π*|x-2*p.b α| := by
  obtain ⟨hl,hr,ha,hb,hz,hu⟩ := firstEdges_plus hα hx hs
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [neg_zero] using allowed_reflection hr
  · simpa only [neg_zero,neg_neg] using allowed_reflection hl
  · simpa only [neg_neg] using allowed_reflection ha
  · simpa only [score_reflection,neg_neg] using hu
  · simpa only [score_reflection,neg_zero] using hz
  · simpa only [score_reflection] using hb

private def smaller (α : ℝ) (j : ℕ) := min ((state α j).a α) ((state α j).b α)
private def total (α : ℝ) (j : ℕ) := (state α j).a α + (state α j).b α

private theorem total_next (hi : Irrational α) (j : ℕ) :
    total α (j+1) = (state α j).larger α ∧
    total α (j+1) = total α j - smaller α j := by
  rcases lt_or_gt_of_ne ((state α j).no_tie hi) with h|h
  · simp only [total,smaller,state,Pair.advance,ite_eq_right (not_lt.mpr h.le),
      ite_eq_left h,Pair.a_right,Pair.b_right,Pair.larger,max_eq_right h.le,min_eq_left h.le]
    constructor <;> ring
  · simp only [total,smaller,state,Pair.advance,ite_eq_left h,Pair.a_left,Pair.b_left,
      Pair.larger,max_eq_left h.le,min_eq_right h.le]
    constructor <;> ring

private theorem small_next (hi : Irrational α) {j : ℕ}
    (h : 2*smaller α j ≤ (state α j).larger α) : smaller α (j+1) = smaller α j := by
  rcases lt_or_gt_of_ne ((state α j).no_tie hi) with hp|hp
  · simp only [smaller,Pair.larger,min_eq_left hp.le,max_eq_right hp.le] at h
    simp only [smaller,state,Pair.advance,ite_eq_right (not_lt.mpr hp.le),ite_eq_left hp,
      Pair.a_right,Pair.b_right,min_eq_left hp.le]
    exact min_eq_left (by linarith)
  · simp only [smaller,Pair.larger,min_eq_right hp.le,max_eq_left hp.le] at h
    simp only [smaller,state,Pair.advance,ite_eq_left hp,Pair.a_left,Pair.b_left,min_eq_right hp.le]
    exact min_eq_right (by linarith)

private theorem small_eventually (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) : ∃ k, smaller α (n+k) < δ := by
  by_contra! h
  have hb (k : ℕ) : total α (n+k)+k*δ ≤ total α n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.cast_succ,(total_next hi _).2]
      linarith [h k]
  obtain ⟨k,hk⟩ := exists_nat_gt (total α n/δ)
  rw [div_lt_iff₀ hd] at hk
  have ht := state_active hα (n+k)
  linarith [hb k,show 0 < total α (n+k) from add_pos ht.1.1 ht.2.1]

theorem exists_larger_lt (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hx : 0 < x) :
    ∃ j, (state α j).larger α < x := by
  by_contra! h
  obtain ⟨j,hj⟩ := small_eventually hα hi (half_pos hx) 0
  rw [zero_add] at hj
  have hb (k : ℕ) : smaller α (j+k) = smaller α j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,small_next hi (by linarith [h (j+k)] : 2*smaller α (j+k) ≤ _),ih]
  have h0 := state_active hα j
  obtain ⟨k,hk⟩ := small_eventually hα hi
    (show 0 < smaller α j from lt_min h0.1.1 h0.2.1) j
  exact hk.ne (hb k)

theorem larger_partition (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (hx : x ∈ Ioo (0:ℝ) 1) :
    (∃ j, x = (state α j).larger α) ∨
    (∃ j, (state α j).larger α < x ∧ x < (state α j).a α + (state α j).b α) := by
  classical
  by_cases he : ∃ j, x = (state α j).larger α
  · exact Or.inl he
  have hd := exists_larger_lt hα hi hx.1
  refine Or.inr ⟨Nat.find hd,Nat.find_spec hd,?_⟩
  change x < total α (Nat.find hd)
  cases hj : Nat.find hd with
  | zero => simpa [total,state,Pair.start,Pair.a,Pair.b] using hx.2
  | succ j =>
    rw [(total_next hi j).1]
    have hm : ¬ (state α j).larger α < x := Nat.find_min hd (show j < Nat.find hd by omega)
    exact lt_of_le_of_ne (le_of_not_gt hm) (fun h => he ⟨j,h⟩)

end XXZ.Step70.Angles
end
