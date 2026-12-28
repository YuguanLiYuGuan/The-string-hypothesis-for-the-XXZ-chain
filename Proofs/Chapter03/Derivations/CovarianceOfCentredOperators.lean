import AFOInsThird

/-! Uniform summability, including blocks that meet an end of the chain. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Refresh
open AnnalsGibbs Matrix Finset Product
open Gibbs Gibbs.Bond Gibbs.Centered Clu
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d R m : ℕ} {r : Bool} {b z Δ C c B t : ℝ}

def base (x : ℝ) (d : ℕ) := 1 + 2^d*(localSize x * localSize x)
def uniformNorm (x : ℝ) (d : ℕ) := base x d + errorSize x d 0
def decay (c : ℝ) := min c (Real.log 2) / 3
def pairCost (x C c : ℝ) (d : ℕ) :=
  let B := uniformNorm x d
  (B*B + (C*B*B + errorSize x d 0*(3*B))) * Real.exp (decay c * ((d:ℝ)+5))

theorem pos_error (x : ℝ) (d : ℕ) : 0 < errorSize x d 0 := by
  unfold errorSize localSize majorant tailWeight
  positivity

theorem pos_norm (x : ℝ) (d : ℕ) : 0 < uniformNorm x d := by
  have := pos_error x d
  unfold uniformNorm base localSize majorant
  positivity

theorem pos_decay (hc : 0 < c) : 0 < decay c :=
  div_pos (lt_min hc (Real.log_pos (by norm_num))) (by norm_num)

theorem pos_pair (x : ℝ) (d : ℕ) (hc : 0 < C) : 0 < pairCost x C c d := by
  have := pos_norm x d
  have := pos_error x d
  unfold pairCost
  dsimp only
  positivity

theorem full_norm (b z Δ : ℝ) (r : Bool) (hd : d ≤ n) (i : Site d n) :
    ‖centred (freeExponent b z Δ) r d n i‖ ≤ uniformNorm (controlSize b z Δ d) d := by
  obtain ⟨hn,he,_⟩ := short_estimates b z Δ r d 0 n hd i
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hn he)

theorem error_exp (x : ℝ) (R : ℕ) :
    errorSize x d R = errorSize x d 0 * Real.exp (-Real.log 2 * R) := by
  rw [neg_mul,Real.exp_neg,mul_comm _ (R:ℝ),Real.exp_nat_mul,Real.exp_log two_pos]
  simp only [errorSize,tailWeight,Nat.add_sub_cancel,pow_zero,inv_pow]
  ring

theorem pair_inside (hC : 0 < C) (hc : 0 < c) (h : Sep (freeExponent b z Δ n) C c)
    (r : Bool) (hd : d ≤ n) (i j : Site d n)
    (hg : start r i+d+3*(R+1) ≤ start r j ∨ start r j+d+3*(R+1) ≤ start r i) :
    let H := freeExponent b z Δ
    let x := controlSize b z Δ d
    let B := uniformNorm x d
    ‖(state (H n) * ((centred H r d n i)ᴴ * centred H r d n j)).trace‖ ≤
      (C*B*B + errorSize x d 0*(3*B)) * Real.exp (-(3*decay c)*R) := by
  let x := controlSize b z Δ d
  let B := uniformNorm x d
  have hB : 0 < B := pos_norm x d
  have hE := pos_error x d
  have h0 : base x d ≤ B := le_add_of_nonneg_right hE.le
  obtain ⟨hi,hei,hxi⟩ := short_estimates b z Δ r d R n hd i
  obtain ⟨hj,hej,hxj⟩ := short_estimates b z Δ r d R n hd j
  have hq := short_pair h hxi hxj hd hg
  have h₀ := (hi.trans h0)
  have h₁ := (hj.trans h0)
  have he : 3 * decay c = min c (Real.log 2) := by unfold decay; ring
  have ht : Real.exp (-c * ((R+1:ℕ):ℝ)) ≤ Real.exp (-(3*decay c)*R) := by
    rw [Real.exp_le_exp,he, Nat.cast_add, Nat.cast_one]
    linarith only [hc,mul_le_mul_of_nonneg_right (min_le_left c (Real.log 2)) (Nat.cast_nonneg (α:=ℝ) R)]
  have ht' : Real.exp (-Real.log 2 * R) ≤ Real.exp (-(3*decay c)*R) := by
    rw [Real.exp_le_exp,he]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  dsimp only
  change _ ≤ (C*B*B + errorSize x d 0 * (3*B)) * _
  refine (approximate (free_self b z Δ n) (centred_mean (free_self b z Δ n) r d j)
    hB.le h₀ (full_norm b z Δ r hd j) hei hej).trans ?_
  rw [add_mul _ _ (Real.exp _)]
  refine add_le_add (hq.trans ?_) ?_
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₀ hC.le) h₁
      (norm_nonneg _) (mul_nonneg hC.le hB.le)) ht (Real.exp_pos _).le (by positivity)
  · rw [error_exp,mul_right_comm (errorSize _ _ 0) (Real.exp _)]
    exact mul_le_mul_of_nonneg_left ht' (by positivity)

/-- The number of sites strictly between the blocks is D-d if their
starts differ by D≥d. The truncation used by short is R+1 sites wide. -/
theorem gap_radius (hd : d ≤ n) (r : Bool) (i j : Site d n)
    (h : d+3 ≤ i.val-j.val+(j.val-i.val)) :
    let D := i.val-j.val+(j.val-i.val)
    let m := D-d
    let R := m/3-1
    R+1 = m/3 ∧ D ≤ d+5+3*R ∧
    (start r i+d+3*(R+1) ≤ start r j ∨ start r j+d+3*(R+1) ≤ start r i) := by
  dsimp only
  cases r <;> simp only [start,offset,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem third_covariance (hC : 0 < C) (hc : 0 < c) (h : Sep (freeExponent b z Δ n) C c)
    (r : Bool) (hd : d ≤ n) (i j : Site d n) :
    let H := freeExponent b z Δ
    ‖(state (H n) * ((centred H r d n i)ᴴ * centred H r d n j)).trace‖ ≤
      pairCost (controlSize b z Δ d) C c d *
        Real.exp (-decay c*(((i.val-j.val)+(j.val-i.val):ℕ):ℝ)) := by
  let D := i.val-j.val+(j.val-i.val)
  let x := controlSize b z Δ d
  let B := uniformNorm x d
  let S := C*B*B + errorSize x d 0*(3*B)
  have hB : 0 < B := pos_norm x d
  have hE := pos_error x d
  have hS : 0 < S := by unfold S; positivity
  have hq := pos_decay hc
  dsimp only
  change _ ≤ (B*B+S) * Real.exp (decay c * ((d:ℝ)+5)) * Real.exp (-decay c * D)
  rw [mul_assoc,← Real.exp_add]
  by_cases hD : d+3 ≤ D
  · let R := (D-d)/3-1
    obtain ⟨_,hDR,hgap⟩ := gap_radius hd r i j hD
    have hu : (D:ℝ) ≤ d+5+3*(R:ℝ) := by exact_mod_cast hDR
    refine (pair_inside hC hc h r hd i j hgap).trans
      (mul_le_mul (show S ≤ B*B + S from le_add_of_nonneg_left (by positivity))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    change -(3*decay c)*(R:ℝ) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hu hq.le]
  · have hu : (D:ℝ) ≤ d+5 := by exact_mod_cast (show D ≤ d+5 by omega)
    have hu' : 1 ≤ Real.exp (decay c * ((d:ℝ)+5) + -decay c * D) := by
      rw [Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hu hq.le]
    refine (norm_state_pair (free_self b z Δ n) _ _).trans ?_
    exact ((mul_le_mul (full_norm b z Δ r hd i) (full_norm b z Δ r hd j) (norm_nonneg _) hB.le).trans
      (le_add_of_nonneg_right hS.le)).trans (le_mul_of_one_le_right (by positivity) hu')

#print axioms full_norm
#print axioms error_exp
#print axioms pair_inside
#print axioms gap_radius
#print axioms third_covariance
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Refresh
end

