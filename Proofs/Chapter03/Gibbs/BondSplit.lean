import AnnalsGibbs.BondPair

/-! A cut at c keeps all fields and removes only the pair (c-1,c).
The index c may equal either endpoint. Reversing the order of the
tensor factors switches the two subintervals. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

variable (b z Δ : ℝ)

def masked (N c i : ℕ) : Physical N :=
  field z N i + if i+1 < N ∧ i+1 ≠ c then pair b Δ 0 N i (i+1) else 0

def cutExponent (N c : ℕ) := ∑ i ∈ range N, masked b z Δ N c i

def freeExponent : Product.State := fun N => cutExponent b z Δ N 0

def segment (N l m : ℕ) : Physical N :=
  ∑ i ∈ range m, (field z N (l+i) +
    if i+1 < m then pair b Δ 0 N (l+i) (l+i+1) else 0)

theorem segments {N m k : ℕ} (h : N = m+k) :
    cutExponent b z Δ N m = segment b z Δ N 0 m + segment b z Δ N m k := by
  unfold cutExponent segment
  rw [show range N = range (m+k) from congrArg range h, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have he : (i+1 < N ∧ i+1 ≠ m) ↔ i+1 < m := by
      have := mem_range.mp hi
      omega
    simp only [masked,he,zero_add]
  · refine sum_congr rfl fun i _ => ?_
    have he : (m+i+1 < N ∧ m+i+1 ≠ m) ↔ i+1 < k := by omega
    simp only [masked,he]

theorem left_real (o : Bool) (r : ℝ) (A : Physical n) :
    leftPart o n d (r • A) = r • leftPart o n d A := by
  change join o _ (1 : Physical d) = r • join o _ _
  ext x y
  simp only [join,of_apply,Matrix.smul_apply,smul_mul_assoc]

theorem right_real (o : Bool) (r : ℝ) (A : Physical d) :
    rightPart o n d (r • A) = r • rightPart o n d A := by
  change join o (1 : Physical n) _ = r • join o _ _
  ext x y
  simp only [join,of_apply,Matrix.smul_apply,mul_smul_comm]

theorem segment_map {N l : ℕ} (f : Physical n →+* Physical N)
    (hr : ∀ r : ℝ, ∀ A, f (r • A) = r • f A)
    (he : ∀ i, i < n → ∀ a c, f (E n i a c) = E N (l+i) a c) :
    f (freeExponent b z Δ n) = segment b z Δ N l n := by
  have hz (i : ℕ) (hi : i < n) : f (Sz n i) = Sz N (l+i) := by
    rw [Sz,hr,map_sub,he i hi,he i hi]; rfl
  unfold freeExponent cutExponent segment
  rw [map_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [masked,map_add,field,hr,hz i h,← field]
  by_cases hj : i+1 < n
  · simp only [hj,Nat.succ_ne_zero,ne_eq,not_false_eq_true,and_self,ite_true,
      pair,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,star_one,one_smul,hr,
      map_add,map_mul,map_sub,map_one,he i h,he (i+1) hj,hz i h,hz (i+1) hj,add_assoc]
  · simp [hj]

def cutSite (o : Bool) (n d : ℕ) := if o then d else n

theorem split_eq (o : Bool) (n d : ℕ) :
    splitExponent o (freeExponent b z Δ n) (freeExponent b z Δ d) =
      cutExponent b z Δ (n+d) (cutSite o n d) := by
  change leftPart o n d _ + rightPart o n d _ = _
  rw [segment_map b z Δ (leftPart o n d) (left_real o) (fun _ hi => left_E o d hi),
      segment_map b z Δ (rightPart o n d) (right_real o) (fun _ hi => right_E o n hi)]
  cases o
  · exact (segments b z Δ (m:=n) (k:=d) rfl).symm
  · rw [add_comm (segment _ _ _ _ _ _)]
    exact (segments b z Δ (m:=d) (k:=n) (Nat.add_comm n d)).symm

theorem difference (N c : ℕ) :
    freeExponent b z Δ N - cutExponent b z Δ N c =
      if 0 < c ∧ c < N then pair b Δ 0 N (c-1) c else 0 := by
  unfold freeExponent cutExponent
  rw [← sum_sub_distrib]
  have off (i : ℕ) (hi : i+1 ≠ c) : masked b z Δ N 0 i - masked b z Δ N c i = 0 := by
    simp [masked,hi]
  split
  next hc =>
    rw [sum_eq_single (c-1) (fun i _ hi => off i (by omega))
      (fun hn => (hn (mem_range.mpr (by omega))).elim)]
    simp [masked,Nat.sub_add_cancel hc.1,hc.2,hc.1.ne']
  next hc =>
    apply sum_eq_zero
    intro i _
    by_cases h : i+1 = c
    · have hn : ¬ i+1 < N := by omega
      simp [masked,hn]
    · exact off i h

#print axioms split_eq
#print axioms difference
end XXZ.AnnalsGibbs.Gibbs.Bond
end
