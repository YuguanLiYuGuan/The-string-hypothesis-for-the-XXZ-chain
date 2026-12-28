import XXZ.PhaseFourSiteLightRows

/-! Differentiate the tridiagonal eigenvector equation at the
line where the rows have a common sum. Only the value and first
variation of the positive vector are needed. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {M k : ℕ} {b : Bool} {a x s B : ℝ}

def flux (M : ℕ) (b : Bool) (a : ℝ) (k : ℕ) :=
  ∑ i ∈ range k, (slope M b a - diag M b a i)

def direction (M : ℕ) (b : Bool) (a : ℝ) (k : ℕ) :=
  ∑ i ∈ range k, flux M b a (i+1)/link M b a (i+1)

def Positive (M : ℕ) (b : Bool) (a : ℝ) := ∀ k : ℕ, 0<k → k≤M → 0<link M b a k

def tri (M : ℕ) (b : Bool) (a x s : ℝ) (f : ℕ → ℝ) (k : ℕ) :=
  diagonal M b a x s k * f k + link M b a k * f (k-1) + link M b a (k+1) * f (k+1)

theorem flux_zero (M : ℕ) (b : Bool) (a : ℝ) : flux M b a 0=0 := by simp [flux]

theorem flux_last (M : ℕ) (b : Bool) (a : ℝ) : flux M b a (M+1)=0 := by
  have hp : ((M:ℝ)+1) ≠ 0 := by positivity
  rw [flux,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    slope,mul_div_cancel₀ _ hp,sub_self]

theorem flux_step (M : ℕ) (b : Bool) (a : ℝ) (k : ℕ) :
    flux M b a (k+1) - flux M b a k = slope M b a - diag M b a k := by
  rw [flux,flux,sum_range_succ,add_sub_cancel_left]

theorem direction_flux (hp : Positive M b a) (hk : k≤M+1) :
    link M b a k * (direction M b a k - direction M b a (k-1)) = flux M b a k := by
  rcases k with _|j
  · rw [link_zero,flux_zero,zero_mul]
  by_cases h : j+1=M+1
  · rw [h,link_last,flux_last,zero_mul]
  rw [direction,direction,sum_range_succ,Nat.add_sub_cancel,add_sub_cancel_left]
  exact mul_div_cancel₀ _ (hp (j+1) (by omega) (by omega)).ne'

theorem differentiated (hp : Positive M b a) (hk : k≤M) :
    tri M b a x a (direction M b a) k =
      center M b a x * direction M b a k + slope M b a - diag M b a k := by
  have h := row_sum M b a x a k
  rw [sub_self,zero_mul,add_zero] at h
  have h₁ := direction_flux hp (k:=k) (by omega)
  have h₂ := direction_flux hp (k:=k+1) (by omega)
  rw [Nat.add_sub_cancel] at h₂
  unfold tri
  linear_combination direction M b a k * h - h₁ + h₂ + flux_step M b a k

end XXZ.Step70.Fusion.Band.Single
end

/-! Substitution of the positive first-order trial vector leaves
a quadratic error. This suffices for the normal derivative bound
on the center line, without taking derivatives of eigenvectors
outside that line. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {M k : ℕ} {b : Bool} {a x s B : ℝ}

def trial (M : ℕ) (b : Bool) (a s : ℝ) (k : ℕ) :=
  1 + (cos a - cos s)*direction M b a k

def upper (M : ℕ) (b : Bool) (B a x s : ℝ) :=
  center M b a x + (cos a - cos s)*slope M b a + 4*B*(cos a-cos s)^2

theorem trial_identity (hp : Positive M b a) (hk : k≤M) :
    tri M b a x s (trial M b a s) k =
      (center M b a x + (cos a-cos s)*slope M b a) * trial M b a s k +
        (cos a-cos s)^2*(diag M b a k-slope M b a)*direction M b a k := by
  have h := differentiated (x:=x) hp hk
  have h₁ := row_sum M b a x s k
  have h₂ : diagonal M b a x s k = diagonal M b a x a k + (cos a-cos s)*diag M b a k := by
    unfold diagonal;ring
  unfold tri at h ⊢
  unfold trial
  linear_combination h₁ + (cos a-cos s) * h + ((cos a-cos s)*direction M b a k) * h₂

theorem trial_lower (hd : |direction M b a k| ≤ B)
    (hs : |cos a-cos s| * B ≤ 1/2) : 1/2 ≤ trial M b a s k := by
  have h : |(cos a-cos s)*direction M b a k| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans hs
  unfold trial;linarith [(abs_le.mp h).1]

theorem trial_upper (hp : Positive M b a) (hk : k≤M) (hd : |direction M b a k| ≤ B)
    (hs : |cos a-cos s| * B ≤ 1/2) (x : ℝ) :
    tri M b a x s (trial M b a s) k ≤ upper M b B a x s * trial M b a s k := by
  have hB := (abs_nonneg _).trans hd
  have he : |diag M b a k| ≤ 1 := by
    rw [diag,abs_mul,show |sign b|=1 by cases b <;> simp [sign],one_mul]
    exact abs_cos_le_one _
  have hf : (diag M b a k - slope M b a)*direction M b a k ≤ 2*B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith [slope_le M b a]))
      hd (abs_nonneg _) (by norm_num)
  have ht := trial_lower hd hs
  have hh := mul_le_mul_of_nonneg_left (show (diag M b a k - slope M b a)*direction M b a k ≤
      4*B*trial M b a s k by nlinarith) (sq_nonneg (cos a-cos s))
  rw [trial_identity hp hk,upper]
  linarith

theorem positive_near (hp : Positive M b a) :
    ∀ᶠ z in 𝓝 a, Positive M b z := by
  have h : ∀ᶠ z in 𝓝 a, ∀ i ∈ Icc 1 M, 0<link M b z i := by
    refine (Icc 1 M).eventually_all.mpr ?_
    intro k hk
    have hc : ContinuousAt (fun z => link M b z k) a := by unfold link;fun_prop
    exact hc.eventually (lt_mem_nhds (hp k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2))
  exact h.mono fun _ he k hk hM => he k (mem_Icc.mpr ⟨hk,hM⟩)

theorem direction_near (hp : Positive M b a) (hk : k≤M) :
    ContinuousAt (fun z => direction M b z k) a := by
  unfold direction
  refine tendsto_finsetSum (range k) (fun i hi => ?_)
  have hh := mem_range.mp hi
  have h₁ : Continuous (fun z => flux M b z (i+1)) := by
    unfold flux slope diag angle;fun_prop
  have h₂ : Continuous (fun z => link M b z (i+1)) := by unfold link;fun_prop
  exact h₁.continuousAt.div h₂.continuousAt (hp (i+1) (by omega) (by omega)).ne'

theorem common_bound (hp : Positive M b a) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ z in 𝓝 a, Positive M b z ∧ ∀ k ≤ M, |direction M b z k| ≤ B := by
  let D := fun k => |direction M b a k|
  let B := (∑ k ∈ range (M+1), D k) + 1
  have hn (k : ℕ) : 0 ≤ D k := abs_nonneg _
  have hb : 0<B := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => hn _) one_pos
  have h : ∀ᶠ z in 𝓝 a, ∀ i ∈ range (M+1), |direction M b z i| < B := by
    refine (range (M+1)).eventually_all.mpr ?_
    intro k hk
    have hh := mem_range.mp hk
    have hd : D k ≤ ∑ i ∈ range (M+1), D i :=
      single_le_sum (fun i _ => hn i) hk
    exact (direction_near hp (k:=k) (by omega)).abs.eventually (gt_mem_nhds (hd.trans_lt (lt_add_one _)))
  exact ⟨B,hb,((positive_near hp).and h).mono fun _ he => ⟨he.1,
    fun k hk => (he.2 k (mem_range.mpr (by omega))).le⟩⟩

end XXZ.Step70.Fusion.Band.Single
end

