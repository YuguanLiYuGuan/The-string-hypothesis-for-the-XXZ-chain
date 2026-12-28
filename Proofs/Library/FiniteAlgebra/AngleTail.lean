import XXZ.PhaseThreeAnglePoles

/-! Sum the error in a first moment uniformly over all denominators.
Beyond the cutoff the exact weighted identity controls the entire tail. -/
noncomputable section
open Finset
open scoped Real
namespace XXZ.Step64.Angles
open PhaseThreeCount

theorem four_le {n : ℕ} (hn : 0<n) :
    (4:ℝ)^n ≤ 5*√(n:ℝ)*n.centralBinom := by
  have h := (singleton n).inversion (1:ℝ)
  simp only [Nat.div_one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_range,lt_add_one,ite_true,mul_one,Polynomial.Chebyshev.T_eval_one] at h
  rw [show (2+2:ℝ)=4 by norm_num] at h
  have hl := Grid.sum_bound n (n+1) hn (by omega)
  rw [sum_range_succ'] at hl
  have he : ∑ r ∈ range n, Grid.C n (r+1) =
      ∑ r ∈ range n, ((2*n).choose (n-(r+1)*1) : ℝ) := by
    refine sum_congr rfl fun r hr => ?_
    rw [Grid.C,choose_plus n _ (mem_range.mp hr),mul_one]
  rw [he,Grid.C,Nat.add_zero] at hl
  simp only [mul_one] at hl
  linarith [Nat.cast_nonneg (α:=ℝ) ((2*n).choose n)]

def a (n s : ℕ) : ℝ := s.totient * (U n s:ℝ)

theorem a_nonneg (n s : ℕ) : 0 ≤ a n s := by
  simp only [a,U,N,Int.cast_mul,Int.cast_sum,Int.cast_natCast,Int.cast_ofNat]
  exact mul_nonneg (by positivity) (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => by positivity))

theorem scaled_real (n : ℕ) :
    2 * (∑ s ∈ Icc 1 n, (s:ℝ)*a n s) = n*(4:ℝ)^n := by
  have ht := congrArg (fun t : ℤ => (t:ℝ)) (scaled_sum n)
  push_cast at ht
  rw [←ht]
  congr 1
  exact sum_congr rfl fun s _ => mul_left_comm _ _ _

def cut (n : ℕ) := ⌊√(n:ℝ)⌋₊

theorem cut_le (n : ℕ) : cut n ≤ n := by
  exact Nat.floor_le_of_le (by
    rcases n with _|n
    · simp
    · have h : (1:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
      exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩)

theorem tail {n : ℕ} (hn : 0<n) :
    (∑ s ∈ Icc 1 n, a n s) - (∑ s ∈ Icc 1 (cut n), a n s) ≤
      5/2*(n:ℝ)*n.centralBinom := by
  have hle : Icc 1 (cut n) ⊆ Icc 1 n := Icc_subset_Icc le_rfl (cut_le n)
  rw [←sum_sdiff_eq_sub hle]
  have hs : 0<√(n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sum]
  calc
    _ ≤ ∑ s ∈ Icc 1 n \ Icc 1 (cut n), (s:ℝ)*a n s := by
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (a_nonneg _ _)
      simp only [mem_sdiff,mem_Icc] at hs
      have : cut n < s := by omega
      exact (Nat.lt_of_floor_lt this).le
    _ ≤ ∑ s ∈ Icc 1 n, (s:ℝ)*a n s :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => mul_nonneg (by positivity) (a_nonneg _ _))
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left (four_le hn) (Nat.cast_nonneg n)
      linarith [scaled_real n]

theorem point_error {n s : ℕ} (hn : 0<n) (hs : 0<s) :
    |a n s - (n:ℝ)*n.centralBinom*((s.totient:ℝ)/(s:ℝ)^2)| ≤
      5*√(n:ℝ)*n.centralBinom := by
  have he : (U n s:ℝ) = 2*momentSum n s := by simp [U,momentSum,N]
  rw [a,he,show (s.totient:ℝ) * (2*momentSum n s) -
        (n:ℝ)*n.centralBinom*((s.totient:ℝ)/(s:ℝ)^2) =
      2*(s.totient:ℝ)*(momentSum n s - (n:ℝ)*n.centralBinom/(2*(s:ℝ)^2)) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0≤2*(s.totient:ℝ))]
  refine (mul_le_mul (show (2:ℝ)*s.totient ≤ 2*s by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.totient_le s))
      (momentSum_error n s hn hs) (abs_nonneg _) (by positivity)).trans ?_
  have : (0:ℝ)<s := by exact_mod_cast hs
  apply le_of_eq
  field_simp

end XXZ.Step64.Angles

