import XXZ.PhaseThreeAngleSums

/-! Step 64 (17), weights s U and H. All formulas are in ℤ,
clearing the factor 2 from the right hand sides. -/
noncomputable section
open Finset
namespace XXZ.Step64.Angles
open PhaseThreeCount

theorem scaled_sum (n : ℕ) :
    2 * (∑ s ∈ Icc 1 n, (s.totient:ℤ) * (s*U n s)) = (n:ℤ)*4^n := by
  rw [←second,show (4:ℤ) = 2*2 by decide,mul_assoc]
  apply congrArg (fun v : ℤ => 2*v)
  trans ∑ s ∈ Icc 1 n, ∑ l ∈ Icc 1 n,
    ((s.totient:ℤ)*pick s l) * (2*((l:ℤ)*N n l))
  · refine sum_congr rfl fun s hs => ?_
    rw [sU (mem_Icc.mp hs).1,mul_sum,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [←sum_mul,total (mem_Icc.mp hl).1 (mem_Icc.mp hl).2]
  ring

theorem scaled_sum_from_two (n : ℕ) :
    2 * (∑ s ∈ Icc 2 n, (s.totient:ℤ) * (s*U n s)) =
      (n:ℤ)*4^n - 2*n*N n 0 := by
  by_cases hn : 0<n
  · have h := scaled_sum n
    rw [split hn (fun s => s*U n s),Nat.cast_one,one_mul,first] at h
    linear_combination h
  rw [show n=0 by omega]
  simp

theorem pole_count (n s : ℕ) : -orderSum n s = (s:ℤ)*U n s - 2*U n s := by
  unfold orderSum U N
  ring

theorem pole_total (n : ℕ) :
    2 * (∑ s ∈ Icc 2 n, (s.totient:ℤ) * (-orderSum n s)) =
      (n:ℤ)*4^n - 2*n*N n 0 - 4*∑ s ∈ Icc 2 n, (s.totient:ℤ) * U n s := by
  simp_rw [pole_count,mul_sub,sum_sub_distrib,mul_left_comm (Nat.cast _ : ℤ) (2:ℤ),
    ←mul_sum (a:=(2:ℤ))]
  linear_combination scaled_sum_from_two n

end XXZ.Step64.Angles

