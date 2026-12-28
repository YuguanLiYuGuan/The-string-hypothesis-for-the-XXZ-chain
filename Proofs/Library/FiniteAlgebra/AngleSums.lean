import XXZ.PhaseThreeAngleMoments
import XXZ.PhaseThreeLimitOrder
/-! Weighted totals over reduced numerators, Step 64 (17). -/
noncomputable section
open Finset
namespace XXZ.Step64.Angles
open PhaseThreeCount

theorem split {n : ℕ} (hn : 0<n) (f : ℕ → ℤ) :
    ∑ s ∈ Icc 1 n, (s.totient:ℤ)*f s =
    f 1 + ∑ s ∈ Icc 2 n, (s.totient:ℤ)*f s := by
  rw [show Icc 1 n = insert 1 (Icc 2 n) by ext x; simp; omega,
    sum_insert (by simp), Nat.totient_one,Nat.cast_one,one_mul]

def odd (i : ℕ) : ℤ := if 2 ∣ i then 0 else 1

theorem shift (i : ℕ) : odd (i+1) - odd i = (-1:ℤ)^i := by
  induction i with
  | zero => norm_num [odd]
  | succ i ih =>
    rw [pow_succ, ←ih]
    simp only [odd]
    split_ifs <;> omega

theorem odd_sum (n : ℕ) :
    ∑ l ∈ Icc 1 (n+1), (if 2 ∣ l then 0 else (l:ℤ)*N (n+1) l) =
      (n+1:ℤ)*N n 0 := by
  have h := parts n odd (by simp [odd])
  simp_rw [shift,alt] at h
  simpa only [odd,ite_mul,one_mul,zero_mul] using h

theorem multiplicity {n : ℕ} (hn : 0<n) :
    (2*(n:ℤ)-1) * (∑ s ∈ Icc 2 n, (s.totient:ℤ) * (2*column n 2 s)) =
      N n 0 * (n-1:ℤ)^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha := all (b:=2) (by decide) (n+1) (N (n+1))
  change ∑ s ∈ Icc 1 (n+1), (s.totient:ℤ)*column (n+1) 2 s = _ at ha
  rw [split hn,odd_sum] at ha
  have hb := one_two hn
  have hd : ((n:ℤ)+1) * N (n+1) 0 = 2 * (2*(n:ℤ)+1) * N n 0 := by
    unfold N
    simp only [Nat.sub_zero]
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp_rw [mul_left_comm (Nat.cast _ : ℤ) (2:ℤ), ←mul_sum]
  push_cast
  linear_combination (2*(2*n+1:ℤ))*ha - (2*n+1:ℤ)*hb - (n+1:ℤ)*hd

theorem distinct {n : ℕ} (hn : 0<n) :
    ∑ s ∈ Icc 2 n, (s.totient:ℤ)*column n 3 s =
      1 - N n 0 + ∑ l ∈ Icc 1 n, if 3 ∣ l then 0 else (l:ℤ)*N n l := by
  have ha := all (b:=3) (by decide) n (N n)
  change ∑ s ∈ Icc 1 n, (s.totient:ℤ)*column n 3 s = _ at ha
  rw [split hn,one_three] at ha
  linear_combination ha

def U (n s : ℕ) := 2 * ∑ r ∈ range (n/s+1), (r:ℤ)*N n (r*s)

theorem sU {s n : ℕ} (hs : 0<s) :
    (s:ℤ) * U n s = 2 * ∑ l ∈ Icc 1 n, pick s l * ((l:ℤ) * N n l) := by
  have ha := along (n:=n) hs (fun _ => 1) (fun l => (l:ℤ)*N n l)
  simp only [one_mul] at ha
  rw [←ha,U,sum_range_succ',Nat.cast_zero,zero_mul,add_zero,mul_left_comm]
  rw [mul_sum (s:=range (n/s)) (a:=(s:ℤ))]
  refine congrArg (fun v : ℤ => 2*v) (sum_congr rfl fun r _ => ?_)
  push_cast
  ring

theorem first (n : ℕ) : U n 1 = (n:ℤ)*N n 0 := by
  have hh := (singleton n).first_moment
  simp only [Nat.div_one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,
    zero_mul,sum_ite_eq',mem_range,lt_add_one,ite_true] at hh
  unfold U N
  rw [Nat.div_one,Nat.sub_zero,←hh,mul_comm]

theorem second (n : ℕ) :
    4 * ∑ l ∈ Icc 1 n, (l:ℤ)*((l:ℤ)*N n l) = (n:ℤ)*4^n := by
  cases n with
  | zero => simp
  | succ n =>
    have he := parts n (fun i => (i:ℤ)) rfl
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul,half_sum] at he
    rw [he,pow_succ]
    push_cast
    ring

end XXZ.Step64.Angles

