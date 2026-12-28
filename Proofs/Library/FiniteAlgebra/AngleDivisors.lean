import XXZ.PhaseThreeCountInverse
import Mathlib.Data.Nat.Totient

/-! Step 64, (17). Change the order of the two finite sums, using
Mathlib's Nat.sum_totient for the number of reduced numerators. -/
open Finset
namespace XXZ.Step64.Angles

def pick (s l : ℕ) : ℤ := if s ∣ l then 1 else 0

theorem total {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) :
    ∑ s ∈ Icc 1 n, (s.totient : ℤ) * pick s l = (l:ℤ) := by
  have he : (Icc 1 n).filter (· ∣ l) = l.divisors := by
    ext s
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hl.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hl,
      (Nat.le_of_dvd hl h.1).trans hn⟩,h.1⟩⟩
  simp only [pick,mul_ite,mul_one,mul_zero,←sum_filter,he,←Nat.cast_sum,Nat.sum_totient]

theorem scaled {b l n : ℕ} (hb : 0<b) (hl : 0<l) (hn : l ≤ n) :
    ∑ s ∈ Icc 1 n, (s.totient : ℤ) * ((b:ℤ)*pick (b*s) l) =
      if b ∣ l then (l:ℤ) else 0 := by
  by_cases he : b ∣ l
  · obtain ⟨j,rfl⟩ := he
    have hj : 0<j := Nat.pos_of_mul_pos_left hl
    have hn' : j ≤ n := (Nat.le_mul_of_pos_left j hb).trans hn
    rw [ite_eq_left (dvd_mul_right _ _)]
    simp only [pick,mul_dvd_mul_iff_left hb.ne']
    simp_rw [mul_left_comm (Nat.cast _ : ℤ) (b:ℤ)]
    rw [←mul_sum, Nat.cast_mul]
    exact congrArg ((b:ℤ) * ·) (total hj hn')
  rw [ite_eq_right he]
  exact sum_eq_zero fun s _ => by
    simp [pick,show ¬ b*s ∣ l from fun h => he (dvd_trans (dvd_mul_right b s) h)]

def weight (b r : ℕ) : ℤ := 1 - b * pick b r

theorem grouped {b l n : ℕ} (hb : 0<b) (hl : 0<l) (hn : l ≤ n) :
    ∑ s ∈ Icc 1 n, (s.totient : ℤ) * (pick s l - b * pick (b*s) l) =
      if b ∣ l then 0 else (l:ℤ) := by
  simp only [mul_sub,sum_sub_distrib,total hl hn,scaled hb hl hn]
  split <;> simp

theorem along {s n : ℕ} (hs : 0<s) (w : ℕ → ℤ) (a : ℕ → ℤ) :
    ∑ r ∈ range (n/s), w (r+1)*a ((r+1)*s) =
      ∑ l ∈ Icc 1 n, pick s l * (w (l/s)*a l) := by
  simp only [pick,ite_mul,one_mul,zero_mul,←sum_filter]
  apply sum_bij (fun r _ => (r+1)*s)
  · intro r hr
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) hs,?_⟩,dvd_mul_left _ _⟩
    exact (Nat.le_div_iff_mul_le hs).mp (mem_range.mp hr)
  · exact fun _ _ _ _ e => Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hs e)
  · intro l hl
    obtain ⟨hl,he⟩ := mem_filter.mp hl
    obtain ⟨hl,hn⟩ := mem_Icc.mp hl
    obtain ⟨r,rfl⟩ := he
    have hr : 0<r := Nat.pos_of_mul_pos_left hl
    refine ⟨r-1,mem_range.mpr ?_,by rw [Nat.sub_add_cancel hr,mul_comm]⟩
    apply lt_of_lt_of_le (Nat.sub_lt hr (by decide : 0<1))
    exact (Nat.le_div_iff_mul_le hs).mpr (by rwa [mul_comm])
  · intro r _
    rw [Nat.mul_div_cancel _ hs]

theorem col {s n : ℕ} (hs : 0<s) (b : ℕ) (a : ℕ → ℤ) :
    ∑ r ∈ range (n/s), weight b (r+1) * a ((r+1)*s) =
      ∑ l ∈ Icc 1 n, (pick s l - b * pick (b*s) l) * a l := by
  rw [along hs]
  apply sum_congr rfl
  intro l _
  by_cases h : s ∣ l
  · obtain ⟨r,rfl⟩ := h
    simp [weight,pick,Nat.mul_div_cancel_left _ hs,mul_comm b s,mul_dvd_mul_iff_left hs.ne']
  have he : ¬ b*s ∣ l := fun h' => h (dvd_trans (dvd_mul_left _ _) h')
  simp [pick,h,he]

theorem all {b : ℕ} (hb : 0<b) (n : ℕ) (a : ℕ → ℤ) :
    ∑ s ∈ Icc 1 n, (s.totient : ℤ) *
      ∑ r ∈ range (n/s), weight b (r+1) * a ((r+1)*s) =
      ∑ l ∈ Icc 1 n, if b ∣ l then 0 else l * a l := by
  trans ∑ s ∈ Icc 1 n, ∑ l ∈ Icc 1 n, (s.totient : ℤ) *
    (pick s l - b * pick (b*s) l) * a l
  · refine sum_congr rfl fun s hs => ?_
    rw [col (mem_Icc.mp hs).1,mul_sum]
    simp only [mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [←sum_mul,grouped hb (mem_Icc.mp hl).1 (mem_Icc.mp hl).2]
  split <;> simp

end XXZ.Step64.Angles

