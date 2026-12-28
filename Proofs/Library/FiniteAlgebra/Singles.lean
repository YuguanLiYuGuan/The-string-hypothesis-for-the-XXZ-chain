import XXZ.PhaseThreeCountTwo
import XXZ.PhaseThreeLimitAverage
import XXZ.PhaseThreeWindowCount

/-! The free-point groups in step60_free, §1. A group is the fibre
of the map from a mode word to its singly occupied labels, including
the choice of signs. The number of groups with b doubles agrees with
the s=2 solution of the triangular count. -/
noncomputable section
open Finset Real
namespace XXZ.Step60.Direct
open Step33 Step34 Step37 Step61.Fixed PhaseThreeCount
variable {n : ℕ}

def groups (p : Pairing n) := univ.image (singles p)

def level (n : ℕ) (s : Finset (Fin (2*n))) := (n-s.card)/2

theorem level_word (p : Pairing n) (w : Word n) :
    level n (singles p w) = (doubles p w).card := by
  unfold level
  have := card_decomp p w
  omega

theorem group_count (p : Pairing n) (k : ℕ) (hk : 2*k ≤ n) :
    ((groups p).filter fun s => level n s = k).card = Two.count n k := by
  let t := (groups p).filter fun s => level n s = k
  have e : (univ.filter fun w : Word n => singles p w ∈ t) =
      univ.filter fun w => (doubles p w).card = k := by
    ext w
    have hm : singles p w ∈ groups p := mem_image_of_mem _ (mem_univ _)
    simp only [t,mem_filter,mem_univ,true_and,hm,level_word]
  have c (s) (hs : s ∈ t) :
      (univ.filter fun w : Word n => singles p w = s).card = k.centralBinom := by
    obtain ⟨hs,hk'⟩ := mem_filter.mp hs
    obtain ⟨w,_,rfl⟩ := mem_image.mp hs
    rw [level_word] at hk'
    rw [pair_card_group,hk',Nat.centralBinom_eq_two_mul_choose]
  have hh := sum_card_fiberwise_eq_card_filter univ t (singles p)
  rw [e,count_doubles p hk,sum_const_nat c] at hh
  have h := Nat.eq_of_mul_eq_mul_right (Nat.centralBinom_pos k) hh
  rw [h,Step61.Fixed.multiplicity,Two.count,Nat.choose_symm hk,mul_comm]

theorem group_total (p : Pairing n) :
    2 * (groups p).card = 3^n+1 := by
  have hm : ((groups p : Finset _) : Set (Finset (Fin (2*n)))).MapsTo
      (level n) (range (n/2+1)) :=
    fun s _ => mem_range.mpr (by unfold level; omega)
  have h : (groups p).card = ∑ k ∈ range (n/2+1), Two.count n k := by
    rw [card_eq_sum_card_fiberwise hm]
    exact sum_congr rfl fun k hk => group_count p k (by rw [mem_range] at hk; omega)
  have ha : base 2 0 = 3 := by
    unfold base PhaseThreeCount.angle
    rw [show (2*π/3+(↑(0:ℕ):ℝ)*(2*π))/(↑(2:ℕ):ℝ) = π/3 by norm_num; ring,
      Real.cos_pi_div_three]
    norm_num
  have hb : base 2 1 = 1 := by
    unfold base PhaseThreeCount.angle
    rw [show (2*π/3+(↑(1:ℕ):ℝ)*(2*π))/(↑(2:ℕ):ℝ) = π/3+π by norm_num; ring,
      Real.cos_add_pi,Real.cos_pi_div_three]
    norm_num
  have ht := (Two.rows n).total (by decide)
  rw [sum_range_succ (fun j => base 2 j ^ n) 1,sum_range_one,ha,hb,one_pow] at ht
  rw [h]
  exact_mod_cast ht

end XXZ.Step60.Direct

