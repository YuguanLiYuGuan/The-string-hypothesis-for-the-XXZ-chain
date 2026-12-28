import XXZ.PhaseThreeParameterValue
import XXZ.PhaseThreeHalf
import XXZ.ArithmeticValues

/-! Count exactly the angles in §6 with |X| ≥ 1. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

open Real
variable {s : ℕ}

theorem cos_cut (hs : 0 < s) (k : ℕ) (hk : k ≤ s) :
    1 ≤ |2*cos (k*π/s)| ↔ k ≤ s/3 ∨ s-s/3 ≤ k := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have hu : (k:ℝ)*π/s ∈ Set.Icc 0 π := by
    refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
    rw [mul_comm π]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pi_pos.le
  have ht : π/3 ∈ Set.Icc (0:ℝ) π := ⟨by positivity,by linarith [pi_pos]⟩
  have hv : π-π/3 ∈ Set.Icc (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [show 1 ≤ |2*cos (k*π/s)| ↔ cos (π/3) ≤ cos (k*π/s) ∨
      cos (k*π/s) ≤ cos (π-π/3) by
    rw [cos_pi_sub,cos_pi_div_three,le_abs];constructor <;> rintro (h|h)
    · left;linarith
    · right;linarith
    · left;linarith
    · right;linarith,
    strictAntiOn_cos.le_iff_ge ht hu,strictAntiOn_cos.le_iff_ge hu hv]
  have a : (k:ℝ)*π/s ≤ π/3 ↔ k ≤ s/3 := by
    rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<3),
      show (k:ℝ)*π*3 = π*(k*3) by ring,mul_le_mul_iff_right₀ pi_pos]
    exact_mod_cast (show k*3 ≤ s ↔ k ≤ s/3 by omega)
  have b : π-π/3 ≤ (k:ℝ)*π/s ↔ s-s/3 ≤ k := by
    rw [show π-π/3=2*π/3 by ring,div_le_div_iff₀ (by norm_num : (0:ℝ)<3) hp,
      show (k:ℝ)*π*3 = π*(k*3) by ring,show 2*π*s=π*(2*s) by ring,mul_le_mul_iff_right₀ pi_pos]
    exact_mod_cast (show 2*s ≤ k*3 ↔ s-s/3 ≤ k by omega)
  exact or_congr a b

theorem gain_sum (hs : 0 < s) :
    ∑ k ∈ Ico 1 s, gain (2*cos (k*π/s)) = 2*(s/3:ℕ)* (2*γ) := by
  have he : (Ico 1 s).filter (fun k : ℕ => 1 ≤ |2*cos (k*π/s)|) =
      Ico 1 (s/3+1) ∪ Ico (s-s/3) s := by
    ext k
    simp only [mem_filter,mem_Ico,mem_union]
    by_cases h : k ≤ s
    · rw [cos_cut hs k h]; omega
    omega
  have hd : Disjoint (Ico 1 (s/3+1)) (Ico (s-s/3) s) := by
    apply disjoint_left.mpr
    intro i hi hj
    rw [mem_Ico] at hi hj
    omega
  unfold gain
  rw [←sum_filter,he,sum_const,card_union_of_disjoint hd,Nat.card_Ico,Nat.card_Ico,nsmul_eq_mul,
    show s/3+1-1+(s-(s-s/3))=2*(s/3) by omega]
  push_cast
  rfl

theorem angle_identity {P : ℤ[X]} (h : P.natDegree ≠ 0) (hp : P ≠ 0) (hr : NoRealRoots P) (hs : 0 < s) :
    ((polyC (angleQ s)).roots.map (logRatio P)).sum = angleValue P s * P.natDegree := by
  rw [angleValue_eq_sum hp hr hs,roots_angleQ hs,Multiset.map_map]
  change (∑ k ∈ Ico 1 s, logRatio P (2*(cos (k*π/s):ℂ))) = _
  rw [sum_mul]
  exact sum_congr rfl (fun k _ => (div_mul_cancel₀ _ (by exact_mod_cast h :
    (P.natDegree:ℝ) ≠ 0)).symm)

end XXZ.Step61.Fixed.Uniform

