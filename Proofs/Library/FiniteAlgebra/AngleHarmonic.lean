import XXZ.PhaseThreeAngleBasel

/-! An explicit, uniform O(1) estimate for the sum φ(s)/s². -/
noncomputable section
open Finset Filter
open scoped Real Topology
namespace XXZ.Step64.Angles

def harmonicWeight (n : ℕ) := ∑ s ∈ Icc 1 n, (s.totient:ℝ)/(s:ℝ)^2

theorem at_cut {s n : ℕ} (hs : 0<s) (hn : s ≤ n) :
    (s.totient:ℝ)/(s:ℝ)^2 * (π^2/6 - zeta (n/s)) ≤ 2/(n:ℝ) := by
  have hq : 0 < n/s := Nat.div_pos hn hs
  have he : n ≤ 2*s*(n/s) := by
    have h := Nat.mod_lt n hs
    have ht := Nat.mod_add_div n s
    have : s ≤ s*(n/s) := Nat.le_mul_of_pos_right s hq
    rw [mul_assoc]
    omega
  have hx : 0<(s:ℝ) := by exact_mod_cast hs
  have hy : 0<(n:ℝ) := by exact_mod_cast hs.trans_le hn
  have hz : 0<((n/s:ℕ):ℝ) := by exact_mod_cast hq
  calc
    _ ≤ (s:ℝ)/(s:ℝ)^2 * (1/((n/s:ℕ):ℝ)) := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le s) (by positivity)
      · linarith [zeta_lower hq]
      · exact sub_nonneg.mpr (zeta_upper _)
      · positivity
    _ ≤ _ := by
      have h : (n:ℝ) ≤ 2*s*((n/s:ℕ):ℝ) := by exact_mod_cast he
      field_simp
      linarith

theorem harmonic_compare {n : ℕ} (hn : 0<n) :
    (harmonic n:ℝ) ≤ harmonicWeight n * (π^2/6) ∧
    harmonicWeight n * (π^2/6) ≤ (harmonic n:ℝ) + 2 := by
  rw [harmonicWeight,sum_mul,←convolution]
  refine ⟨sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (zeta_upper _) (by positivity),?_⟩
  rw [←sub_le_iff_le_add',←sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ Icc 1 n, 2/(n:ℝ) := by
      refine sum_le_sum fun s hs => ?_
      rw [←mul_sub]
      exact at_cut (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
    _ = _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      have h : 0<(n:ℝ) := by exact_mod_cast hn
      field_simp

theorem harmonic_error {n : ℕ} (hn : 0<n) :
    |harmonicWeight ⌊√(n:ℝ)⌋₊ * (π^2/6) - Real.log (n:ℝ)/2| ≤ 3 := by
  have h : (1:ℝ) ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h' := harmonic_compare (Nat.floor_pos.mpr h)
  have hl := log_le_harmonic_floor _ (Real.sqrt_nonneg (n:ℝ))
  have hu := harmonic_floor_le_one_add_log _ h
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at hl hu
  rw [abs_le]
  constructor <;> linarith [h'.1,h'.2]

end XXZ.Step64.Angles

