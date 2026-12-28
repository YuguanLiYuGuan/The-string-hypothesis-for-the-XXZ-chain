import XXZ.PhaseFourPoleNode
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! All nodes except the closest one cost at most O(log n) per
occurrence.  This also handles X=0 with the zero order removed. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}

def term (n : ℕ) (x : ℝ) (p : Index) := weight n p.1 * log |x-pt p|
def far (n : ℕ) (x : ℝ) := (idx n) \ close n x

theorem far_bound (hn : 0 < n) (hx : x ∈ Set.Icc (-2:ℝ) 2)
    {p : Index} (hp : p ∈ far n x) :
    |term n x p| ≤ weight n p.1 * (log 4 + 4*log n) := by
  obtain ⟨h,hh⟩ := mem_sdiff.mp hp
  have he : gap n ≤ |x-pt p| := le_of_not_gt fun hg => hh (mem_filter.mpr ⟨h,hg⟩)
  have h₀ : 0 < gap n := by unfold gap;positivity
  have hp' : pt p ∈ Set.Ioo (-2:ℝ) 2 := interior (mem h).1 (mem h).2.2
  have ha : |x-pt p| ≤ 4 := abs_le.mpr (by constructor <;> linarith [hp'.1,hp'.2,hx.1,hx.2])
  have h₁ := Real.log_le_log h₀ he
  have h₂ := Real.log_le_log (h₀.trans_le he) ha
  rw [gap, Real.log_pow,div_eq_mul_inv,one_mul,Real.log_inv,Real.log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  have hn' : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hh' : 0 ≤ log 4 := log_nonneg (by norm_num)
  have hw := nonneg (n:=n) (mem h).1
  rw [term,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hw

theorem W_eq (n : ℕ) : W n = (n.centralBinom:ℝ) * (n:ℝ)^2 := by
  rw [W,Step33.dimR,← Nat.centralBinom_eq_two_mul_choose]

theorem far_sum (hn : 0 < n) (hx : x ∈ Set.Icc (-2:ℝ) 2) :
    |(∑ p ∈ far n x, term n x p)/W n| ≤ (5/2)*(log 4+4*log n)/√(n:ℝ) := by
  have hn' : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have h := Nat.centralBinom_pos n
  have ht : 0 < (n.centralBinom:ℝ) := by positivity
  have h' : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [abs_div,W_eq,abs_of_pos (by positivity : 0 < (n.centralBinom:ℝ)*(n:ℝ)^2)]
  apply (div_le_iff₀ (by positivity)).mpr
  have hw : (∑ p ∈ far n x, weight n p.1) ≤ 5/2*(n:ℝ)*√(n:ℝ)*n.centralBinom :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=idx n) (t:=close n x))
      (fun _ hi _ => nonneg (mem hi).1)).trans (total hn)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ hp => far_bound hn hx hp).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem far_zero : Tendsto (fun n : ℕ => (5/2)*(log 4+4*log n)/√(n:ℝ)) atTop (𝓝 0) := by
  have ht := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => log √(n:ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have he : Tendsto (fun n : ℕ => log 4/√(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  convert (he.add (h.const_mul 8)).const_mul (5/2) using 1
  · ext i
    rw [Real.log_sqrt (Nat.cast_nonneg i)]
    ring
  · norm_num

end XXZ.Step70.Poles
