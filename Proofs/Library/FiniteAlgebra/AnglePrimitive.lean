import XXZ.ArithmeticAngles
import XXZ.PhaseThreeAngleGeneral
/-! Step 65 §2. Keep denominators reduced and use the variable X = 2Δ. -/
noncomputable section
open Finset Polynomial
open scoped Real
namespace XXZ.Step65.Angle

def numerators (s : ℕ) : Finset ℕ := (range s).filter (s.Coprime ·)
def node (s r : ℕ) : ℝ := 2 * Real.cos (r*π/s)
def psi (s : ℕ) : ℂ[X] := ∏ r ∈ numerators s, (X-C (node s r : ℂ))

theorem degree (s : ℕ) : (psi s).natDegree = s.totient := by
  unfold psi
  rw [natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
  rfl

theorem monic (s : ℕ) : (psi s).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

variable {s r j t : ℕ}
theorem valid (hs : 2 ≤ s) (hr : r ∈ numerators s) :
    0<r ∧ r<s ∧ s.Coprime r := by
  obtain ⟨hr,hc⟩ := mem_filter.mp hr
  have hn : r≠0 := by
    intro h
    rw [h,Nat.coprime_zero_right] at hc
    omega
  exact ⟨Nat.pos_of_ne_zero hn,mem_range.mp hr,hc⟩

theorem angle_strict (hs : 2 ≤ s) (hr : r ∈ numerators s) :
    r * π / s ∈ Set.Ioo 0 π := by
  obtain ⟨h,hlt,-⟩ := valid hs hr
  exact ⟨by positivity, (div_lt_iff₀ (by positivity : (0:ℝ)<s)).mpr (by
    rw [mul_comm π]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) Real.pi_pos)⟩

theorem interior (hs : 2 ≤ s) (hr : r ∈ numerators s) :
    node s r ∈ Set.Ioo (-2) 2 := by
  obtain ⟨h1,h2⟩ := angle_strict hs hr
  have hl := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
    ⟨h1.le,h2.le⟩ h1
  have hu := Real.strictAntiOn_cos ⟨h1.le,h2.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) h2
  rw [Real.cos_zero] at hl
  rw [Real.cos_pi] at hu
  unfold node
  exact ⟨by linarith,by linarith⟩

theorem unique (hs : 2 ≤ s) (hr : r ∈ numerators s)
    (ht : 2 ≤ t) (hj : j ∈ numerators t) (he : node s r=node t j) :
    s=t ∧ r=j := by
  have hx := Real.strictAntiOn_cos.injOn (Set.Ioo_subset_Icc_self (angle_strict hs hr))
    (Set.Ioo_subset_Icc_self (angle_strict ht hj)) (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
  have eq : r*t=j*s := by
    rw [div_eq_div_iff (by positivity : (s:ℝ) ≠ 0) (by positivity : (t:ℝ) ≠ 0)] at hx
    rw [mul_right_comm (r:ℝ),mul_right_comm (j:ℝ)] at hx
    exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' hx
  have hs' : s ∣ t := ((valid hs hr).2.2.dvd_mul_left).mp (by rw [eq]; exact dvd_mul_left _ _)
  have ht' : t ∣ s := ((valid ht hj).2.2.dvd_mul_left).mp (by rw [←eq]; exact dvd_mul_left _ _)
  have h := Nat.dvd_antisymm hs' ht'
  exact ⟨h,Nat.eq_of_mul_eq_mul_right (by omega : 0<t) (by rwa [h] at eq)⟩

end XXZ.Step65.Angle

