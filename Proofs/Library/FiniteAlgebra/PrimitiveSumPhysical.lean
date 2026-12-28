import XXZ.PhaseThreePrimitiveSum
import XXZ.PhaseThreePrimitiveGerm
import XXZ.PhaseThreePrimitiveCompanion

/-! Step 20 (2), (4)–(5). Keep both exterior evaluations at
positive shifts using reciprocity in Y. The scalar finite sum uses
the normalization of FusionWidePhysical.W of the Lean 4.19 project. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Comparison.Fused
open Step37

variable {n : ℕ} {z : ℂ} {p : Line n}

theorem vValue_eq (p : Line n) (a : ℤ) (z : ℂ) :
    vValue p a z = (-2:ℂ)⁻¹ * FusionWidePhysical.V (2*n) p.q (FcWronskian.A n p.w) a z := by
  have odd : Odd (2*(2*n)+1) := ⟨2*n, by omega⟩
  rw [FusionWidePhysical.V,show p.q^a*z-1 = -(1-p.q^a*z) by ring,odd.neg_pow,add_comm _ 1]
  simp only [vValue,Line.baxter,div_eq_mul_inv,mul_inv_rev]
  ring

theorem value_eq_W (hz : z ≠ 0) (hg : GoodPoint p z) (j : ℕ)
    (ho : ∀ i : ℕ, i ≤ j+1 → p.baxter (p.q^(-(j:ℤ)+2*(i:ℤ)-1)*z) ≠ 0) :
    value p j z =
      ((-2:ℂ)⁻¹ * z^(2*n) * (if Even j then 1+z else 1)) *
        p.baxter (p.q^(j+1)*z⁻¹) * p.baxter (p.q^(j+1)*z) *
          FusionWidePhysical.W (2*n) p.q (FcWronskian.A n p.w) j z := by
  have hp : p.q^((j:ℤ)+1) = p.q^(j+1) := by rw [zpow_add₀ p.q_ne,zpow_natCast,zpow_one,pow_succ]
  have hm : p.q^(-(j:ℤ)-1) = (p.q^(j+1))⁻¹ := by
    rw [← hp,← zpow_neg,show -(j:ℤ)-1 = -((j:ℤ)+1) by omega]
  have he : p.q^((j+1)*(2*n)) * p.baxter (p.q^(-(j:ℤ)-1)*z) =
      z^(2*n) * p.baxter (p.q^(j+1)*z⁻¹) := by
    rw [hm,baxter_reciprocal p (mul_ne_zero (inv_ne_zero (pow_ne_zero _ p.q_ne)) hz),
      mul_inv_rev,inv_inv,mul_comm z⁻¹,pow_mul,← mul_assoc,← mul_pow,
      mul_inv_cancel_left₀ (pow_ne_zero _ p.q_ne)]
  rw [value_sum hg j ho,mul_assoc (if Even j then 1+z else 1) _ (p.baxter _),he,hp]
  simp only [vValue_eq,← mul_sum,show ∀ i : ℕ, -(j:ℤ)+2*(i:ℤ) = 2*(i:ℤ)-j by intro i; omega,
    FusionWidePhysical.W]
  ring

end XXZ.Step61.Fixed.Comparison.Fused
