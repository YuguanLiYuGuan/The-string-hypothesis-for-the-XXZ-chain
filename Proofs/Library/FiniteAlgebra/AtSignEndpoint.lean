import XXZ.PhaseThreeAtSignBare
import XXZ.PhaseThreePrimitiveCompanion

/-! Endpoint cancellation in the normalized numerator. Adapted from
FusionPhysicalAnnulus.N and FusionPhysicalFrozenGridEndpoints, using
the (F) companion and no division by an exterior Baxter value at ±1. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Comparison.Fused.AtSign
open FusionPhysicalAnnulus Step37
variable {n j : ℕ} {z : ℂ}

def A₀ (p : Line n) := FcWronskian.A n p.w

def bracket (p : Line n) (j : ℕ) : ℂ[X] :=
  shiftP p.q (-(edge j)) (companion p) * shiftP p.q (edge j) (A₀ p) -
    shiftP p.q (edge j) (companion p) * shiftP p.q (-(edge j)) (A₀ p)

def P (p : Line n) (j : ℕ) : ℂ[X] :=
  C ((-2:ℂ)⁻¹ * p.q^((j+1)*(2*n))) *
    (D p.q j * U j * bracket p j +
      N p.q j * (shiftP p.q (-(edge j)) (A₀ p) * shiftP p.q (edge j) (A₀ p)))

theorem P_degree (p : Line n) (j : ℕ) : (P p j).natDegree ≤ (2+(j+1)) + (2*n+2*n) := by
  have ha (e : ℤ) : (shiftP p.q e (A₀ p)).natDegree ≤ 2*n :=
    (FusionPhysicalFrozenFusionDegree.shift p.q e _).trans (FcWronskian.A_leading n p.w).2.1.le
  have hc (e : ℤ) : (shiftP p.q e (companion p)).natDegree ≤ 2*n := by
    apply (FusionPhysicalFrozenFusionDegree.shift p.q e _).trans
    unfold companion
    rw [← map_mul]
    exact (natDegree_C_mul_le _ _).trans (centered_degree _ _)
  have hb : (bracket p j).natDegree ≤ 2*n+2*n :=
    (natDegree_sub_le ..).trans
      (max_le (natDegree_mul_le_of_le (hc _) (ha _)) (natDegree_mul_le_of_le (hc _) (ha _)))
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_add_le ..).trans
  exact max_le (natDegree_mul_le_of_le
    ((natDegree_mul_le_of_le (degree_D _ _) (degree_U _)).trans (by omega)) hb)
    (natDegree_mul_le_of_le (degree_N _ _) (natDegree_mul_le_of_le (ha _) (ha _)))

theorem companion_reciprocal (p : Line n) {x : ℂ} (hx : x ≠ 0) :
    (companion p).eval x = x^(2*n) * (companion p).eval x⁻¹ := by
  have hd : (FcWronskian.T n p.w).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => FcWronskian.input_high n 0 _ i hi
  rw [companion,eval_mul,eval_mul,eval_C,eval_C,eval_mul,eval_mul,eval_C,eval_C,
    centered_reciprocal hd hx]
  ring

theorem Sign.bracket_zero (hs : Sign j z) (p : Line n) : (bracket p j).eval z = 0 := by
  have nz := mul_ne_zero (zpow_ne_zero (-(edge j)) p.q_ne) hs.ne
  have hr : (A₀ p).eval (p.q^(-(edge j))*z) =
      (p.q^(-(edge j))*z)^(2*n) * (A₀ p).eval (p.q^(-(edge j))*z)⁻¹ :=
    baxter_reciprocal p nz
  simp only [bracket,shiftP,eval_sub,eval_mul,eval_comp,eval_C,eval_X]
  rw [companion_reciprocal p nz,hr,mul_inv,hs.inv,show (p.q^(-(edge j)))⁻¹=p.q^(edge j) by rw [zpow_neg,inv_inv]]
  ring

theorem Sign.P_zero (hs : Sign j z) (p : Line n) : (P p j).eval z = 0 := by
  simp only [P,eval_mul,eval_add,hs.bracket_zero p,hs.N_zero p.q_ne p.q_lt,
    mul_zero,zero_mul,add_zero]

theorem Sign.D_ne (hs : Sign j z) (p : Line n) : (D p.q j).eval z ≠ 0 := by
  rw [D,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => den_ne p.q_ne (hs.safe p.q_lt i)

private theorem clear (a b c d t u m s : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((-2:ℂ)⁻¹ * t) * (m * u * (c * b - d * a) + m * (u * s) * (a*b)) =
      m * ((-2:ℂ)⁻¹ * u * t * a * b * (c/a - d/b + s)) := by
  field_simp [ha,hb]

theorem P_eval (p : Line n) (ho : Ordinary p.q (A₀ p) j z) :
    (P p j).eval z =
      (D p.q j).eval z * ((-2:ℂ)⁻¹ * (U j).eval z * p.q^((j+1)*(2*n)) *
        (A₀ p).eval (p.q^(-(edge j))*z) * (A₀ p).eval (p.q^(edge j)*z) *
        FusionWidePhysical.W (2*n) p.q (A₀ p) j z) := by
  have hL := ho.2 0 (mem_range.mpr (by omega))
  have hR := ho.2 (j+1) (mem_range.mpr (by omega))
  rw [show idx j 0-1= -(edge j) by unfold idx edge; omega] at hL
  rw [show idx j (j+1)-1=edge j by unfold idx edge; omega] at hR
  have hw : WronskianFusionEndpoint.ClearedWronskian (2*n) p.q (A₀ p) (companion p) :=
    physical_wronskian p
  rw [telescope p.q_ne hw j z ho]
  simp only [P,eval_mul,eval_add,eval_C,bracket,shiftP,eval_sub,eval_comp,
    eval_X,N_eval p.q_ne ho.1,rat,A₀]
  exact clear _ _ _ _ _ _ _ _ hL hR

end XXZ.Step61.Fixed.Comparison.Fused.AtSign
