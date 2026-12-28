import XXZ.PhaseThreePrimitiveSpecialization
import XXZ.PhaseThreePrimitiveWronskian

/-! Actual eigenlines used in Step 26 §3. A signed test at the endpoint
may be used without adjoining a rational idempotent, as in Step 60 §1. -/

noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FcWronskian Step60.Fusion

variable {n : ℕ} {η : ℝ}

theorem endpoint_square (n : ℕ) :
    endpoint n 0 ^ 2 =
      (globalDen n ^ 2 * C ((4:ℤ)^(2*n))) • (1 : Sq n ℤ[X]) := by
  apply specializeC_ext
  intro η hη
  rw [map_pow, endpoint_specialize _ _ (exp_ne_zero _) (norm_exp_small hη), pow_one,
    _root_.smul_pow, A_square n hη, smul_smul, specializeC_smul, map_one, globalDen, map_mul,
    map_pow, map_mul, map_pow, numericC_X]
  have h : numericC (exp (-(η:ℂ))) (C ((4:ℤ)^(2*n))) = (4:ℂ)^(2*n) := by
    rw [numericC,coe_eval₂RingHom,eval₂_C]
    simp
  rw [h]
  congr 1
  rw [mul_pow, mul_pow, show ((exp (-(η:ℂ)))^n)^2 = (exp (-(η:ℂ)))^(2*n) by
    rw [← pow_mul, Nat.mul_comm n 2]]
  ring

theorem normalizedCharge_mem (n k : ℕ) (η : ℝ) :
    normalizedCharge n (exp (-(η:ℂ))) k ∈ fcAlgebra n ((2*Real.cosh η : ℝ) : ℂ) := by
  have hx : ((2*Real.cosh η : ℝ) : ℂ) = exp (-(η:ℂ)) + (exp (-(η:ℂ)))⁻¹ := by
    rw [ofReal_mul,ofReal_ofNat,ofReal_cosh,two_cosh,← exp_neg,neg_neg,add_comm]
  rw [normalizedCharge_eq n k (exp_ne_zero _), hx]
  apply Subalgebra.smul_mem
  apply Subalgebra.sum_mem
  intro j _
  apply Subalgebra.smul_mem
  exact Algebra.subset_adjoin ⟨j,rfl⟩

structure Line (n : ℕ) where
  η : ℝ
  pos : 0 < η
  v : Word n → ℂ
  ne : v ≠ 0
  τ : FcParameter → ℂ
  w : Index n → ℂ
  charge : ℕ → ℂ
  site_eq : site n (cosh η) w = X^(2*n)
  solves : SolvesOnRay n η τ (Q n w)
  eigen : ∀ u : FcParameter, T n η u.val *ᵥ v = τ u • v
  eigen_charge : ∀ k, normalizedCharge n (exp (-(η:ℂ))) k *ᵥ v = charge k • v

theorem lines_exist (n : ℕ) (hη : 0 < η) :
    ∃ p : Word n → Line n, (∀ i, (p i).η = η) ∧
      ∃ v : Module.Basis (Word n) ℂ (Word n → ℂ), ∀ i, (p i).v = v i := by
  obtain ⟨v,τ,w,hv,hw⟩ := real_basis_wronskian n hη
  choose c hc using fun i k => hv _ (normalizedCharge_mem n k η) i
  exact ⟨fun i => ⟨η,hη,v i,v.ne_zero i,τ i,w i,c i,(hw i).1,(hw i).2.1,(hw i).2.2,hc i⟩,
    fun _ => rfl, v,fun _ => rfl⟩

namespace Line

def q (p : Line n) := exp (-(p.η:ℂ))
theorem q_ne (p : Line n) : p.q ≠ 0 := exp_ne_zero _
theorem q_lt (p : Line n) : ‖p.q‖ < 1 := norm_exp_small p.pos

def baxter (p : Line n) (y : ℂ) := (FcWronskian.A n p.w).eval y
def transfer (p : Line n) (y : ℂ) :=
  ∑ k ∈ Finset.range (2*(2*n)+2+1), y^k * p.charge k

theorem eigen_A (p : Line n) (y : ℂ) :
    Comparison.A n p.q y *ᵥ p.v = p.baxter y • p.v := A_eigen p.pos p.solves p.eigen y

theorem eigen_S (p : Line n) (y : ℂ) :
    S n p.q y *ᵥ p.v = p.transfer y • p.v := by
  simp only [S,transfer,q,sum_mulVec,smul_mulVec,eigen_charge,smul_smul,Finset.sum_smul]

theorem tq (p : Line n) (y : ℂ) :
    p.transfer y * p.baxter (p.q^2*y) =
      (leftFactor (2*n) p.q).eval y * p.baxter y +
      (rightFactor (2*n) p.q).eval y * p.baxter (p.q^4*y) := by
  apply smul_left_injective ℂ p.ne
  dsimp only
  rw [mul_comm, ← smul_smul, ← p.eigen_S, ← mulVec_smul, ← p.eigen_A, mulVec_mulVec,
    show S n p.q y * Comparison.A n p.q (p.q^2*y) = _ from (normalized_full n p.pos).2.2 y,
    add_mulVec, smul_mulVec, smul_mulVec]
  simp only [add_smul, ← smul_smul, ← p.eigen_A]
  rfl

end Line
end XXZ.Step61.Fixed.Comparison
