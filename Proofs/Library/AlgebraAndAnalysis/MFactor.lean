import XXZ.Paper93BMDet
import XXZ.Paper93BMOutput

/-! The four column determinants of the change of variables in §3.
The identification with the derivative in the original coefficients
is a separate step. -/
noncomputable section
open Polynomial Matrix Equiv Finset
namespace XXZ.Paper93B.String
open Step60.Fusion Step61 Step61.Chart
variable {s n p k a b r N : ℕ} {R : ℂ[X]}
set_option maxHeartbeats 650000
open Step65.Det.Isotropic
variable {P S : ℂ[X]}

theorem parity_change (a k : ℕ) (hs : 0 < s) :
    (-1:ℂ)^(a*(k*s)) * (-1:ℂ)^((s-1)*k) * (-1:ℂ)^k *
      (-1:ℂ)^((k*s)*(a+1)) = 1 := by
  rw [← pow_add, ← pow_add, ← pow_add,
      show a*(k*s)+(s-1)*k+k+(k*s)*(a+1) = 2*(k*s*(a+1)) by
        have h : (s-1)*k+k = s*k := by rw [← Nat.succ_mul,show (s-1).succ=s by omega]
        rw [add_assoc (a*(k*s)),h]
        ring,
      pow_mul]
  simp

def variation (k p : ℕ) (P S : ℂ[X]) :=
  columns (k+k) k (C ((-1:ℂ)^p)*S) (C (-((-1:ℂ)^p))*P)

def signResultant (a k s p : ℕ) (P S : ℂ[X]) : ℂ :=
  (-1:ℂ)^((k*s)*(a+1)) * ((-1:ℂ)^p)^(k*s) * (res P S)^(s-1)

def changes (n k s p : ℕ) (R P S : ℂ[X]) : ℂ :=
  (outputMat n (n-k*s) s p P S).det * (ladder (basisH n s k p R)).det *
    (variation k p P S).det

theorem change_relation (hs : 0 < s) (hk : k*s ≤ n) (hR : R.Monic)
    (ha : R.natDegree = n-k*s) (hP : P.Monic) (hp : P.natDegree = k)
    (ht : S.natDegree ≤ k) (p : ℕ) :
    changes n k s p R P S * signResultant (n-k*s) k s p P S = (Lmat n k s p P S).det := by
  have he := parity_change (n-k*s) k hs
  have hu : res P S * res P S^(s-1) = res P S ^ s := by
    rw [←pow_succ', Nat.sub_add_cancel hs]
  rw [changes, outputMat_det hs p (Nat.sub_add_cancel hk).symm hP hp,
      basisH_det hs hk hR ha,variation,variation_det p hp ht,signResultant,
      Ldet hs p hk hP hp ht,res_dim hP hp ht,← hu]
  conv_rhs =>
    lhs
    rw [← one_mul (((-1:ℂ)^p)^(k*s))]
    lhs
    rw [← he]
  ac_rfl

theorem change_ratio (hs : 0 < s) (hk : k*s ≤ n) (hR : R.Monic)
    (ha : R.natDegree = n-k*s) (hP : P.Monic) (hp : P.natDegree = k)
    (ht : S.natDegree ≤ k) (hc : IsCoprime P S) (p : ℕ) :
    (Lmat n k s p P S).det / changes n k s p R P S =
        signResultant (n-k*s) k s p P S ∧ signResultant (n-k*s) k s p P S ≠ 0 := by
  have hr : res P S ≠ 0 := resultant_ne_zero P S hc
  have hne : (Lmat n k s p P S).det ≠ 0 := by
    rw [Ldet hs p hk hP hp ht,res_dim hP hp ht]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ hr)
  have h := change_relation hs hk hR ha hP hp ht p
  rw [←h] at hne
  exact ⟨(div_eq_iff (left_ne_zero_of_mul hne)).mpr (h.symm.trans (mul_comm _ _)),
    right_ne_zero_of_mul hne⟩

end XXZ.Paper93B.String
