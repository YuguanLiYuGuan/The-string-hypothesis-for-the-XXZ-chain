import XXZ.PhaseThreeTangentSelect

/-! The maximal nonzero layer has the support of one row, and its
lowest coefficient is forced to vanish by the next layer. -/
noncomputable section
open Filter Finset Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open XXZ.Step37 hiding order
open Comparison FusionPhysicalFrozenGrid FusionPhysicalFrozenRows
open FusionPhysicalFrozenShift (height)
open FusionPhysicalFrozenHoleCounts (level)

variable {n : ℕ} {p t : ℕ → Line n}

namespace RowDiff
variable {δ : ℕ → ℂ} {D : ℕ → ℂ[X]}

variable {s : Sheet p}

theorem height_sum (f : Fin (2*n) → ℤ) (e : ℕ) :
    height f e = 2*above f e + rowSize f e := by
  unfold height above rowSize
  rw [Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem Secant.lower (h : Secant s t δ D) (e k : ℕ) (hk : k < above s.f e) :
    (D e).coeff k = 0 := by
  have hu := positive_pow s.small (show 0 < (above s.f e:ℤ)-k by omega)
  have hz := hu.mul (h.coeff (e+1) k)
  rw [zero_mul] at hz
  apply tendsto_nhds_unique (h.coeff e k)
  apply hz.congr'
  filter_upwards with i
  rw [a_step s h.same,←mul_assoc,←zpow_add₀ (p i).q_ne,
    show (above s.f e:ℤ)-k+(k-above s.f e)=0 by ring,zpow_zero,one_mul]

theorem Secant.edge (h : Secant s t δ D) (e : ℕ) (he : D (e+1) = 0) :
    (D e).coeff (above s.f e) = 0 := by
  have hu := h.coeff (e+1) (above s.f e)
  rw [he,coeff_zero] at hu
  apply tendsto_nhds_unique (h.coeff e _)
  exact hu.congr' (Eventually.of_forall fun i => by rw [a_step s h.same,sub_self,zpow_zero,one_mul])

theorem Secant.upper_succ (h : Secant s t δ D) (e k : ℕ) (hk : above s.f e < k) :
    (D (e+1)).coeff k = 0 := by
  have hu := positive_pow s.small (show 0 < (k:ℤ)-above s.f e by omega)
  have hz := hu.mul (h.coeff e k)
  rw [zero_mul] at hz
  apply tendsto_nhds_unique (h.coeff (e+1) k)
  exact hz.congr' (Eventually.of_forall fun i => (a_step s h.same δ e k i).symm)

theorem Secant.upper (h : Secant s t δ D) (e : ℕ) :
    (D e).natDegree ≤ above s.f e + rowSize s.f e := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  cases e with
  | succ e => exact h.upper_succ e k (by rw [above_step]; exact hk)
  | zero =>
    by_cases ht : k ≤ 2*n
    · have he := height_sum s.f 0
      rw [s.total] at he
      have eq (x : Line n) : a x s.f 0 (2*n-k) = a x s.f 0 k := by
        simp only [a,A_centered,coeff_C_mul,centered_coeff (FcWronskian.Q_leading n x.w).2.le ht,
          Nat.cast_zero,zero_mul]
      have ha := h.coeff 0 (2*n-k)
      rw [h.lower _ _ (by omega)] at ha
      apply tendsto_nhds_unique (h.coeff 0 k)
      apply ha.congr'
      filter_upwards with i
      rw [aDiff,aDiff,eq,eq]
    exact coeff_eq_zero_of_natDegree_lt ((h.bound 0).trans_lt (not_le.mp ht))

theorem Secant.empty (h : Secant s t δ D) (e : ℕ) (he : height s.f e = 0) : D e = 0 := by
  have hh := height_sum s.f e
  have h0 := h.upper e
  ext k
  rw [coeff_zero]
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk|hk
  · subst k
    apply tendsto_nhds_unique (h.coeff e 0)
    unfold aDiff
    simp only [a,fun w => (FcWronskian.A_leading n w).2.2,h.same,sub_self,zero_div]
    exact tendsto_const_nhds
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem Secant.divides (h : Secant s t δ D) (e : ℕ) (he : D (e+1) = 0) :
    X^(above s.f e+1) ∣ D e := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h'|h'
  · exact h.lower e k h'
  rw [h',h.edge e he]

end RowDiff
end XXZ.Step61.Fixed.Anchor

