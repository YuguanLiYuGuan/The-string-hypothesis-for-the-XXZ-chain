import XXZ.PhaseThreeTangentSupport
import XXZ.PhaseThreeTangentW

/-! Cancel the higher row by the polynomial transfer equation.
The remaining factor is divisible by X, a consequence of one extra
vanishing coefficient on the current row. -/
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

theorem level_deg (s : Sheet p) (r : ℕ) :
    (level s.f s.b ((r:ℤ)+2)).natDegree = rowSize s.f ((r:ℤ)+2) := by
  rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.degree, ShapeData.count]

theorem level_const (s : Sheet p) (r : ℕ) :
    (level s.f s.b ((r:ℤ)+2)).eval 0 = 1 := by
  rw [FusionPhysicalFrozenHoleCounts.ev]
  simpa [P,mid] using ShapeData.mid_one s.data (r+2)

theorem Secant.quotient (h : Secant s t δ D) (r : ℕ) (he : D (r+1) = 0) {Y : ℂ[X]}
    (hy : D r = Y * (X^(above s.f ((r:ℤ)+2)) * level s.f s.b ((r:ℤ)+2))) :
    ∃ R : ℂ[X], R.eval 0 = 0 ∧ R.natDegree ≤ (ShapeData.O s.f s.b r).card ∧
      (Y.eval (-1) = 0 → R.eval (-1) = 0) ∧
      D r = C (left s.f s.b r) * X^(above s.f r) * R * level s.f s.b ((r:ℤ)+2) := by
  let Z := level s.f s.b ((r:ℤ)+2)
  let k := above s.f r
  let j := above s.f ((r:ℤ)+2)
  have hz : IsCoprime (X^(k+1)) Z := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases h0 : z=0
    · right; simp [h0,Z,level_const]
    · left; simpa using pow_ne_zero (k+1) h0
  rw [← mul_assoc] at hy
  have hd := h.divides r he
  rw [hy] at hd
  obtain ⟨U,hU⟩ := hz.dvd_of_dvd_mul_right hd
  rw [pow_succ,mul_assoc] at hU
  rw [hU] at hy
  refine ⟨X*U,by simp,?_,?_,by rw [ShapeData.left_one s.data,map_one,one_mul];exact hy⟩
  · by_cases hu : X*U = 0
    · simp [hu]
    have hu' := mul_ne_zero (pow_ne_zero k (X_ne_zero (R:=ℂ))) hu
    have hn : level s.f s.b ((r:ℤ)+2) ≠ 0 := by
      intro e
      have h0 := level_const s r
      simp [e] at h0
    have hb := h.upper r
    rw [hy,natDegree_mul hu' hn,level_deg,natDegree_mul (pow_ne_zero _ X_ne_zero) hu,
      natDegree_X_pow, ShapeData.sizes s.data r] at hb
    unfold k at hb
    unfold ShapeData.occSize at hb
    omega
  · intro hz'
    have z := congrArg (fun P : ℂ[X] => P.eval (-1)) hU
    simp only [eval_mul,eval_pow,eval_X,hz',zero_mul] at z
    rw [eval_mul,eval_X]
    exact (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem reverse_eval (P : ℂ[X]) {N : ℕ} (hP : P.natDegree ≤ N) (z : ℂ) (hz : z ≠ 0) :
    (reflect N P).eval z = z^N * P.eval z⁻¹ := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have e := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ N P hP
  simp only [invOf_eq_inv,inv_inv,eval₂_id,inv_pow] at e
  rw [←e]
  field_simp

end RowDiff
end XXZ.Step61.Fixed.Anchor

