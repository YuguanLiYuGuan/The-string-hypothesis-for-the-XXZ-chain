import XXZ.PhaseFourHardyAvg
import Mathlib.Analysis.Normed.Operator.Banach

/-! The form on equivariant sections is invertible, without any bound on
the norm of the cyclic projection. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {J M S : H →L[ℂ] H}



set_option maxHeartbeats 900000
variable {U : H →L[ℂ] H} {d : ℕ}

def compressed (U J : Op) : invariants U →L[ℂ] invariants U :=
  (invariants U).orthogonalProjectionOnto.comp (J.comp (invariants U).subtypeL)

theorem pairing (x y : invariants U) :
    ⟪x,compressed U J y⟫ = ⟪(x:H),J y⟫ :=
  (invariants U).inner_orthogonalProjectionOnto_eq_of_mem_left x (J y)

theorem compressed_self (hs : IsSelfAdjoint J) : IsSelfAdjoint (compressed U J) := by
  change star (compressed U J) = _
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,pairing,←inner_conj_symm,pairing,inner_conj_symm]
  have h := hs.star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [← ContinuousLinearMap.adjoint_inner_right,h]

theorem compressed_unit (hd : 0 < d) (hp : U^d = 1) (hs : IsUnit J)
    (h : J * U = star U * J) : IsUnit (compressed U J) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have ha (x : H) (y : invariants U) : ⟪x,J y⟫ = ⟪⟨avg U d x, avg_fixed hp x⟩,compressed U J y⟫ := by
    rw [pairing]
    change ⟪x,J y⟫ = ⟪avg U d x,J y⟫
    rw [← adj_pair (avg_symm d h),avg_eq hd y.property]
  constructor
  · intro y z hyz
    apply Subtype.ext
    apply (unit_bijective hs).1
    apply ext_inner_left ℂ
    intro x
    rw [ha x y,ha x z,hyz]
  · intro y
    obtain ⟨v,hv⟩ := (unit_bijective hs).2 y.val
    refine ⟨⟨_,avg_fixed hp v⟩,?_⟩
    apply ext_inner_left ℂ
    intro x
    rw [pairing]
    change ⟪x.val,J (avg U d v)⟫ = ⟪x.val,y.val⟫
    rw [adj_pair (avg_symm d h),avg_eq hd x.property,hv]

def onFixed (M : Op) (hc : ∀ x, M (U x) = U (M x)) : invariants U →L[ℂ] invariants U :=
  (M.comp (invariants U).subtypeL).codRestrict (invariants U) (fun x =>
    (fixed_iff _).mpr ((hc _).symm.trans (congrArg M ((fixed_iff _).mp x.property))))

omit [CompleteSpace H] in
theorem onFixed_le (hc : ∀ x, M (U x) = U (M x)) : ‖onFixed M hc‖ ≤ ‖M‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => M.le_opNorm x.val

theorem onFixed_adjoint (hc : ∀ x, M (U x) = U (M x)) (hm : J * M = star M * J) :
    compressed U J * onFixed M hc = star (onFixed M hc) * compressed U J := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x, compressed U J (onFixed M hc y)⟫ =
    ⟪x,ContinuousLinearMap.adjoint (onFixed M hc) (compressed U J y)⟫
  rw [ContinuousLinearMap.adjoint_inner_right,pairing,pairing]
  exact adj_pair hm _ _

end XXZ.Step65.Hardy
end
