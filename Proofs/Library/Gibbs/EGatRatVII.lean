import AnnalsGibbs.LimitVIISpin
import AnnalsGibbs.EPerResultVII

/-! In the rational convention the normalized local gate is exactly
the interchange plus t times the identity. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount
theorem spin_limit_site (i : Fin L) (z η u : ℂ) (a b : Bool) :
    spinMatrix (Limit.site i z η u a b) =
      if a = b then Limit.s z (u+η) • E L i.val a a + Limit.s z u • E L i.val (!a) (!a)
      else Limit.s z η • E L i.val b a := by
  ext x y
  obtain ⟨s,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  rw [spinMatrix_apply]
  cases a <;> cases b
  · by_cases h : s = t
    · subst t
      by_cases hi : i ∈ s <;> simp [Limit.site,Block.full,E_diagonal,hi,bits]
    · simp [Limit.site,Block.full,E_diagonal,h]
  · simp [Limit.site,Block.full,E_lower]
  · simp [Limit.site,Block.full,← E_transpose i true false,E_lower]
  · by_cases h : s = t
    · subst t
      by_cases hi : i ∈ s <;> simp [Limit.site,Block.full,E_diagonal,hi,bits]
    · simp [Limit.site,Block.full,E_diagonal,h]


def ratGate (i : Fin L) (t : ℂ) : Aux L := I⁻¹ • coord (Limit.site i 0 I (I*t))

theorem ratGate_eq (i : Fin L) (t : ℂ) :
    ratGate i t = flipSite i + t • (1:Aux L) := by
  ext a b : 1
  change I⁻¹ • spinMatrix (Limit.site i 0 I (I*t) a b) = _
  rw [spin_limit_site,Limit.s_zero,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  by_cases h : a = b
  · subst b
    cases a <;> simp only [ite_true,id_eq,flipSite,of_apply,Bool.not_true,Bool.not_false,
      smul_add,smul_smul,mul_add,← mul_assoc,inv_mul_cancel₀ I_ne_zero,one_mul,← E_diag i] <;> module
  · simp [h,flipSite,smul_smul]

theorem rat_gate_jet (i : Fin L) : Jet (ratGate i) (flipSite i) (first i 1) := by
  have k : first i 1 = 1 := by
    ext a b : 1
    by_cases h : a=b
    · subst b
      cases a <;> simp [first,E_diag i,add_comm (E L i.val true true)]
    · simp [first,h]
  rw [k]
  refine ⟨by simp [ratGate_eq],fun a b => ?_⟩
  simp only [ratGate_eq,Matrix.add_apply,Matrix.smul_apply]
  simpa using! (((hasDerivAt_id' (0:ℂ)).smul_const ((1:Aux L) a b)).const_add (flipSite i a b))

#print axioms rat_gate_jet

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
