import AnnalsGibbs.EGatRatVII
/-! The rational twisted shift gives the very same periodic Hamiltonian. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount

def ratMon (l : List (Fin L)) (t : ℂ) : Aux L :=
  I⁻¹ ^ l.length • coord (Limit.row l 0 I (I*t))

theorem rat_mon_jet (i : Fin L) (l : List (Fin L)) (hl : (i::l).Nodup) :
    Jet (ratMon (i::l)) (shift (i::l)) (front i l 1 * shift (i::l)) := by
  apply ordered_jet ratMon ratGate _ _ rat_gate_jet i l hl
  · funext t
    simp [ratMon,Limit.row,coord_one]
  · intro j m t
    rw [ratMon,show Limit.row (j::m) 0 I (I*t) = Limit.site j 0 I (I*t) *
        Limit.row m 0 I (I*t) by simp [Limit.row]]
    simp only [ratMon,ratGate,coord_mul,List.length_cons,pow_succ,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem rational_periodic {φ : ℝ} (hL : 2 ≤ L) {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1)
    (hev : ∀ u : ℂ, ∃ z : ℂ, spinMatrix (Limit.perFull (chain L) 0 I (twist φ) u) *ᵥ
      w.ofLp = z • w.ofLp) :
    ∃ e : ℝ, reduced 1 0 0 φ true L *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  obtain ⟨d,h⟩ := close_jet hL φ ratMon rat_mon_jet
  apply read_shift (reduced_self _ _ _ _ _ _) hw d h
  intro t
  obtain ⟨v,hv⟩ := hev (I*t)
  refine ⟨I⁻¹ ^ L * v,?_⟩
  have e : trZ (twist φ) (ratMon (chain L) t) = I⁻¹ ^ L • spinMatrix
      (Limit.perFull (chain L) 0 I (twist φ) (I*t)) := by
    rw [trZ,ratMon,show (chain L).length = L by simp [chain],Limit.perFull,spin_add,spin_smul,
      smul_add,smul_comm (I⁻¹ ^ L) (twist φ)]
    rfl
  change trZ _ _ *ᵥ _ = _
  rw [e,smul_mulVec,hv,smul_smul]

#print axioms rat_mon_jet
#print axioms rational_periodic

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
