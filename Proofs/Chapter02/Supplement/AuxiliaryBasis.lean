import AFHReflect
import ProofAttainOne

/-! The homogeneous sector basis in the order R_{aL} ... R_{a1}
for both periodic and open chains. The spectral parameter and both
boundary fields remain fixed under the change of spin coordinates. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass Q.Generic Q.Generic.ABA
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Matrix
variable {L M : ℕ}
open Complex (I)
open scoped ComplexConjugate
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open Gibbs.Bond (liftVector)
open XXZ.Annals55.BetheFrame (Hom transfer_zero equation_zero)
variable {V : Frame L M} {f : Values L M} {q : Coeff L M}
  {t b g : ℝ} {z : ℂ} {per : Bool}

/-- Any joint frame in manuscript order, before choosing Baxter data. -/
def paperJoint (per : Bool) (z : ℂ) (t b g : ℝ) (V : Frame L M) (f : Values L M) : Prop :=
  ∀ i u, XXZ.Annals55.BetheFrame.transfer per M (Energy.chain L) z 0 t b g u *ᵥ
    (V i).ofLp = f i u • (V i).ofLp

theorem exists_paperJoint (hz : conj z = z ∨ conj z = -z) (per : Bool)
    (L M : ℕ) (t b g : ℝ) :
    ∃ (V : Frame L M) (f : Values L M), paperJoint per z t b g V f := by
  have hl : (Energy.chain L).Nodup := List.nodup_reverse.mpr (List.nodup_finRange L)
  have ha : ∀ j, j ∈ Energy.chain L := by simp [Energy.chain]
  cases per
  · obtain ⟨V,f,h⟩ := Limit.open_basis_Q M hl ha hz t b g
    refine ⟨V,f,fun i u => ?_⟩
    rw [transfer_zero]
    exact (h i).1 u
  · obtain ⟨V,f,h⟩ := Limit.periodic_basis_Q M hl ha hz t b
    refine ⟨V,f,fun i u => ?_⟩
    rw [transfer_zero]
    exact (h i).1 u

theorem paperJoint.hom (hz : conj z = z ∨ conj z = -z) (h : paperJoint per z t b g V f) :
    ∃ q : Coeff L M, Hom per (Energy.chain L) z t b g V f q := by
  have hl : (Energy.chain L).Nodup := List.nodup_reverse.mpr (List.nodup_finRange L)
  have ha : ∀ j, j ∈ Energy.chain L := by simp [Energy.chain]
  have H (i : Sector L M) :
      ∃ c, (XXZ.Annals55.BetheFrame.equation per M z (0 : Fin L → ℂ) t b g (f i)).RealSolution c := by
    have he := h i
    simp only [transfer_zero] at he
    rw [equation_zero]
    cases per
    · exact Limit.open_Q hl ha hz t b g (Bridge.frame_ne V i) he
    · obtain ⟨c,-,-,hc⟩ := Limit.periodic_Q hl ha hz t b (Bridge.frame_ne V i) he
      exact ⟨c,hc⟩
  choose q hq using H
  exact ⟨q,fun i => ⟨h i,hq i⟩⟩

theorem solves_basis (h : Hom per (Energy.chain L) z t b g V f q) (i : Sector L M) :
    Bax.Solves (Bridge.ends per b g) (Limit.s z) (Limit.c z) (t*I) L (f i) (q i) := by
  obtain ⟨he,hq⟩ := h i
  simp only [transfer_zero] at he
  rw [equation_zero] at hq
  rw [mul_comm]
  cases per
  · refine Bridge.solves_op (fun u => ?_) hq
    exact (Open.analytic_joint_eigenvalue (Bridge.frame_ne V i) he
      (Limit.op_u (Energy.chain L) z (I*t) _ _) u).differentiableAt
  · refine Bridge.solves_per (Bridge.twist_ne b) (fun u => ?_) hq
    exact (Open.analytic_joint_eigenvalue (Bridge.frame_ne V i) he
      (Limit.per_u (Energy.chain L) z (I*t) (Q.twist b)) u).differentiableAt

theorem periodic_joint (h : Hom true (Energy.chain L) z t b g V f q) :
    Bridge.JointZ true L M z t b g V f := by
  intro i u
  have he := (h i).1 u
  rw [transfer_zero] at he
  exact he

theorem open_lift (h : Hom false (Energy.chain L) z t b g V f q) (i : Sector L M) (v : ℂ) :
    spinMatrix (Limit.opFull (Energy.chain L) z (I*t) (Limit.ratio z t b) (Limit.ratio z t g) v)
      *ᵥ (liftVector (spinBasis V i)).ofLp = f i v • (liftVector (spinBasis V i)).ofLp := by
  have he := (h i).1 v
  rw [transfer_zero] at he
  rw [spinBasis,OrthonormalBasis.map_apply]
  exact lift_eigenvalue _ (fun N => Limit.op N (Energy.chain L) z (I*t)
    (Limit.ratio z t b) (Limit.ratio z t g) v) (fun _ => Limit.op_restrict _ _ _ _ _ _) he

theorem open_lift_flip (h : Hom false (Energy.chain L) z t b g V f q)
    (i : Sector L M) (v : ℂ) :
    spinMatrix (Limit.opFull (List.finRange L) z (I*t) (Limit.ratio z t b) (Limit.ratio z t g) v)
      *ᵥ (flipState (liftVector (spinBasis V i))).ofLp =
        f i v • (flipState (liftVector (spinBasis V i))).ofLp := by
  apply unflip_action
  rw [reflect_open]
  exact open_lift h i v

#print axioms exists_paperJoint
#print axioms paperJoint.hom
#print axioms solves_basis
#print axioms periodic_joint
#print axioms open_lift
#print axioms open_lift_flip
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
