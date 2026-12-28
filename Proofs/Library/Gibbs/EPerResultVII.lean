import AnnalsGibbs.EPerTraceVII
/-! For T'(0) = A T(0), add a linear term vanishing on the chosen
eigenline to avoid taking a matrix inverse. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount Filter
open scoped Topology

theorem read_shift {H : PS L} (hH : IsSelfAdjoint H)
    {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1)
    {T : ℂ → PS L} {c : ℂ}
    (hT : HasDerivAt T ((c • (1 : PS L) - H)*T 0) (0:ℂ))
    (hk : ∀ v, T 0 *ᵥ v = 0 → v = 0)
    (hev : ∀ t, ∃ z : ℂ, T t *ᵥ w.ofLp = z • w.ofLp) :
    ∃ e : ℝ, H *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  obtain ⟨z,hz⟩ := hev 0
  have hn : z ≠ 0 := by
    intro e
    rw [e,zero_smul] at hz
    have h0 : w = 0 := by ext i; exact congrFun (hk _ hz) i
    simp [h0] at hw
  let K := (c • (1 : PS L) - H)*(z • (1 : PS L) - T 0)
  have d := hT.add ((hasDerivAt_id' (0:ℂ)).smul_const K)
  have key : (c • (1 : PS L) - H) * T 0 + (1:ℂ) • K =
      (z*c) • (1 : PS L) + (-z) • H := by
    unfold K
    rw [one_smul,mul_sub,mul_smul_comm,mul_one]
    module
  rw [key] at d
  apply read_energy hH hw (neg_ne_zero.mpr hn) d
  apply Eventually.of_forall
  intro t
  obtain ⟨a,ha⟩ := hev t
  refine ⟨a,?_⟩
  change (T t + t • K) *ᵥ w.ofLp = _
  simp only [K,add_mulVec,ha,smul_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,hz,
    sub_self,mulVec_zero,smul_zero,add_zero]

theorem periodic_line {η : ℂ} (hc : sinh η ≠ 0) {Δ φ : ℝ} (hz : cosh η = Δ)
    (hL : 2 ≤ L) {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1)
    (hev : ∀ u : ℂ, ∃ z : ℂ, spinMatrix
      ((U (chain L) η 0 u).A + twist φ • (U (chain L) η 0 u).D) *ᵥ w.ofLp = z • w.ofLp) :
    ∃ e : ℝ, reduced Δ 0 0 φ true L *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  obtain ⟨d,h⟩ := periodic_jet hL hc hz φ
  apply read_shift (reduced_self _ _ _ _ _ _) hw d h
  intro t
  obtain ⟨v,hv⟩ := hev (sinh η*t)
  refine ⟨(sinh η)⁻¹ ^ L * v,?_⟩
  rw [tper_eq,smul_mulVec,hv,smul_smul]

#print axioms read_shift
#print axioms periodic_line

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
