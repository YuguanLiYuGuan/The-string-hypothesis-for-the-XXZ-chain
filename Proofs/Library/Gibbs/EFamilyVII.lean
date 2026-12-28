import AnnalsGibbs.EResultVII
import AnnalsGibbs.ERatOpenVII
import AnnalsGibbs.ERatPerVII
/-! Rescale the spectral variable before differentiating. The two
end parameters are in the paper's order in the reversed site list. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount
variable {z : ℂ}

theorem per_full_scale (hz : z ≠ 0) (l : List (Fin L)) (η w u : ℂ) :
    Limit.perFull l z η w u = (z⁻¹)^l.length •
      ((U l (z*η) 0 (z*u)).A + w • (U l (z*η) 0 (z*u)).D) := by
  unfold Limit.perFull
  rw [Limit.row_scale hz]
  simp only [Matrix.smul_apply,smul_comm w ((z⁻¹)^l.length),← smul_add]
  rfl

theorem op_full_scale (hz : z ≠ 0) (l : List (Fin L)) (η p q u : ℂ) :
    Limit.opFull l z η p q u = (z⁻¹)^(2*l.length) •
      Open.tau l (z*η) 0 (p*z⁻¹) (q*z⁻¹) (z*u) := by
  simp only [Limit.opFull,Limit.b_scale hz,mul_neg,mul_sub,mul_add,Limit.diag_scale hz,
    smul_comm (Open.b _ _) ((z⁻¹)^(2*l.length)),← smul_add]
  rfl

variable {a Δ : ℝ} {w : EuclideanSpace ℂ (Bits L)}
theorem open_family (hL : 2 ≤ L) (ha : z = 0 → a = 1)
    (hc : Limit.s z (I*a) ≠ 0) (hd : Limit.c z (I*a) = Δ) {p g : ℝ}
    (hw : ‖w‖ = 1)
    (hev : ∀ u : ℂ, ∃ v : ℂ, spinMatrix (Limit.opFull (chain L) z (I*a)
      (Limit.ratio z a p) (Limit.ratio z a g) u) *ᵥ w.ofLp = v • w.ofLp) :
    ∃ e : ℝ, reduced Δ g p 0 false L *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  by_cases hz : z = 0
  · have := ha hz
    subst z a
    have eq : Δ = 1 := by simpa [Limit.c,eq_comm] using hd
    subst Δ
    simp only [ofReal_one,mul_one] at hev
    exact rational_open hL hw hev
  have hs : sinh (z*(I*a)) ≠ 0 := by
    rw [Limit.s_ne hz,mul_ne_zero_iff] at hc
    exact hc.2
  have b (r : ℝ) : Limit.ratio z a r * z⁻¹ * sinh (z*(I*a)) = -(2*(r:ℂ)) := by
    rw [mul_assoc, ← Limit.s_ne hz, Limit.ratio,div_mul_cancel₀ _ hc]
  apply open_line hs hd (b g) (b p) (m:=chain L) (by simpa [chain] using hL)
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (reduced_self _ _ _ _ _ _)
    (sum_descending hL Δ g p) hw
  intro u
  obtain ⟨v,hv⟩ := hev (u/z)
  rw [op_full_scale hz,mul_div_cancel₀ _ hz,spin_smul,smul_mulVec] at hv
  refine ⟨((z⁻¹)^(2*(chain L).length))⁻¹ * v,?_⟩
  rw [← smul_smul,← hv,inv_smul_smul₀ (pow_ne_zero _ (inv_ne_zero hz))]

theorem periodic_family (hL : 2 ≤ L) (ha : z = 0 → a = 1)
    (hc : Limit.s z (I*a) ≠ 0) (hd : Limit.c z (I*a) = Δ) {φ : ℝ}
    (hw : ‖w‖ = 1)
    (hev : ∀ u : ℂ, ∃ v : ℂ, spinMatrix (Limit.perFull (chain L) z (I*a) (twist φ) u)
        *ᵥ w.ofLp = v • w.ofLp) :
    ∃ e : ℝ, reduced Δ 0 0 φ true L *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  by_cases hz : z = 0
  · have := ha hz
    subst z a
    have eq : Δ = 1 := by simpa [Limit.c,eq_comm] using hd
    subst Δ
    simp only [ofReal_one,mul_one] at hev
    exact rational_periodic hL hw hev
  have hs : sinh (z*(I*a)) ≠ 0 := by
    rw [Limit.s_ne hz,mul_ne_zero_iff] at hc
    exact hc.2
  apply periodic_line hs hd hL hw
  intro u
  obtain ⟨v,hv⟩ := hev (u/z)
  rw [per_full_scale hz,mul_div_cancel₀ _ hz,spin_smul,smul_mulVec] at hv
  refine ⟨((z⁻¹)^(chain L).length)⁻¹ * v,?_⟩
  rw [← smul_smul,← hv,inv_smul_smul₀ (pow_ne_zero _ (inv_ne_zero hz))]

#print axioms per_full_scale
#print axioms op_full_scale
#print axioms open_family
#print axioms periodic_family

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
