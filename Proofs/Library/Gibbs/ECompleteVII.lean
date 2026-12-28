import AnnalsGibbs.EFamilyVII
import AnnalsGibbs.EPhysicalVII

/-! Joint energy, transfer eigenvalue, and real Baxter solution at
every nonnegative anisotropy in the two physical spin conventions. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open WithLp Step33.WallCount Limit

theorem open_basis (M : ℕ) (hL : 2 ≤ L) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (p g : ℝ) :
    let z := scale Δ
    let a := angle Δ
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (opFull (chain L) z (I*a) (ratio z a p) (ratio z a g) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∃ e : ℝ, reduced Δ g p 0 false L *ᵥ (liftVector (B i)).ofLp = (e:ℂ) • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ q, (Q.openEnds L M (s z) (c z) (τ i) (I*a) p g).RealSolution q := by
  obtain ⟨hz,ha,hc,hd⟩ := physical hΔ
  obtain ⟨B,τ,hB,hw⟩ := Limit.open_gibbs (l:=chain L) M
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain]) hz (angle Δ) p g
  refine ⟨B,τ,hB,fun i => ⟨(hw i).1,(hw i).2.1,?_,(hw i).2.2⟩⟩
  exact open_family (p:=p) (g:=g) hL ha hc hd (hw i).1 (fun u => ⟨τ i u,(hw i).2.1 u⟩)

theorem periodic_basis (M : ℕ) (hL : 2 ≤ L) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (φ : ℝ) :
    let z := scale Δ
    let a := angle Δ
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (perFull (chain L) z (I*a) (twist φ) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∃ e : ℝ, reduced Δ 0 0 φ true L *ᵥ (liftVector (B i)).ofLp = (e:ℂ) • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ q, q ≠ 0 ∧ q ∈ closure (products M z) ∧
          (Q.periodic L M (s z) (c z) (τ i) (I*a) (twist φ)).RealSolution q := by
  obtain ⟨hz,ha,hc,hd⟩ := physical hΔ
  obtain ⟨B,τ,hB,hw⟩ := Limit.periodic_gibbs (l:=chain L) M
    (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain]) hz (angle Δ) φ
  refine ⟨B,τ,hB,fun i => ⟨(hw i).1,(hw i).2.1,?_,(hw i).2.2⟩⟩
  exact periodic_family (φ:=φ) hL ha hc hd (hw i).1 (fun u => ⟨τ i u,(hw i).2.1 u⟩)

#print axioms open_basis
#print axioms periodic_basis

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
