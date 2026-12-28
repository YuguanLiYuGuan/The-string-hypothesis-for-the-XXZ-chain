import AnnalsGibbs.ECompleteVII

/-! Recover H, with arbitrary nonzero exchange and longitudinal field,
from the reduced energy in the same sector. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open WithLp Step33.WallCount Limit

theorem actual_action {M : ℕ} (J h hLft hRgt Δ φ : ℝ) (per : Bool) (hJ : J ≠ 0)
    (B : SectorBasis (Sector L M) L M) (i : Sector L M) (e : ℝ)
    (he : reduced Δ (hLft/J) (hRgt/J) φ per L *ᵥ (liftVector (B i)).ofLp =
        (e:ℂ) • (liftVector (B i)).ofLp) :
    hamiltonian J h hLft hRgt Δ φ per L *ᵥ (liftVector (B i)).ofLp =
      ((-(J/2)*e + h*((M:ℝ)-L/2):ℝ):ℂ) • (liftVector (B i)).ofLp := by
  have eq := inverse_temperature J h hLft hRgt Δ φ per (-1) hJ L
  simp only [mul_neg,mul_one,neg_neg,one_mul,one_smul] at eq
  rw [← eq]
  exact sector_gibbs_action (J/2) h Δ _ _ φ per B i e he

theorem open_hamiltonian (M : ℕ) (hL : 2 ≤ L) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (J h hLft hRgt : ℝ) (hJ : J ≠ 0) :
    let p := hRgt/J
    let g := hLft/J
    let z := scale Δ
    let a := angle Δ
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (opFull (chain L) z (I*a) (ratio z a p) (ratio z a g) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∃ e : ℝ, hamiltonian J h hLft hRgt Δ 0 false L *ᵥ (liftVector (B i)).ofLp =
           ((-(J/2)*e + h*((M:ℝ)-L/2):ℝ):ℂ) • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ q, (Q.openEnds L M (s z) (c z) (τ i) (I*a) p g).RealSolution q := by
  obtain ⟨B,τ,hB,hv⟩ := open_basis M hL hΔ (hRgt/J) (hLft/J)
  refine ⟨B,τ,hB,fun i => ⟨(hv i).1,(hv i).2.1,?_,(hv i).2.2.2⟩⟩
  obtain ⟨e,he⟩ := (hv i).2.2.1
  exact ⟨e,actual_action J h hLft hRgt Δ 0 false hJ B i e he⟩

theorem periodic_hamiltonian (M : ℕ) (hL : 2 ≤ L) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (J h φ : ℝ) (hJ : J ≠ 0) :
    let z := scale Δ
    let a := angle Δ
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (perFull (chain L) z (I*a) (twist φ) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∃ e : ℝ, hamiltonian J h 0 0 Δ φ true L *ᵥ (liftVector (B i)).ofLp =
           ((-(J/2)*e + h*((M:ℝ)-L/2):ℝ):ℂ) • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ q, q ≠ 0 ∧ q ∈ closure (products M z) ∧
          (Q.periodic L M (s z) (c z) (τ i) (I*a) (twist φ)).RealSolution q := by
  obtain ⟨B,τ,hB,hv⟩ := periodic_basis M hL hΔ φ
  refine ⟨B,τ,hB,fun i => ⟨(hv i).1,(hv i).2.1,?_,(hv i).2.2.2⟩⟩
  obtain ⟨e,he⟩ := (hv i).2.2.1
  exact ⟨e,actual_action J h 0 0 Δ φ true hJ B i e (by simpa using he)⟩

#print axioms actual_action
#print axioms open_hamiltonian
#print axioms periodic_hamiltonian

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
