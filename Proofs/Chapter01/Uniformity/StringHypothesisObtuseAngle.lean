import AFQPreset
import Join55.TheoremA

/-! The full all_easyPlane_large conclusion for the original angle.
Statement adapted from the project's TheoremA.lean. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Matrix
namespace XXZ.AnnalsGibbs.TBA.Bridge.JointPaper
open Main Lines LinesAxis
variable {α : ℝ}
set_option maxHeartbeats 1500000
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1850000

theorem all_easyPlane_large_original (h1 : 1/2 < α) (h2 : α < 1) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) (e : Boundary) :
    (∃ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
    (∀ n, Roots (neg := false) (α := α) (B n) (w n)) ∧
                  (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
      PresetRoots q s (neg := false) (α := α) (B n) (w n))) ∧
    ∃ l T H : ℝ → ℝ → ℕ → ℝ → ℝ,
      (∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) ∧
      (∀ b z, Tendsto (fun n : ℕ => Real.log (partZ J h (Real.cos (π * α)) e b z n) / (n+2 : ℕ)) atTop (𝓝 (pressP (1-α) (-b) z (l (-b) z)))) ∧
      ∀ (b ν : ℝ), 0 < ν → ν ≤ 1/2 →
        (∃! z, z ≤ 0 ∧ HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z) ∧
        ∀ z, z ≤ 0 → HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1 / 2) z →
          ∀ (B : ∀ n, JointBasis J h (Real.cos (π * α)) e n) (w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool),
                        (∀ n, Roots (neg := false) (α := α) (B n) (w n)) →
                        (∀ q s : ℕ, q.Coprime s → α = q / s → ∀ n,
      PresetRoots q s (neg := false) (α := α) (B n) (w n)) →
            let ρ : ℕ → ℝ → ℝ := rhoP (1-α) z (l (-b) z) (T (-b) z)
            (HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
                          -- the law conditioned on N = M_L
                          (∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
                            (hyperbolic α).RootsConverge (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                              ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
                                fun j => ρ j) ∧
                            ∃ S, (hyperbolic α).StringsCover (fun n => (B n).sector b z (M n)) (e.conv J true M) w
                              (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => ρ j) S) ∧
                          -- the full Gibbs law
                          (hyperbolic α).RootsConverge (fun n => (B n).gibbs b z) (e.conv J true 0) w
                            ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
                              fun j => ρ j) ∧
                          ∃ S, (hyperbolic α).StringsCover (fun n => (B n).gibbs b z) (e.conv J true 0) w
                            (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k) (fun j => ρ j) S) ∧
            (∀ l' T' H', Equil (1-α) (-b) z l' T' H' →
              ∀ j, 1 ≤ j → Reached (1-α) j → l' j = l (-b) z j ∧ T' j = T (-b) z j ∧ H' j = H (-b) z j) ∧
            HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
            -- (1.7), S = Σ_j ∫T_jH₂(ρ_j/T_j), en = -4π sin(π(1-α)) Σ_j σ_j∫K_{A_j}ρ_j, ν = Σ_j u_j∫ρ_j
            (∃ S en : ℝ, YYSumsP (1-α) (T (-b) z) ρ S (-en) ν ∧
              HasDerivAt (fun b => pressP (1-α) (-b) z (l (-b) z)) (-en) b ∧
              pressP (1-α) (-b) z (l (-b) z) = S - b * en + z * (ν - 1 / 2) ∧
              ChainLimits B b z ν (pressP (1-α) (-b) z (l (-b) z)) en) ∧
            -- the Yang–Yang principle
            CompetesP (1-α) (T (-b) z) ρ ∧
            ∀ T' ρ', CompetesP (1-α) T' ρ' → ∃ S' e' ν' : ℝ, YYSumsP (1-α) T' ρ' S' (-e') ν' ∧
              S' - b * e' + z * (ν' - 1 / 2) ≤ pressP (1-α) (-b) z (l (-b) z) ∧
              (S' - b * e' + z * (ν' - 1 / 2) = pressP (1-α) (-b) z (l (-b) z) ↔
                ∀ j, Listed (1-α) j → totP (1-α) T' j =ᵐ[volume] totP (1-α) (T (-b) z) j ∧ ρ' j =ᵐ[volume] ρ j) := by
  have h0 : 0 < α := by linarith
  obtain ⟨_,l,T,H,hs,hl,law⟩ := all_easyPlane_large h1 h2 hJ h e
  refine ⟨FieldZ.exists_basis h0 h2 hJ h false e,l,T,H,hs,hl,?_⟩
  intro b ν hν hu
  obtain ⟨hz,hz'⟩ := law b ν hν hu
  refine ⟨hz,?_⟩
  intro z hn hd B w roots pr
  exact hz' z hn hd B w roots (preset_all_large h0 h2 B w pr)

#print axioms all_easyPlane_large_original
end XXZ.AnnalsGibbs.TBA.Bridge.JointPaper
end
