import AnnalsGibbs.OpBasisFamily
import AnnalsGibbs.OpEqAction

/-! The open-chain family has a common neighbourhood on which the
Bethe vectors form a basis. The coefficient functions are analytic
throughout the ambient complex space, including both boundary ratios. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L N : ℕ} {l : List (Fin L)}

def actualData (N : ℕ) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    Data (fun z : Parameters L => equation N z.1 z.2.1 z.2.2.1 z.2.2.2)
      (fun z => cleared N l z.1 z.2.1 z.2.2.1 z.2.2.2) (initial L) :=
  Chain.betheData (parameters hl hall) (boundaries l)
    (action_open N (parameters hl hall) rfl (fun z => z.2.2.1) (fun z => z.2.2.2) rfl).onShell

theorem generic_basis (N : ℕ) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    ∀ᶠ z in 𝓝 (initial L), sinh z.1 ≠ 0 →
      BetheBasis (equation N z.1 z.2.1 z.2.2.1 z.2.2.2) (cleared N l z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  (actualData N hl hall).basis

theorem common_open (N : ℕ) (hl : l.Nodup) (hall : ∀ j, j ∈ l) :
    ∃ p : Parameters L, ∀ᶠ z in 𝓝 p,
      BetheBasis (equation N z.1 z.2.1 z.2.2.1 z.2.2.2) (cleared N l z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  obtain ⟨p,_,hp⟩ := (actualData N hl hall).open_basis (U := Set.univ) univ_mem
  exact ⟨p,hp⟩

theorem parameters_analytic (N : ℕ) (p : Parameters L) :
    AnalyticFactors (K := ℂ)
      (fun z : Parameters L => equation N z.1 z.2.1 z.2.2.1 z.2.2.2) p :=
  analytic_equation analyticAt_fst (shifts p) (ratio_plus p) (ratio_minus p) N

theorem matrix_analytic (l : List (Fin L)) (p : Parameters L) (u : ℂ) (i j : Sector L N) :
    AnalyticAt ℂ (fun z : Parameters L => cleared N l z.1 z.2.1 z.2.2.1 z.2.2.2 u i j) p :=
  analytic_cleared analyticAt_fst (shifts p) (ratio_plus p) (ratio_minus p) N l u i j

#print axioms actualData
#print axioms generic_basis
#print axioms common_open
#print axioms parameters_analytic
#print axioms matrix_analytic
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
