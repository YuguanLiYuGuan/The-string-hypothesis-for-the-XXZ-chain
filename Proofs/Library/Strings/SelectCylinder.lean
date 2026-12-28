import StringsIX.SelectPeriodic
import StringsIX.SelectIntegral

/-! The empirical measure on the cylinder in exponential coordinates.
Each of its r finite representatives is counted with its multiplicity
in P. The two further groups are at zero and infinity respectively. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Polynomial
variable {M L : ℕ} {t b d : ℝ}

def PeriodicMeasure (L M : ℕ) (Q p : ℂ → ℂ) (P : ℂ[X]) : Prop :=
  let j := P.natTrailingDegree
  let k := P.natDegree
  P ≠ 0 ∧ (∀ w, P.eval (exp (p w)) = exp (p w/2)^M * Q w) ∧
    ∃ (r : ℕ) (u : Fin r → ℂ) (A : ℂ), k ≤ M ∧ k = j+r ∧ j+r+(M-k) = M ∧
      (∀ i, -Real.pi < (p (u i)).im ∧ (p (u i)).im ≤ Real.pi) ∧
      A ≠ 0 ∧ (∀ w, exp (p w/2)^M * Q w =
        exp (p w) ^ j * (A * ∏ i, (exp (p w) - exp (p (u i))))) ∧
      PotentialIdentity L M 1 Q (projectedKernel p)
        (rootMeasure 1 L (positions u (project p) origin infinity j (M-k)))

theorem PeriodicPotential.integral {Q p : ℂ → ℂ} {P : ℂ[X]} {K : ℂ → ℂ → ℝ}
    (h : PeriodicPotential M Q p K P) (hL : 0 < L)
    (hK : ∀ w u, projectedKernel p w (project p u) = K w u) :
    PeriodicMeasure L M Q p P := by
  obtain ⟨hn,he,r,u,C,hk,hd,hm,hu,⟨A,hA,ha⟩,_,hl⟩ := h
  refine ⟨hn,he,r,u,A,hk,hd,hm,hu,hA,ha,of_positions (C:=C) zero_lt_one hL u
    (project p) origin infinity ?_ ?_⟩
  · rw [Fintype.card_fin,one_mul,Nat.add_comm r]
    exact hm
  intro w hw
  simp only [hK,project_zero,project_infinity]
  exact hl w hw

theorem Fixed.periodic_measure {B : Frame L M} {f : Values L M} {q : Coeff L M}
    (h : Fixed true L M t b d B f q) (hL : 0 < L) (i : Sector L M) :
    PeriodicMeasure L M (polynomial true L M t b d f q i) id (cylinder (q i)) :=
  (h.periodic_potential i).integral hL (project_eval id)

theorem SineLines.periodic_measure {m : ℕ → ℕ} {τ : Ends.Values m}
    {q : ∀ n, Coeff n (m n)} (h : SineLines t b τ q) (hL : 0 < L) (i : Sector L (m L)) :
    PeriodicMeasure L (m L) ((sine t b τ L i).eval (q L i)) unwind
      (cylinder (rotateCoeff (q L i))) :=
  (h.periodic_potential L i).integral hL project_sine

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.PeriodicPotential.integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.periodic_measure
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SineLines.periodic_measure
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
