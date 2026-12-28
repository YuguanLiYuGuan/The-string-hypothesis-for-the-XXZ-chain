import StringsIX.AllIXConclusion

/-! The auxiliary probability law uses the actual physical probability
of each spin sector, transferred to its minority sector, and one fixed
choice of the signed boundary parameters throughout. Both sign choices
are compared to the physical spin trace below. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


open Ensemble AnnalsGibbs.Gibbs
variable {per : Bool} {Q : Frames per t a g} {Δ A C H : ℝ}


def reduced (b Δ z A C H : ℝ) (per : Bool) (L : ℕ) (i : Fin (L+1)) :=
  ∑ k ∈ Finset.range (L+1), if fewer L k = i then
    thermalWeights b Δ z A C H per L k else 0

theorem reduced_sum (r : (L : ℕ) → Fin (L+1) → ℝ) (L : ℕ) :
    ∑ i, reduced b Δ z A C H per L i * r L i =
      ∑ k ∈ Finset.range (L+1), thermalWeights b Δ z A C H per L k *
        r L (fewer L k) := by
  simp only [reduced,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (fewer L k)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  simp

theorem reduced_total (L : ℕ) : ∑ i, reduced b Δ z A C H per L i = 1 := by
  have he := reduced_sum (b:=b) (Δ:=Δ) (z:=z) (A:=A) (C:=C) (H:=H) (per:=per)
    (fun _ _ => 1) L
  simp only [mul_one] at he
  rw [he]
  exact mass_total (exponent_self _ _ _ _ _ _ _ _)

theorem reduced_pos (L : ℕ) (i : Fin (L+1)) : 0 ≤ reduced b Δ z A C H per L i := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mass_nonneg (exponent_self _ _ _ _ _ _ _ _) _
  exact le_rfl

def combined (Q : Frames per t a g) (b Δ z A C H : ℝ) : Prob.Weights Index where
  p L i := reduced b Δ z A C H per L i.1 *
    boltzmann (fun j : Sector L i.1 => -b * Q.energy L ⟨i.1,j⟩) i.2
  pos L i := mul_nonneg (reduced_pos _ _) (boltzmann_nonneg _ _)
  total := Eventually.of_forall fun L => by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ (reduced_total (b:=b) (Δ:=Δ) (z:=z) (A:=A) (C:=C) (H:=H) (per:=per) L)
    apply Finset.sum_congr rfl
    intro k _
    let : Nonempty (Sector L k) := sector_index_nonempty (Nat.le_of_lt_succ k.2)
    dsimp only
    rw [← Finset.mul_sum,sum_boltzmann,mul_one]

#print axioms reduced_sum
#print axioms reduced_total
#print axioms reduced_pos
#print axioms combined
end XXZ.StringsIX.Resonance.Opp.Absolute
end
