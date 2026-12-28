import StringsIX.ZeroIXSite
import StringsIX.CumulIXEcho

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
variable {R : ℕ} {A₁ A₂ : Product.Physical R} {S : Finset (Fin R)}

def swapOutside (S : Finset (Fin R)) (p : Spins R × Spins R) : Spins R × Spins R :=
  (fun i => if i ∈ S then p.1 i else p.2 i, fun i => if i ∈ S then p.2 i else p.1 i)

theorem swaps (S : Finset (Fin R)) : Function.Involutive (swapOutside S) := by
  intro p
  ext i <;> by_cases hi : i ∈ S <;> simp [swapOutside,hi]

theorem switch_law (z : ℝ) (S : Finset (Fin R)) (p : Spins R × Spins R) :
    law R z (swapOutside S p).1 * law R z (swapOutside S p).2 = law R z p.1 * law R z p.2 := by
  simp only [law,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [swapOutside,hi,mul_comm]

def expected (z : ℝ) (M : Product.Physical R) := ∑ x, (law R z x:ℂ)*M x x

theorem independent (z : ℝ) (h₁ : supported S A₁) (h₂ : supported Sᶜ A₂) :
    expected z (A₁*A₂) = expected z A₁ * expected z A₂ := by
  have hw : ∑ x, (law R z x : ℂ) = 1 := by rw [← Complex.ofReal_sum,law_sum,Complex.ofReal_one]
  unfold expected
  simp only [product_diag h₁ h₂]
  conv_lhs => rw [←mul_one (∑ x, _),← hw]
  let a (p : Spins R × Spins R) := (law R z p.1:ℂ) * (A₁ p.1 p.1 * A₂ p.1 p.1) * (law R z p.2:ℂ)
  let b (p : Spins R × Spins R) := (law R z p.1:ℂ) * A₁ p.1 p.1 * ((law R z p.2:ℂ) * A₂ p.2 p.2)
  suffices (∑ p, a p) = ∑ p, b p by
    simpa only [Fintype.sum_prod_type,a,b,sum_mul_sum] using this
  refine Fintype.sum_equiv (swaps S).toPerm a b fun p => ?_
  change (law R z p.1:ℂ) * (A₁ p.1 p.1 * A₂ p.1 p.1) * (law R z p.2:ℂ) =
    (law R z (swapOutside S p).1:ℂ) * A₁ (swapOutside S p).1 (swapOutside S p).1 *
      ((law R z (swapOutside S p).2:ℂ) * A₂ (swapOutside S p).2 (swapOutside S p).2)
  have he := congrArg Complex.ofReal (switch_law z S p)
  simp only [Complex.ofReal_mul] at he
  rw [agrees h₁ (swapOutside S p).1 p.1 (fun i hi => by simp [swapOutside,hi]),
    agrees h₂ (swapOutside S p).2 p.1 (fun i hi => by simp [swapOutside,mem_compl.mp hi])]
  linear_combination -(A₁ p.1 p.1 * A₂ p.1 p.1) * he

#print axioms independent
end XXZ.StringsIX.FiniteDifference
end
