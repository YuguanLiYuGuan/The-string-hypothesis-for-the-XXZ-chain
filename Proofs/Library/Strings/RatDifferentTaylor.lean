import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! For βᵢ² = 0 take the coefficient of ∏ βᵢ in the product of two
series. Choosing which variables come from the first factor gives a
sum over all subsets. The resulting expression is precisely Leibniz's
rule for the derivative with respect to the real coupling. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Taylor
variable {X Y : ℝ → ℂ} {n : ℕ}

abbrev Coeff (n : ℕ) := Finset (Fin n) → ℂ

def product (P Q : Coeff n) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, P S * Q (univ \ S)

def jet (n : ℕ) (X : ℝ → ℂ) : Coeff n :=
  fun S => iteratedDeriv S.card X 0

theorem product_scale (P Q : Coeff n) (a b : ℂ) :
    product (fun S => a * P S) (fun S => b * Q S) = a*b * product P Q := by
  rw [product,product,Finset.mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem product_jet (n : ℕ) (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) :
    product (jet n X) (jet n Y) = iteratedDeriv n (X * Y) 0 := by
  rw [iteratedDeriv_mul hx.contDiffAt hy.contDiffAt]
  have h := sum_powerset_apply_card (x:=(univ:Finset (Fin n)))
    (fun i => iteratedDeriv i X 0 * iteratedDeriv (n-i) Y 0)
  simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at h
  rw [← h]
  apply sum_congr rfl
  intro S _
  simp only [jet,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

theorem unique (hx : AnalyticOnNhd ℝ X Set.univ) (hy : AnalyticOnNhd ℝ Y Set.univ)
    (h : ∀ n, iteratedDeriv n X 0 = iteratedDeriv n Y 0) : X = Y := by
  have hx₀ := hx 0 (Set.mem_univ _)
  have hy₀ := hy 0 (Set.mem_univ _)
  have hz : analyticOrderAt (X-Y) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hx₀.sub hy₀)).mpr
    intro i _
    rw [iteratedDeriv_sub hx₀.contDiffAt hy₀.contDiffAt,h,sub_self]
  have he : X =ᶠ[𝓝 (0:ℝ)] Y :=
    (analyticOrderAt_eq_top.mp hz).mono fun _ he => sub_eq_zero.mp he
  exact funext fun x => hx.eqOn_of_preconnected_of_eventuallyEq hy isPreconnected_univ
    (Set.mem_univ 0) he (Set.mem_univ x)

end Taylor

#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.product_scale
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.product_jet
#print axioms XXZ.AnnalsGibbs.Distinct.Taylor.unique
end XXZ.AnnalsGibbs.Distinct
end
