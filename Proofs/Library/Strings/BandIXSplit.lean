import StringsIX.BandIXSites
import StringsIX.BandIXSupport

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}

theorem split_bound (hX : Bound k X x) (hk : 0 < k) (Δ : ℝ) :
    ∃ G : ℕ → JointOp d,
      (∀ i j, k ≤ j → i+1 < j → Bound j (G i) (x * (4*pairCost Δ))) ∧
      (∀ᶠ R in atTop, (X*base d Δ-base d Δ*X) R = (∑ i ∈ range k, G i) R) := by
  let P (i : ℕ) := up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site false i R) (site false (i+1) R))
  let Q (i : ℕ) := up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site true (i+1) R) (site true i R))
  refine ⟨fun i => (X*P i-P i*X)+(X*Q i-Q i*X),?_,?_⟩
  · intro i j hj hi
    have hp : Bound j (P i) (pairCost Δ) := at_pair d Δ _ _ (by omega : i < j) hi
    have hq : Bound j (Q i) (pairCost Δ) := at_pair d Δ _ _ hi (by omega : i < j)
    have hh := hX.rise hj
    exact (((hh.mul hp).sub (hp.mul hh)).add ((hh.mul hq).sub (hq.mul hh))).le (by linarith)
  filter_upwards [hX.support hk Δ,eventually_ge_atTop (2*k+1)] with R hr hR
  have he (i : ℕ) (hi : i ∈ range k) : Q i R = link d Δ R (R-1-1-i) := by
    have := mem_range.mp hi
    simp only [Q,up,site,ite_true,link]
    rw [show R-1-(i+1) = R-1-1-i by omega,show R-1-i = R-1-1-i+1 by omega]
  have hs := split_sum (comm (link d Δ R) (X R)) (N:=R-1) (k:=k) (by omega)
    (fun i hi h₀ h₁ => sub_eq_zero.mpr (hr.2 i hi h₀ h₁).eq)
  simp only [Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  rw [base_eq,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,
    Matrix.one_mul,add_sub_add_left_eq_sub,Finset.mul_sum,Finset.sum_mul,←sum_sub_distrib]
  symm
  refine Eq.trans ?_ hs.symm
  apply sum_congr rfl
  intro i hi
  rw [he i hi]
  rfl

theorem derivative_bound (hx : Bound k X x) (hk : 0 < k)
    (hh : Bound 1 (H - base d Δ) y) :
    let C := y + 4*pairCost Δ
    ∃ A B : JointOp d, Bound k A (x * (C*k)) ∧ Bound (k+1) B (x*C) ∧
      ∀ᶠ R in atTop, (X*H-base d Δ*X) R = (A+B) R := by
  obtain ⟨G,hg,he⟩ := split_bound hx hk Δ
  let A := X*(H - base d Δ) + ∑ i ∈ range (k-1), G i
  have hl := hx.nonneg
  have hy := hh.nonneg
  have hp : 0 ≤ pairCost Δ := by unfold pairCost; positivity
  refine ⟨A,G (k-1),?_,?_,?_⟩
  · have hs := bound_sum (range (k-1)) G (fun _ => x * (4*pairCost Δ))
      fun i hi => hg i k le_rfl (by have := mem_range.mp hi; omega)
    rw [sum_const,card_range,nsmul_eq_mul] at hs
    refine ((hx.mul (hh.rise hk)).add hs).le ?_
    rw [Nat.cast_sub hk,Nat.cast_one]
    have h₀ : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left h₀ (mul_nonneg hl hy),mul_nonneg hl hp]
  · exact (hg (k-1) _ (by omega : k ≤ k+1) (by omega)).le
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hy) hl)
  filter_upwards [he] with R hr
  unfold A
  rw [show X*H - base d Δ*X = X*(H-base d Δ) + (X*base d Δ-base d Δ*X) by
        rw [mul_sub]; abel, Pi.add_apply,hr,add_assoc]
  conv_lhs => rhs; rw [show k = k-1+1 by omega,sum_range_succ]
  simp only [Pi.add_apply]

#print axioms split_bound
#print axioms derivative_bound
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
