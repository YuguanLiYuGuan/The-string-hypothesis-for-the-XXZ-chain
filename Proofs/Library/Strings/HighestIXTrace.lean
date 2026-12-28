import StringsIX.HighestIXPass
import StringsIX.OddIXTemperature
import StringsIX.FlipIXReturn

/-! Proposition 5.6, the two physical Gibbs traces at opposite fields.
The temperature derivatives are taken after the one auxiliary derivative.
No convergence of a family of complex logarithms is required. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product Centered Centered.Cluster
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 600000
variable (c : Model) (b z Δ : ℝ) (n : ℕ)

def highestTrace (e : ℂ) : ℂ :=
  mean (freeExponent b z Δ n) (c.highestPass 1 e)

theorem highestTrace_zero : c.highestTrace b z Δ n 0 = 1 := by
  rw [highestTrace,c.highestPass_start,mean,Matrix.mul_one,mean_one (free_self b z Δ n)]

theorem highestTrace_derivative :
    HasDerivAt (c.highestTrace b z Δ n)
      (mean (freeExponent b z Δ n) (c.returnOp false 1)) 0 := by
  let K := state (freeExponent b z Δ n)
  have h (x : Bits n) := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun (y : Bits n) _ => (c.highestPass_deriv 1 y x).const_mul (K x y))
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ => h x)

theorem return_mean_sum (a : Bool) :
    (mean (freeExponent b z Δ n) (c.returnOp a 1))/(n:ℂ) =
      ∑ k ∈ range n, TraceLimit.density b z Δ (c.localOps false a) k n := by
  let X := freeExponent b z Δ n
  have h : c.returnOp a (1 : Equiv.Perm (Fin n)) =
      ∑ k ∈ range n, ∑ i, c.array false a n k i := by
    simp_rw [c.sum_length]
    exact c.returnOp_lengths a 1
  rw [h]
  have e (k : ℕ) : (∑ i, mean X (c.array false a n k i)) =
      ∑ i ∈ range (n-k), mean X (TraceLimit.readSite (c.localOps false a) k i n) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      mean X (TraceLimit.readSite (c.localOps false a) k i n))]
    apply sum_congr rfl
    intro i _
    rw [c.translated_array, TraceLimit.readSite, dite_eq_left i.isLt]
  change mean X _ / _ = _
  rw [show mean X (∑ k ∈ range n, ∑ i, c.array false a n k i) =
       ∑ k ∈ range n, mean X (∑ i, c.array false a n k i) by
        simp only [mean,Finset.mul_sum,trace_sum],Finset.sum_div]
  simp_rw [mean_sum,e]
  rfl

def oddFirst (z Δ : ℝ) (n : ℕ) (b : ℝ) : ℂ :=
  deriv (c.highestTrace b z Δ n) 0 / (n:ℂ) -
  deriv (c.highestTrace b (-z) Δ n) 0 / (n:ℂ)

theorem oddFirst_eq :
    c.oddFirst z Δ n b =
      (∑ k ∈ range n, TraceLimit.density b z Δ (c.localOps false false) k n) -
        ∑ k ∈ range n, TraceLimit.density b z Δ (c.localOps false true) k n := by
  have he := c.spin_returnOp_mean true (1 : Equiv.Perm (Fin n)) b z Δ
  simp only [Bool.not_true] at he
  rw [oddFirst,(c.highestTrace_derivative b z Δ n).deriv,
    (c.highestTrace_derivative b (-z) Δ n).deriv,
    ← he,
    c.return_mean_sum,c.return_mean_sum]

#print axioms highestTrace_zero
#print axioms highestTrace_derivative
#print axioms return_mean_sum
#print axioms oddFirst_eq
end XXZ.StringsIX.Resonance.Model
end
