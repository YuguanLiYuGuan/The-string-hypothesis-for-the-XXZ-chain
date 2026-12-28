import StringsIX.AxisCycle
import StringsIX.AxisBranch

/-! The shifted Baxter samples satisfy the period identities for
every complex κ. The sign depends on the degree N in the periodic
chain. At an open end the squared odd function removes the sign. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000
namespace Model
variable (c : Model)
attribute [local fun_prop] analyticAt_fst analyticAt_snd

def arg (z : ℂ × ℂ) (j : ℕ) := 2*c.u z j - c.eta z.1
def sample (a : ℂ → c.QVec) (z : ℂ × ℂ) (j : ℕ) := c.poly (a z.1) (c.arg z j)
def P (a : c.QVec) := deriv (c.poly a) (c.w-I*c.t) / c.poly a (c.w-I*c.t)

theorem sample_at (a : ℂ → c.QVec) (r : ℝ) (v : ℂ) (j : ℕ) :
    c.sample a (c.atW r v) j =
      (c.ends r).sample (c.poly (a (c.arc r))) (c.x v) j := by
  simp only [sample,arg,c.u_at,show (c.atW r v).1 = c.arc r from rfl,c.eta_arc]
  rfl

theorem sample_zero (a : ℂ → c.QVec) (j : ℕ) :
    c.sample a 0 j = c.poly (a 0) (c.w + (2*(j:ℂ)-1)*(I*c.t)) := by
  simp only [sample,arg,u,show (0:ℂ × ℂ).1 = 0 from rfl,show (0:ℂ × ℂ).2 = 0 from rfl,eta_zero]
  congr 1
  ring

theorem sample_period (a : ℂ → c.QVec) (κ z : ℂ) (j : ℕ) :
    c.sample a (κ,z) (j+c.s) = c.omega * c.sample a (κ,z+κ) j := by
  have hx : c.arg (κ,z) (j+c.s)/2 = c.arg (κ,z+κ) j/2 + c.p*(Real.pi:ℂ)*I := by
    rw [arg,c.u_shift,arg]
    ring
  unfold sample omega poly
  by_cases hp : c.per
  · simp only [ite_eq_left hp,hx,Ends.sinh_period,Twisted.cosh_period]
    rw [pow_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : ((-1:ℂ)^c.p)^c.N =
        ((-1:ℂ)^c.p)^i.val * ((-1:ℂ)^c.p)^(c.N-i.val) := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    rw [ht,mul_pow,mul_pow]
    ring
  simp only [ite_eq_right hp,hx,Ends.sinh_period,mul_pow,pow_right_comm _ c.p 2,
    neg_one_sq,one_pow,one_mul]

theorem a_arg (j : ℕ) : AnalyticAt ℂ (fun z => c.arg z j) 0 := by
  unfold arg u eta
  fun_prop

theorem a_sample {a : ℂ → c.QVec} (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0) (j : ℕ) :
    AnalyticAt ℂ (fun z => c.sample a z j) 0 := by
  have hS : AnalyticAt ℂ (fun z => sinh (c.arg z j/2)) 0 := by
    unfold arg u eta; fun_prop
  have hC : AnalyticAt ℂ (fun z => cosh (c.arg z j/2)) 0 := by
    unfold arg u eta; fun_prop
  have hq (k) : AnalyticAt ℂ (fun z : ℂ × ℂ => a z.1 k) 0 :=
    (ha k).comp_of_eq (f:=fun z : ℂ × ℂ => z.1) (by fun_prop) rfl
  unfold sample poly
  by_cases hp : c.per
  · simp only [ite_eq_left hp]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      ((hS.pow _).mul (hC.pow _)).mul (hq i)
  simp only [ite_eq_right hp]
  exact Finset.analyticAt_fun_sum _ fun i _ => ((hS.pow 2).pow _).mul (hq i)

theorem sample_ne {a : ℂ → c.QVec} (hr : c.RegularAt (a 0) c.w)
    (j : ℕ) (hj : j ≤ c.s+1) : c.sample a 0 j ≠ 0 := by
  rw [sample_zero]
  exact hr j hj

def row (a : ℂ → c.QVec) (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) : Line c.s c.omega where
  q := c.sample a
  h := c.h
  r := c.root
  hs := c.hs
  sign := c.sign
  dq j _ := (c.a_sample ha j).differentiableAt
  dh j _ := (c.a_h j).differentiableAt
  hq j hj := c.sample_ne hr j hj
  hh := c.h_ne 0
  dr := c.a_root.differentiableAt
  r0 := c.root_zero
  sq := c.root_sq
  period := Eventually.of_forall fun κ => by
    have h := c.sample_period a κ 0 0
    have h' := c.sample_period a κ (-κ) 0
    have h'' := c.sample_period a κ (-κ) 1
    rw [zero_add,zero_add] at h
    rw [zero_add,neg_add_cancel] at h'
    rw [Nat.add_comm 1,neg_add_cancel] at h''
    exact ⟨h,h',h''⟩

theorem a_poly (a : c.QVec) (w : ℂ) : AnalyticAt ℂ (c.poly a) w := by
  unfold poly
  by_cases hp : c.per
  · simp only [ite_eq_left hp]
    apply Finset.analyticAt_fun_sum
    intro _ _
    fun_prop
  simp only [ite_eq_right hp]
  apply Finset.analyticAt_fun_sum
  intro _ _
  fun_prop

theorem logSlope_Q (a : ℂ → c.QVec) (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) : logSlope (c.row a ha hr).Q = c.P (a 0) := by
  let q := (c.row a ha hr).Q
  have hq : DifferentiableAt ℂ q 0 := (c.a_sample ha 0).differentiableAt
  have hd := hq.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z))
    (0:ℂ) ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ)))
  have hh : (q ∘ fun z : ℂ => ((0:ℂ),z)) = fun z : ℂ => c.poly (a 0) (c.w-I*c.t+z) := by
    funext z
    change c.sample a (0,z) 0 = _
    simp only [sample,arg,u,eta_zero]
    congr 1
    ring
  rw [hh] at hd
  have he : HasDerivAt (fun z : ℂ => c.poly (a 0) (c.w-I*c.t+z))
      (deriv (c.poly (a 0)) (c.w-I*c.t)) 0 := by
    simpa only [add_zero,mul_one,Function.comp_def] using
      ((c.a_poly (a 0) (c.w-I*c.t+0)).differentiableAt.hasDerivAt.comp
        (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_add (c.w-I*c.t)))
  have h0 : q 0 = c.poly (a 0) (c.w-I*c.t) := by
    change q (0,0) = _
    simpa only [Function.comp_apply,add_zero] using congrFun hh 0
  change slope q / q 0 = _
  rw [h0,show slope q = _ from hd.unique he,P]

#print axioms XXZ.StringsIX.Resonance.Model.sample_period
#print axioms XXZ.StringsIX.Resonance.Model.row
#print axioms XXZ.StringsIX.Resonance.Model.logSlope_Q
end Model
end XXZ.StringsIX.Resonance
end
