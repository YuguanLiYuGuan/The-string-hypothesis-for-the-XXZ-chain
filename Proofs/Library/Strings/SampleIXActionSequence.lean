import StringsIX.SampleIXActionProduct
import StringsIX.SampleIXActionPoly
import StringsIX.SampleIXActionLimit
import StringsIX.SampleIXUniform
import StringsIX.AxisPointwise

/-! Apply the difference quotient to one converging sequence of joint
bases. The boundary value of the transfer eigenvalue is recovered from
the converging orthonormal vectors. Only the final evaluation of Q at
w-it is required to be nonzero. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

open Matrix
variable {V : c.Basis} {q : c.Polys} {p : ℕ → ℝ}
    {B : ℕ → c.Basis} {f : ℕ → c.Eigenvalues} {a : ℕ → c.Polys}

theorem tendsto_b_vectors (hv : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (V i))) (i : c.Site) :
    Tendsto (fun n => (B n i).ofLp) atTop (𝓝 (V i).ofLp) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hh : Continuous (fun v : EuclideanSpace ℂ c.Site => v j) := by fun_prop
  exact (hh.tendsto (V i)).comp (hv i)

theorem tendsto_b_eigenvalues (hp : Tendsto p atTop (𝓝 c.b))
    (ha : ∀ n, AtAngle c.per c.L c.N c.t (p n) c.d (B n) (f n) (a n))
    (hv : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (V i))) (i : c.Site) (u : ℂ) :
    Tendsto (fun n => f n i u) atTop (𝓝 (valueAt c.per c.t c.b c.d V i u)) := by
  exact (eigen_limit (v:=fun n => B n i) (w:=V i)
    (A:=fun n => Selection.transfer c.per c.L c.N c.t (p n) c.d u)
    (D:=Selection.transfer c.per c.L c.N c.t c.b c.d u) (f:=fun n => f n i u)
    (fun j k => (transfer_continuous c.per c.hn c.b c.d u j k).tendsto.comp hp)
    (tendsto_pi_nhds.mp (c.tendsto_b_vectors hv i)) (fun n => (B n).orthonormal.1 i)
    (fun n => ((ha n).fixed i).1 u)).1

theorem tendsto_b_eigenline (hp : Tendsto p atTop (𝓝 c.b))
    (ha : ∀ n, AtAngle c.per c.L c.N c.t (p n) c.d (B n) (f n) (a n))
    (hv : ∀ i, Tendsto (fun n => B n i) atTop (𝓝 (V i)))
    (hq : ∀ i, Tendsto (fun n => Selection.normalize (a n i)) atTop (𝓝 (q i)))
    (i : c.Site) (hn : c.poly (q i) (c.w-I*c.t) ≠ 0) :
    Tendsto (fun n => ({c with b := p n} : Model).product (f n i) * c.P (a n i)) atTop
      (𝓝 (c.product (valueAt c.per c.t c.b c.d V i) * c.P (q i))) ∧
    ∀ᶠ n in atTop, ({c with b := p n} : Model).op *ᵥ (B n i).ofLp =
      ((1-({c with b := p n} : Model).m) *
        (({c with b := p n} : Model).product (f n i) * c.P (a n i))) • (B n i).ofLp := by
  obtain ⟨hne,hP⟩ := c.tendsto_P_of_normalize (a:=fun n => a n i) (hq i) hn
  refine ⟨(c.tendsto_b_product hp (c.tendsto_b_eigenvalues hp ha hv i)).mul hP,?_⟩
  filter_upwards [hne] with n hh
  let d : Model := {c with b := p n}
  rw [← mul_assoc]
  exact d.eigenvalue (d.angle_pointwise (ha n)) i hh

theorem m_b_op_of_boundary_limit
    (h : BoundaryLimit c.per c.L c.N c.t c.b c.d
      (fun b => Nonresonant c.per c.L c.p c.s c.t b c.d ∧ b ≠ c.b) V q)
    (hm : c.m = 1) (hn : ∀ i, c.poly (q i) (c.w-I*c.t) ≠ 0)
    (hd : ∀ i j : c.Site, DifferentiableAt ℝ (fun x : ℝ => ({c with b := x} : Model).op i j) c.b) :
    c.op = 0 ∧ ∀ i, SampleIX.entryDeriv (fun x : ℝ => ({c with b := x} : Model).op) c.b
      *ᵥ (V i).ofLp = (-deriv (fun x : ℝ => ({c with b := x} : Model).m) c.b *
      c.product (valueAt c.per c.t c.b c.d V i) * c.P (q i)) • (V i).ofLp := by
  obtain ⟨p,B,f,a,hp,hnp,ha,hv,hq⟩ := h
  have hp' : Tendsto p atTop (𝓝[≠] c.b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp,Eventually.of_forall fun n => (hnp n).2⟩
  have hm' : Tendsto (fun n => ({c with b := p n} : Model).m) atTop (𝓝 1) := by
    rw [← hm]
    exact c.m_b_differentiable.continuousAt.tendsto.comp hp
  have he (i : c.Site) := c.tendsto_b_eigenline hp ha hv hq i (hn i)
  have h' := SampleIX.action_on_span (ι:=c.Site) (κ:=c.Site)
    (A:=fun x : ℝ => ({c with b := x} : Model).op)
    (m:=fun x : ℝ => ({c with b := x} : Model).m)
    (V:=fun n i => (B n i).ofLp) (B:=fun i => (V i).ofLp)
    (R:=fun n i => ({c with b := p n} : Model).product (f n i) * c.P (a n i))
    (S:=fun i => c.product (valueAt c.per c.t c.b c.d V i) * c.P (q i))
    hd hp' hm' (c.m_b_quotient hm) (c.basis_span V) (c.tendsto_b_vectors hv)
    (fun i => (he i).1) (fun i => (he i).2)
  exact ⟨h'.1,fun i => by rw [mul_assoc]; exact h'.2 i⟩

#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_vectors
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_eigenvalues
#print axioms XXZ.StringsIX.Resonance.Model.tendsto_b_eigenline
#print axioms XXZ.StringsIX.Resonance.Model.m_b_op_of_boundary_limit
end XXZ.StringsIX.Resonance.Model
end
