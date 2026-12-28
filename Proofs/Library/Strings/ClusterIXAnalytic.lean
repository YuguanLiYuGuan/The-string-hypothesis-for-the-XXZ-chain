import StringsIX.ClusterIXAssembly
import StringsIX.ClusterIXPerron
import StringsIX.ClusterIXProjection
import Mathlib.Analysis.Analytic.Constructions

/-! Analytic continuation of the bulk functional in a complex field.
We fix the two eigenvectors at the centre only. Near that centre the
inverse of 1 - T + P₀ supplies an explicit quotient. Analyticity of
eigenvectors as functions of the field is never assumed. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {H : Product.State}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
variable {F J : Transfer E} {W : ℂ → Flow E G} {z : ℂ}

theorem analytic_apply {A : ℂ → E →L[ℂ] G} {x : ℂ → E}
    (ha : AnalyticAt ℂ A z) (hx : AnalyticAt ℂ x z) :
    AnalyticAt ℂ (fun w => A w (x w)) z :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] G)).analyticAt_bilinear _).comp₂ ha hx

theorem analytic_comp {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {A : ℂ → G →L[ℂ] B} {X : ℂ → E →L[ℂ] G}
    (ha : AnalyticAt ℂ A z) (hx : AnalyticAt ℂ X z) :
    AnalyticAt ℂ (fun w => (A w).comp (X w)) z :=
  ((ContinuousLinearMap.compL ℂ E G B).analyticAt_bilinear _).comp₂ ha hx

structure AnalyticSites (W : ℂ → Flow E G) (z : ℂ) : Prop where
  site : ∀ a b, AnalyticAt ℂ (fun t => (W t).site a b) z
  inc : AnalyticAt ℂ (fun t => (W t).inc) z
  res : AnalyticAt ℂ (fun t => (W t).res) z

theorem AnalyticSites.transfer (h : AnalyticSites W z) :
    AnalyticAt ℂ (fun t => (W t).transfer) z := by
  unfold Flow.transfer
  exact Finset.analyticAt_fun_sum _ fun a _ => analytic_comp h.res (analytic_comp (h.site a a) h.inc)

theorem AnalyticSites.block (h : AnalyticSites W z) (x y : Bits d) :
    AnalyticAt ℂ (fun t => (W t).block x y) z := by
  have hw (n : ℕ) (x y : Bits n) : AnalyticAt ℂ (fun t => (W t).word x y) z := by
    induction n with
    | zero => simp only [Flow.word_nil]; exact analyticAt_const
    | succ n ih =>
      simp only [Flow.word_cons]
      exact (h.site _ _).mul (ih _ _)
  exact analytic_comp h.res (analytic_comp (hw d x y) h.inc)

theorem AnalyticSites.operator (h : AnalyticSites W z) (X : Physical d) :
    AnalyticAt ℂ (fun t => (W t).operator X) z := by
  unfold Flow.operator assemble
  exact Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun y _ =>
    (analyticAt_const (v:=X x y)).smul (h.block x y)

def inverseAt (F : Transfer E) (T : E →L[ℂ] E) := Ring.inverse (1-T+F.P)

namespace Perron

def scalar (h : Perron F) (T : E →L[ℂ] E) :=
  h.u ((inverseAt F T * inverseAt F T) h.v)

def localValue (h : Perron F) (T A : E →L[ℂ] E) :=
  h.u (inverseAt F T (A (inverseAt F T h.v))) / h.scalar T

theorem agrees [CompleteSpace E] (h : Perron F) (g : Perron J) (hi : IsUnit (1-J.T+F.P))
    (A : E →L[ℂ] E) :
    h.localValue J.T A = g.u (A g.v) := by
  let R := inverseAt F J.T
  let u : E →L[ℂ] ℂ := (h.scalar J.T)⁻¹ • h.u.comp R
  have he : ∀ x, J.P x = u x • R h.v := by
    intro x
    rw [(projection_formula g.gap h.projection hi).2]
    change (h.scalar J.T)⁻¹ • R (F.P (R x)) = ((h.scalar J.T)⁻¹ * h.u (R x)) • R h.v
    rw [h.projection,map_smul,mul_smul]
  have hh := (sandwich he A).symm.trans (sandwich g.projection A)
  have hb := smul_left_injective ℂ (projection_ne g.gap) hh
  change (h.scalar J.T)⁻¹ * h.u (R (A (R h.v))) = _ at hb
  rw [localValue,div_eq_inv_mul]
  exact hb

theorem inverse_regular [CompleteSpace E] {T : ℂ → E →L[ℂ] E}
    (ht : AnalyticAt ℂ T z) (hi : IsUnit (1-T z+F.P)) :
    AnalyticAt ℂ (fun t => inverseAt F (T t)) z := by
  have hh : AnalyticAt ℂ (fun t => 1-T t+F.P) z :=
    (analyticAt_const.sub ht).add analyticAt_const
  exact (analyticAt_inverse (𝕜:=ℂ) hi.unit).comp (f:=fun t => 1-T t+F.P) (x:=z) hh

theorem scalar_regular [CompleteSpace E] (h : Perron F) {T : ℂ → E →L[ℂ] E}
    (ht : AnalyticAt ℂ T z) (hi : IsUnit (1-T z+F.P)) :
    AnalyticAt ℂ (fun t => h.scalar (T t)) z := by
  have hr := inverse_regular ht hi
  exact (h.u.analyticAt _).comp (analytic_apply (hr.mul hr) analyticAt_const)

theorem regular [CompleteSpace E] (h : Perron F) {T A : ℂ → E →L[ℂ] E}
    (ht : AnalyticAt ℂ T z) (ha : AnalyticAt ℂ A z)
    (hi : IsUnit (1-T z+F.P)) (hn : h.scalar (T z) ≠ 0) :
    AnalyticAt ℂ (fun t => h.localValue (T t) (A t)) z := by
  have hr := inverse_regular ht hi
  have hd := h.scalar_regular ht hi
  unfold localValue
  refine AnalyticAt.fun_div ?_ hd hn
  exact (h.u.analyticAt _).comp (analytic_apply hr (analytic_apply ha
    (analytic_apply hr analyticAt_const)))

end Perron

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.analytic_apply
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.analytic_comp
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.AnalyticSites.transfer
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.AnalyticSites.block
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.AnalyticSites.operator
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.agrees
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.inverse_regular
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.scalar_regular
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Perron.regular
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
