import ProofDivisionChain
import Bridge.StepsColFirst
import Bridge.StepsColResp
import Bridge.AngleCont
import Bridge.PairAxisRational
import Bridge.AxisSplitLimit
import StringsIX.OppStrip

/-! The denominator replacement in 05_column.tex:61–67, in the actual
periodic trace on the spins, with the extra row of (3.18). -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Filter Metric
open StringsIX.Resonance StringsIX.Resonance.Model AxPass
open Step61.Site.Fusion.Spin.MetricForm (Line.anisotropy Line.point Line.phase)
open scoped Matrix.Norms.L2Operator Topology Real
set_option maxHeartbeats 1200000
set_option linter.ambiguousOpen false

def PhysicalEstimate (W : Q.Weights) (m : ℕ) (u : ℂ) (z Δ : ℝ) : Prop :=
  (∀ L, DifferentiableAt ℂ (Steps.passP W m L u) 0) ∧
  Control z Δ (fun L => Steps.passP W m L u 0) (fun L => deriv (Steps.passP W m L u) 0) ∧
  Estimate z Δ (fun L => Steps.passP W m L u 0) (fun L => deriv (Steps.passP W m L u) 0)

theorem of_control (W : Q.Weights) (m : ℕ) (u : ℂ) (z Δ : ℝ)
    (hc : let H := localF W.s m W.η (AxisPair.par W m u)
          Control z Δ (fun L => row H L 0) (dot H)) :
    PhysicalEstimate W m u z Δ := by
  let H := localF W.s m W.η (AxisPair.par W m u)
  have hs : StringsIX.Returns.Smooth H := fun a i j =>
    (PairAxis.localF_analytic (f:=W.s) (fun x => Differentiable.analyticAt
      (fun t => (W.deriv t).differentiableAt : Differentiable ℂ W.s) x)
      m W.η (AxisPair.par W m u) a i j).differentiableAt
  have eq (L : ℕ) : Steps.passP W m L u = row H L := funext (Steps.passP_pass W m L u)
  constructor
  · intro L
    rw [eq]
    exact (row_deriv hs L).differentiableAt
  · simp only [eq, (row_deriv hs _).deriv]
    exact ⟨hc, estimate hc⟩

theorem isotropic (M : ℕ) {u : ℂ} (hx : u.re ≠ 0) (hy : |u.im| < 1) (z : ℝ) :
    PhysicalEstimate Q.rational (M+1) u z 1 := by
  obtain ⟨_,_,_,h⟩ := rat_bulk M hx hy 0 z 1
  apply of_control
  rw [PairAxis.par_rational]
  exact control h.laws h.caps.self_of_nhds

theorem easyAxis (M : ℕ) {t : ℝ} {u : ℂ} (hx : Real.sin (u.re/2) ≠ 0)
    (hy : |u.im| < t) (z : ℝ) :
    PhysicalEstimate (Q.trigonometric t) (M+1) u z (Real.cosh t) := by
  obtain ⟨_,_,_,h⟩ := sine_bulk M hy hx 0 z (Real.cosh t)
  apply of_control
  obtain ⟨E,γ,hE,hγ,hc⟩ := control h.laws h.caps.self_of_nhds
  let v := AxisPair.par (Q.trigonometric t) (M+1) u
  change Control z (Real.cosh t)
    (fun L => row (localF Complex.sin (M+1) (Complex.I*t) v) L 0)
    (dot (localF Complex.sin (M+1) (Complex.I*t) v))
  refine ⟨E,γ,hE,hγ,fun L => ?_⟩
  simp only [row,dot,v,PairAxis.passR_sine,PairAxis.derR_sine,PairAxis.par_sine,
    mul_zero,← Finset.smul_sum,norm_smul,norm_neg,Complex.norm_I,one_mul]
  exact hc L

theorem easyPlane {M : ℕ} {ph : Bool} {t : ℝ} {u : ℂ}
    (ha : PassNorm.Admissible (M+1) ph t (u.im - Line.phase ph)) (hx : u.re ≠ 0) (z : ℝ) :
    PhysicalEstimate (Q.hyperbolic t) (M+1) u z (Real.cos t) := by
  have hp : ScalarQuotient.Interior (M+1) (Line.anisotropy t) :=
    Product.Recovery.interior_nonzero ha.positive
  have hl := laws_sinh hp (ScalarQuotient.scalar_ne_point (M+1) ph t (u.im - Line.phase ph) hx)
  obtain ⟨_,_,_,h⟩ := Opp.strict_caps 0 z (Real.cos t) ha hx hp
  have h0 := h.self_of_nhds
  obtain ⟨_,_,_,hc⟩ := capsR_of_decay (z:=z) hl h0.pos
    (fun n i j => by rw [PairAxis.passR_sinh,← Opp.normal_P]; exact h0.norm n i j)
    h0.pos h0.dg
    (h.mono fun w hw n i j => by rw [PairAxis.resR_sinh hp]; exact hw.res n i j)
  apply of_control
  rw [Steps.eta_sinh,Steps.point_sinh M t ph u]
  exact control hl hc.self_of_nhds

theorem rows {α x : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k)
    (hk2 : (k:ℕ∞) ≤ Plane.len α) (hx : x ≠ 0) (z : ℝ) :
    PhysicalEstimate (Q.hyperbolic (π*α)) (Inv.dimR α k - 2 + 1)
      (x + (Line.phase (parityD α k) : ℂ) * Complex.I) z (Real.cos (π*α)) := by
  have hy : |(0:ℝ)| < π * (Plane.row α k).c := by
    rw [abs_zero]
    exact mul_pos Real.pi_pos ((Plane.isLen_len h0 h1).c_pos hk hk2)
  apply easyPlane (ph := parityD α k)
  · simpa using row_admissible h0 h1 hk hk2 hy
  · simpa using hx

#print axioms PhysicalEstimate
#print axioms of_control
#print axioms isotropic
#print axioms easyAxis
#print axioms rows
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
