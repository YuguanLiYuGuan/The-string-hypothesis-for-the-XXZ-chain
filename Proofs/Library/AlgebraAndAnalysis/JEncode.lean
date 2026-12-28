import XXZ.Paper93BJReal
import XXZ.Paper93BJKReduce
import XXZ.Paper93BJNBounds

/-! The estimates apply to the actual representative with zero coefficients
at all omitted degrees. The derivative of the representative is controlled
by the same uniform bound on a closed unit ball. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

open Metric Annulus

def encCost (L : ℝ) (a : Frame) := JN.price L a + JK.cost a * JN.price L a

def fullCost (L : ℝ) (a : Frame) := encCost L a * a.solvePrice

theorem enc_control {L : ℝ} (hL : 0 ≤ L) : Controlled Frame.growth (encCost L) :=
  (JN.price_control L hL).add (JK.cost_control.mul (JN.price_control L hL)) Frame.growth_scale

theorem full_control {L : ℝ} (hL : 0 ≤ L) : Controlled Frame.growth (fullCost L) :=
  (enc_control hL).mul (Frame.level Frame.solve_control)

theorem enc_ball (a : Frame) (hb : a.bounded)
    {U : ℂ[X]} (hu : U.degree < a.m) {L : ℝ} (hs : coeffSum U ≤ L)
    (y : Param a.n a.m a.k 0) (hy : ‖y-a.u‖ ≤ 1) :
    ‖encodeInput a.w a.d U y‖ ≤ encCost L a := by
  have hL := (coeffSum_nonneg _).trans hs
  have hh := (JN.price_control _ hL).nonneg a
  have h₁ := JN.estimates L hL a hu hs y hy
  have h₂ := JK.reduce_bound a hb y hy _ hh (fun i => (h₁ i).1)
  apply (pi_norm_le_iff_of_nonneg ((enc_control hL).nonneg a)).mpr
  intro i
  have h₃ : JN.price L a ≤ encCost L a :=
    le_add_of_nonneg_right (mul_nonneg (JK.cost_control.nonneg a) hh)
  unfold encodeInput encode
  split
  · exact (h₁ _).2.1.trans h₃
  split
  · exact (h₁ _).2.2.trans h₃
  split
  · exact (h₂ _).trans (le_add_of_nonneg_left hh)
  rw [norm_zero]
  exact hh.trans h₃

theorem enc_deriv (a : Frame) (hb : a.bounded)
    {U : ℂ[X]} (hu : U.degree < a.m) {L : ℝ} (hs : coeffSum U ≤ L) :
    ‖fderiv ℂ (encodeInput a.w a.d U) a.u‖ ≤ encCost L a := by
  apply derivative_bound (fun _ => Family.encoded_at a.positive (Nat.zero_le a.k)
    a.w a.d U analyticAt_id) ((enc_control ((coeffSum_nonneg _).trans hs)).nonneg a)
    (r:=0) _ (mem_closedBall_self le_rfl)
  intro y hy
  erw [mem_closedBall,dist_eq_norm,zero_add] at hy
  exact enc_ball a hb hu hs y hy

/-- The site coefficients in the two orders differ by a permutation. -/
theorem full_chain (a : Frame) {U : ℂ[X]} (hu : U.degree < a.m)
    (he : Corrects a.m a.d U) (u : Param a.n a.m a.k 0) :
    ‖a.CMap u‖ ≤ ‖a.shape.dΦ (encodeInput a.w a.d U a.u)
      (fderiv ℂ (encodeInput a.w a.d U) a.u u)‖ := by
  let π : Limit.Point a.n →L[ℂ] Values a.n 0 :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℂ) (baseIndex a.n i))
  have ha : AnalyticAt ℂ (encodeInput a.w a.d U) a.u :=
    Family.encoded_at a.positive (Nat.zero_le a.k) a.w a.d U analyticAt_id
  have hs := a.shape.analytic_Φ (encodeInput a.w a.d U a.u)
  have hc := Jac.partial_has (chart_analytic a.hm a.hd a.w a.u)
  have ht : (fun x => atChart a.w a.d (angle a.d a.m,x)) =
      π ∘ a.shape.Φ ∘ encodeInput a.w a.d U :=
    funext (chart_site_part a.hm a.hd a.base.bound hu he a.w)
  rw [ht] at hc
  have hd := hc.unique (π.hasFDerivAt.comp a.u
    (hs.differentiableAt.hasFDerivAt.comp a.u ha.differentiableAt.hasFDerivAt))
  rw [Frame.CMap,Frame.α,hd]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact norm_le_pi_norm _ (baseIndex a.n i)

/-- All coefficients, not just their projection to the low rows, are
controlled by the derivative of the actual homogeneous site map. -/
theorem full_inverse (a : Frame) (hb : a.bounded)
    {U : ℂ[X]} (hu : U.degree < a.m) (he : Corrects a.m a.d U)
    {L : ℝ} (hs : coeffSum U ≤ L) (v : Limit.Point a.n) :
    ‖v‖ ≤ fullCost L a * ‖a.shape.dΦ (encodeInput a.w a.d U a.u) v‖ := by
  obtain ⟨u,rfl⟩ := (Specialize.regular a.hm a.hd a.base.bound (frame_directions a) hu he).1.2 v
  have h₁ := (enc_control ((coeffSum_nonneg _).trans hs)).nonneg a
  refine ((fderiv ℂ (encodeInput a.w a.d U) a.u).le_of_opNorm_le
    (enc_deriv a hb hu hs) u).trans ?_
  rw [fullCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((a.lower_bound u).trans (mul_le_mul_of_nonneg_left
    (full_chain a hu he u) (Frame.solve_control.nonneg a))) h₁

end XXZ.Paper93B.Centre
