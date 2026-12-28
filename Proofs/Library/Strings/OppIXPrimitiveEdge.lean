import StringsIX.OppIXPrimitiveDirection

/-! The two edge factors are evaluated at the translated spectral
parameter ζ = w + iφ. D = M + 2. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Primitive
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Spin.MetricForm Spin.MetricForm.Line
open Reorder Reorder.Fusion Reorder.Fusion.Selection WithLp Q.Generic
open Resonance.Model Resonance.Opp.General

open XXZ.StringsIX.SplitIX InnerProductSpace
open scoped ComplexConjugate

variable {M : ℕ} {t δ : ℝ} {phaseBit : Bool} {w : ℂ} {F : ℂ → ℂ}

def site (M : ℕ) (t : ℝ) (phaseBit : Bool) (j : ℕ) (w : ℂ) :=
  sinh ((Twisted.grid t).u (Twisted.start M t (shift (Line.phase phaseBit) w)) j)

def edge (M : ℕ) (t : ℝ) (phaseBit : Bool) (j : ℕ) :=
  height (site M t phaseBit j)

def integrated (M : ℕ) (t : ℝ) (phaseBit : Bool) (F : ℂ → ℂ) (w : ℂ) :=
  (edge M t phaseBit (M+2) w - edge M t phaseBit 0 w)/2 + profile F w

theorem site_ne (hw : w.re ≠ 0) (M : ℕ) (t : ℝ) (phaseBit : Bool) (j : ℕ) :
    site M t phaseBit j w ≠ 0 :=
  (Twisted.grid t).bulk_ne
    (strip_off (show (shift (Line.phase phaseBit) w).re ≠ 0 by simpa [shift] using hw) M t) j

theorem site_analytic (M : ℕ) (t : ℝ) (phaseBit : Bool) (j : ℕ) (w : ℂ) :
    AnalyticAt ℂ (site M t phaseBit j) w := by
  unfold site Ends.u Twisted.start shift
  fun_prop

theorem edge_harmonic (hw : w.re ≠ 0) (M : ℕ) (t : ℝ) (phaseBit : Bool) (j : ℕ) :
    HarmonicAt (edge M t phaseBit j) w :=
  (site_analytic M t phaseBit j w).harmonicAt_log_norm (site_ne hw M t phaseBit j)

theorem integrated_harmonic (hf : Data δ F) (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    HarmonicOnNhd (integrated M t phaseBit F) (band δ) := by
  intro v hv
  have h := (edge_harmonic hv.1 M t phaseBit (M+2)).sub (edge_harmonic hv.1 M t phaseBit 0)
  have h' : HarmonicAt ((2:ℝ)⁻¹ • (edge M t phaseBit (M+2) - edge M t phaseBit 0)) v :=
    h.const_smul
  unfold integrated
  simpa only [Pi.add_def,Pi.smul_def,Pi.sub_def,smul_eq_mul,
    div_eq_inv_mul] using h'.add (hf.harmonic v hv)

theorem edge_product (M : ℕ) (t : ℝ) (phaseBit : Bool) (w : ℂ) :
    stripBulk M t (shift (Line.phase phaseBit) w) =
      site M t phaseBit (M+2) w * site M t phaseBit 0 w := by
  simp only [stripBulk,Function.comp_apply,SplitIX.bulk,site,Ends.u_zero]

theorem edge_sum (hw : w.re ≠ 0) (M : ℕ) (t : ℝ) (phaseBit : Bool) :
    height (stripBulk M t ∘ shift (Line.phase phaseBit)) w =
      edge M t phaseBit (M+2) w + edge M t phaseBit 0 w := by
  rw [height,Function.comp_apply,edge_product,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (site_ne hw M t phaseBit _))
      (norm_ne_zero_iff.mpr (site_ne hw M t phaseBit _))]
  rfl

theorem edge_reflect (M : ℕ) (t : ℝ) (phaseBit : Bool) (w : ℂ) :
    edge M t phaseBit (M+2) (conj w) = edge M t phaseBit 0 w := by
  let φ := Line.phase phaseBit
  let v := Twisted.start M t (shift φ w)
  have he : (Twisted.grid t).u (Twisted.start M t (shift φ (conj w))) (M+2) =
      conj v + φ*I := by
    unfold v Ends.u Twisted.start shift
    simp only [Twisted.grid,Ends.η,anisotropy,Nat.cast_add,Nat.cast_ofNat,
      map_div₀,map_add,map_mul,map_ofNat,map_natCast,map_sub,conj_I,conj_ofReal]
    ring
  unfold edge height site
  rw [he,Ends.u_zero]
  change Real.log ‖sinh (conj v + φ*I)‖ = Real.log ‖sinh v‖
  unfold φ
  cases phaseBit <;> simp [Line.phase,sinh_add_pi_mul_I,sinh_conj]

theorem edge_mid (M : ℕ) (t : ℝ) (phaseBit : Bool) (x : ℝ) :
    edge M t phaseBit (M+2) x = edge M t phaseBit 0 x := by
  simpa only [conj_ofReal] using edge_reflect M t phaseBit x

theorem integrated_mid (M : ℕ) (t : ℝ) (phaseBit : Bool) (F : ℂ → ℂ) (x : ℝ) :
    integrated M t phaseBit F x = 0 := by
  simp [integrated,edge_mid,profile_mid]

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.site_ne
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.site_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_harmonic
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.integrated_harmonic
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_product
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_sum
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_reflect
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.edge_mid
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.integrated_mid
end XXZ.StringsIX.Resonance.Opp.Primitive
end
