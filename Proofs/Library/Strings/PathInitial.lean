import StringsIX.PathTrace
import StringsIX.PathVertical
import StringsIX.PathResult
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! In the integral representation of I the normalized one-site
trace at zero coupling determines the coefficient (D-1)/(2D).
For this calculation the analytic function is only used along a
compact vertical interval. It may be extended constantly beyond
the ends when applying the theorem on continuous integrals. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open AnnalsGibbs.Inversion.Reorder.Fusion Complex Filter MeasureTheory
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 520000

variable (M : ℕ) (e : Ends) {v : ℂ}

theorem endpoint_re (w : ℂ) : (endpoint M e.η w).re = w.re := by
  simp [endpoint,Ends.η,Complex.mul_re]

theorem imaginary (hv : v.re ≠ 0) (t : ℝ) :
    (insertion M e.η (vertical v t)).im =
      (growth v t - growth (endpoint M e.η v) t) / (2*((M+1:ℕ):ℝ)) := by
  have hn : g M e.η (vertical v t) ≠ 0 :=
    mul_ne_zero (bulk (by rwa [endpoint_re,vertical_re])) (bulk (by rwa [vertical_re]))
  rw [insertion_eq M e.η _ hn,
    show endpoint M e.η (vertical v t) = vertical (endpoint M e.η v) t by
      unfold endpoint vertical; ring,
    show (4:ℂ)*((M+1:ℕ):ℂ) = ((4*((M+1:ℕ):ℝ):ℝ):ℂ) by norm_cast,
    div_ofReal_im,sub_im,growth,growth]
  ring

theorem initial_value (hv : v.re ≠ 0) (y : ℝ) {b : Bool}
    (hb : (endpoint M e.η v).im+v.im = phase b) :
    (edge (endpoint M e.η v) y - edge v y)/2 +
      (∫ t in (0:ℝ)..y, (insertion M e.η (vertical v t)).im) =
    weight (M+1) * (edge (endpoint M e.η v) y - edge v y) := by
  have hw : (endpoint M e.η v).re ≠ 0 := by rwa [endpoint_re]
  have ha := midline (endpoint_re M e v) hb
  simp only [imaginary M e hv]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
      ((continuous_growth hv).intervalIntegrable 0 y) ((continuous_growth hw).intervalIntegrable 0 y),
    integral_growth hv,integral_growth hw,ha,weight]
  have hn : ((M+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem edge_shift {z : Point} {n : ℤ} {w : ℂ}
    (hs : spectral z = w + n*(Real.pi:ℂ)*I) (j : ℕ) :
    Real.log ‖sinh (e.u w j)‖ = H e.α z j := by
  obtain ⟨σ,hσ⟩ := int_shift n
  have hn : ‖σ‖ = 1 := by
    have h := congrArg norm hσ.sq
    rw [norm_pow,norm_one] at h
    nlinarith [norm_nonneg σ]
  have h := initial_height e z 0 j
  rw [start_zero,hs,show e.u (w+n*(Real.pi:ℂ)*I) j = e.u w j+n*(Real.pi:ℂ)*I by
    unfold Ends.u; ring,hσ.sh,norm_mul,hn,one_mul,shifted,Nat.cast_zero,sub_zero] at h
  exact h

def center (w : ℂ) (y : ℝ) := w - (y:ℂ)*I/2

theorem evaluate {z : Point} {n : ℤ} {w : ℂ} (hw : w.re ≠ 0)
    (hs : spectral z = w + n*(Real.pi:ℂ)*I) (b : Bool) :
    let D := M+2
    let y := Twisted.height M b e.α w
    let v := center w y
    (H e.α z D - H e.α z 0)/2 +
      (∫ t in (0:ℝ)..y, (insertion (M+1) e.η (vertical v t)).im) =
    weight D * (H e.α z D - H e.α z 0) := by
  intro D y v
  have hv : v.re ≠ 0 := by simpa [v,center] using hw
  have hh : (endpoint (M+1) e.η v).im + v.im = phase b := by
    simp [endpoint,v,center,y,Twisted.height,Ends.η,Complex.mul_im]
    ring
  have h0 : edge v y = H e.α z 0 := by
    have h := edge_shift e hs 0
    rw [edge,show vertical v y = e.u w 0 by simp [vertical,v,center,Ends.u]]
    exact h
  have hD : edge (endpoint (M+1) e.η v) y = H e.α z D := by
    rw [edge,show vertical (endpoint (M+1) e.η v) y = e.u w D by
      unfold D v endpoint vertical center Ends.u; ring]
    exact edge_shift e hs D
  have h := initial_value (M+1) e hv y hh
  rw [h0,hD] at h
  exact h

#print axioms XXZ.StringsIX.Segment.Plane.Origin.initial_value
#print axioms XXZ.StringsIX.Segment.Plane.Origin.evaluate
end XXZ.StringsIX.Segment.Plane.Origin

namespace XXZ.StringsIX.Segment.Plane.Family
open AnnalsGibbs.Inversion.Reorder.Fusion Complex Filter MeasureTheory Origin
set_option maxHeartbeats 490000

variable {T : Type} [TopologicalSpace T] {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {f : Family T ι} {S : Sigma ι → ℂ → ℕ → ℂ} {J : ℕ → T → Point → ℝ}

theorem continuous_integral {d : T → ℝ → ℝ} {y : ℝ}
    (hc : ContinuousOn d.uncurry (Set.univ ×ˢ Set.uIcc 0 y)) :
    Continuous fun u => ∫ t in (0:ℝ)..y, d u t := by
  let c := fun t : ℝ => max (min 0 y) (min t (max 0 y))
  have he : ∀ t, c t ∈ Set.uIcc 0 y := by
    intro t
    exact ⟨le_max_left _ _,max_le min_le_max (min_le_right _ _)⟩
  have hd : Continuous (Function.uncurry (fun u t => d u (c t))) :=
    hc.comp_continuous (f:=fun p : T × ℝ => (p.1,c p.2))
      (by unfold c; fun_prop) (fun p => ⟨Set.mem_univ _,he _⟩)
  have hh := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) hd 0 y
  refine hh.congr ?_
  intro u
  apply intervalIntegral.integral_congr
  intro t ht
  change d u (c t) = d u t
  rw [show c t = t by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]]

/-- The coefficient of the local insertion is given on the compact
vertical interval. The real function d denotes its imaginary part.
The representative of the observation point may be translated by
any integer multiple of πi, as in the strip argument. -/
def Integral (f : Family T ι) (J : ℕ → T → Point → ℝ) (z : Point) (M : ℕ) : Prop :=
  ∃ (w : ℂ) (n : ℤ) (b : Bool) (d : T → ℝ → ℝ),
    w.re ≠ 0 ∧ spectral z = w + n*(Real.pi:ℂ)*I ∧
    let y := Twisted.height M b f.e.α w
    let v := center w y
    ContinuousOn d.uncurry (Set.univ ×ˢ Set.uIcc 0 y) ∧
    (∀ t ∈ Set.uIcc 0 y, d f.start t = (insertion (M+1) f.e.η (vertical v t)).im) ∧
    ∀ u, J (M+2) u z = (H f.e.α z (M+2:ℕ) - H f.e.α z 0)/2 +
      (∫ t in (0:ℝ)..y, d u t)

theorem left_of_integral {z : Point}
    (h : ∀ M, test f.e.α (M+2) z → f.Integral J z M)
    (hr : ∀ D : ℕ, 2 ≤ D → test f.e.α D z →
      ∀ u, Rate (Prob.large (f.w u)) f.scale (fun y => S y (spectral z) D)
        (H f.e.α z 0 + J D u z)) :
    f.LeftLimit S J z := by
  intro D hd ht
  obtain ⟨M,rfl⟩ : ∃ M, D = M+2 := ⟨D-2,by omega⟩
  obtain ⟨w,n,b,d,hw,hs,hc,h₀,hj⟩ := h M ht
  refine ⟨?_,?_,hr _ hd ht⟩
  · exact (continuous_const.add (continuous_integral hc)).congr (fun u => (hj u).symm)
  rw [hj,intervalIntegral.integral_congr h₀]
  exact Origin.evaluate M f.e hw hs b

variable [PreconnectedSpace T]
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {ν : Measure (AddCircle (2*Real.pi))} [ν.IsAddHaarMeasure]

theorem Represents.results_of_integral (hS : f.Represents S) (hs : f.Strips)
    (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z)
    (h : ∀ᵐ z ∂μ.prod ν, ∀ M, test f.e.α (M+2) z → f.Integral J z M)
    (hr : ∀ᵐ z ∂μ.prod ν, ∀ D : ℕ, 2 ≤ D → test f.e.α D z →
      ∀ u, Rate (Prob.large (f.w u)) f.scale (fun y => S y (spectral z) D)
        (H f.e.α z 0 + J D u z)) :
    ∀ᵐ z ∂μ.prod ν, f.Results J z := by
  apply hS.results hs hq
  filter_upwards [h,hr] with z hz hR
  exact left_of_integral hz hR

#print axioms XXZ.StringsIX.Segment.Plane.Family.Represents.results_of_integral
#print axioms XXZ.StringsIX.Segment.Plane.Family.continuous_integral
#print axioms XXZ.StringsIX.Segment.Plane.Family.left_of_integral
end XXZ.StringsIX.Segment.Plane.Family
end
