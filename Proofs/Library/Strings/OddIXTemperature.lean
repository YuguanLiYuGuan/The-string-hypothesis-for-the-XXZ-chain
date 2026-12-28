import StringsIX.AbsIXReturns
import StringsIX.AcrossIXResponse
import StringsIX.OddPrimitive
import StringsIX.RatDifferentTaylor

noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open MeasureTheory Filter Set Complex Finset
open AnnalsGibbs Model Resonance.Opp.Primitive
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
variable {c : Model} {b z : ℝ} {u : ℂ} {W : ℝ → ℝ → ℝ}

/-- Taylor coefficients use a sum over all translates, with open ends. -/
def translatesMean (c : Model) (u : ℂ) (z : ℝ) (a : Bool)
    (cut n : ℕ) (b : ℝ) : ℂ :=
  ∑ k ∈ range cut, TraceLimit.density b z (Real.cos c.t)
    ((c.returnModel (Primitive.shift Real.pi u)).localOps false a) k n

theorem temperature (hs : c.strip) (hu : u ∈ band (Real.pi/c.s))
    (hc : BergamaschiChen (linkTemperature b z (Real.cos c.t))) :
    AnalyticAt ℝ (fun t => returns c t z u) b :=
  let ha := c.returnModel_strip hs.1 (to_central.mpr hu)
  (TraceLimit.analytic_mu ha false hc).sub (TraceLimit.analytic_mu ha true hc)

theorem temperature_coeff (hs : c.strip) (hu : u ∈ band (Real.pi/c.s))
    (hc : BergamaschiChen (linkTemperature b z (Real.cos c.t)))
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (translatesMean c u z false (l n) n) b -
                       iteratedDeriv m (translatesMean c u z true (l n) n) b)
      atTop (𝓝 (iteratedDeriv m (fun t => returns c t z u) b)) := by
  have ha := c.returnModel_strip hs.1 (to_central.mpr hu)
  have hd := fun a => (TraceLimit.analytic_mu ha a hc).contDiffAt (n:=m)
  have he := (TraceLimit.spatial_mu ha false hc hl m).sub
    (TraceLimit.spatial_mu ha true hc hl m)
  rw [← iteratedDeriv_sub (hd false) (hd true)] at he
  exact he

theorem scaled (hu : u ∈ band (Real.pi/c.s)) :
    (((c.s:ℝ)/2:ℝ):ℂ)*u ∈ Odd.strip := by
  have hs : (0:ℝ) < c.s := by exact_mod_cast c.hs
  change |(_ * u : ℂ).im| < _
  rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos (by positivity : 0 < (c.s:ℝ)/2)]
  rw [show (c.s:ℝ)/2 * |u.im| = |u.im| * c.s / 2 by ring]
  exact div_lt_div_of_pos_right ((lt_div_iff₀ hs).mp hu.2) (by norm_num)

theorem value_diff (c : Model) {w : ℝ → ℝ} (hw : Integrable w) :
    DifferentiableOn ℂ (Odd.value (c.s/2) w) (band (Real.pi/c.s)) := by
  have h : DifferentiableOn ℂ (Odd.analyticPrim (c.s/2) w) (band (Real.pi/c.s)) :=
    fun _ hu => (Odd.analytic_deriv hw (scaled hu)).differentiableAt.differentiableWithinAt
  exact (h.deriv (band_open _)).congr (fun _ hu => (Odd.analytic_deriv hw (scaled hu)).deriv.symm)


/-- Reduction of (odd) to the Taylor comparison on the midline.
The right side is not assumed to agree with a thermal observable anywhere.
The finite-chain hypothesis is a limit of finite open-chain trace derivatives;
one may take a different logarithmic cutoff for every order and abscissa. -/
theorem from_spatial_coefficients (hs : c.strip)
    (hc : ∀ t : ℝ, BergamaschiChen (linkTemperature t z (Real.cos c.t)))
    (hw : ∀ t, Integrable (W t))
    (ha : ∀ x : ℝ, x ≠ 0 → AnalyticOnNhd ℝ
        (fun t => Odd.value (c.s/2) (W t) x) Set.univ)
    (hcoef : ∀ (x : ℝ), x ≠ 0 → ∀ m : ℕ, ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧
      Tendsto (fun n => iteratedDeriv m (translatesMean c x z false (l n) n) 0 -
                         iteratedDeriv m (translatesMean c x z true (l n) n) 0)
        atTop (𝓝 (iteratedDeriv m (fun t => Odd.value (c.s/2) (W t) x) 0)))
    (b : ℝ) (hu : u ∈ band (Real.pi/c.s)) :
    returns c b z u = Odd.value (c.s/2) (W b) u := by
  refine band_unique (returns_diff hs (bulk_cited_at (hc b))) (value_diff c (hw b)) ?_ hu
  intro x hx
  have hpos : 0 < Real.pi/(c.s:ℝ) := div_pos Real.pi_pos (by exact_mod_cast c.hs)
  have hx' : (x:ℂ) ∈ band (Real.pi/c.s) := ⟨hx,by simpa using hpos⟩
  have hd : AnalyticOnNhd ℝ (fun t => returns c t z x) Set.univ :=
    fun t _ => temperature hs hx' (hc t)
  refine congrFun (Distinct.Taylor.unique hd (ha x hx) ?_) b
  intro m
  obtain ⟨l,hl,ht⟩ := hcoef x hx m
  exact tendsto_nhds_unique (temperature_coeff hs hx' (hc 0) hl m) ht

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.from_spatial_coefficients

#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.temperature
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.temperature_coeff
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.scaled
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.value_diff
end XXZ.StringsIX.Resonance.Opp.Absolute
end
