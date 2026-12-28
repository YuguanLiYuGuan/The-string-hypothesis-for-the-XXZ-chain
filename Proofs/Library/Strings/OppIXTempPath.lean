import StringsIX.OppIXTemp
import StringsIX.OppStrictConvergence
import StringsIX.SplitIXDerDen

/-! Moving spectral, temperature and field parameters on the physical
strip. The finite free-chain expectation may vary along the same path
as its volume tends to infinity. The two limiting functions of
OppStrictSplit are continuous on any admissible path. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 570000
variable {M n : ℕ} {η u : ℂ} {hp : Interior M η} {c : Model} {Δ z : ℝ}
open Step61.Site.Fusion.Spin.MetricForm.Line
open AnnalsGibbs.Inversion
open Complex (I)
variable {phaseBit : Bool} {b w t x y B K δ : ℝ} {v : ℂ}

/-- Simultaneous convergence of the finite mean when its three arguments
move. Only the limiting spectral point needs to satisfy the inequalities. -/
theorem finite_temp_moving (hp : Interior (M+1) (anisotropy t))
    (hc : BergamaschiChen (linkTemperature b z Δ)) (hv : v ∈ window (M+1) phaseBit t)
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} {s : ι → ℂ} {p : ι → ℝ × ℝ}
    (hN : Tendsto N l atTop) (hs : Tendsto s l (𝓝 v)) (hP : Tendsto p l (𝓝 (b,z))) :
    Tendsto (fun i => finiteMean hp (p i).1 (p i).2 Δ (N i)
        (parameter (M+1) phaseBit t (s i))) l
      (𝓝 (centre hp (parameter (M+1) phaseBit t v) b Δ z)) := by
  obtain ⟨_,_,_,h⟩ := strict_caps_temp b z Δ hv.2 hv.1 hp
  rw [← parameter_eq] at h
  obtain ⟨D,_,hd⟩ := finite_temp_error hc h (window_scalar hv)
  obtain ⟨L,hL⟩ := spectral_modulus hp hv
  have h₁ : Tendsto (fun i => L * dist (s i) v) l (𝓝 0) := by
    simpa only [dist_self,mul_zero] using (hs.dist (tendsto_const_nhds (x:=v))).const_mul L
  have h₂ : Tendsto (fun i => D / Real.sqrt (N i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hN))
  have h₃ := (centre_temp hc h (window_scalar hv)).tendsto.comp hP
  let u := parameter (M+1) phaseBit t v
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hs.eventually hL,hP.eventually hd,
    h₁.eventually_lt_const he',h₂.eventually_lt_const he',
    Metric.tendsto_nhds.mp h₃ (ε/3) he'] with i hn hL' hd' h₄ h₅ h₆
  refine (dist_triangle4 _ (finiteMean hp (p i).1 (p i).2 Δ (N i) u)
    (centre hp u (p i).1 Δ (p i).2) _).trans_lt ?_
  exact (add_lt_add (add_lt_add (((hL' (p i).1 (p i).2 Δ).1 (N i)).trans_lt h₄)
    ((hd' _ hn).trans_lt h₅)) h₆).trans_eq (by ring)

open AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.StringsIX.SplitIX
open Step61.Site.Fusion.Spin

theorem General.dLimit_temp_joint (hi : Interior (M+1) (anisotropy t))
    (hc : BergamaschiChen (linkTemperature b z (Real.cos t)))
    (ha : PassNorm.Admissible (M+1) phaseBit t (v.im - Line.phase phaseBit))
    (hv : v.re ≠ 0) :
    ContinuousAt (fun p : ℂ × ℝ × ℝ => General.dLimit M hi p.2.1 p.2.2 p.1) (v,b,z) := by
  have h := centre_temp_strict hi hc ha hv
  rw [← General.start_eq M phaseBit t] at h
  have ht : Continuous (fun p : ℂ × ℝ × ℝ => (Twisted.start M t p.1,p.2)) :=
    ((Twisted.start_continuous M t).comp continuous_fst).prodMk continuous_snd
  exact h.comp (x:=(v,b,z)) ht.continuousAt

variable {T : Type*} [TopologicalSpace T] {S : Set T}
  {V : T → ℂ} {a w : T → ℝ}

theorem temp_path_comp {F : ℝ → ℝ → ℂ → ℂ}
    (hV : ContinuousOn V S) (ha : ContinuousOn a S) (hw : ContinuousOn w S)
    (h : ∀ s ∈ S, ContinuousAt (fun p : ℂ × ℝ × ℝ => F p.2.1 p.2.2 p.1) (V s,a s,w s)) :
    ContinuousOn (fun s => F (a s) (w s) (V s)) S := by
  intro s hs
  exact (h s hs).comp_continuousWithinAt (f:=fun x => (V x,a x,w x)) (x:=s)
    ((hV s hs).prodMk ((ha s hs).prodMk (hw s hs)))

/-- Composing with a path requires continuity only on its parameter set,
so one-sided endpoints and constrained Gibbs fields are included. -/
theorem General.dLimit_temp_path (hi : Interior (M+1) (anisotropy t))
    (hc : ∀ s ∈ S, BergamaschiChen (linkTemperature (a s) (w s) (Real.cos t)))
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hv : Set.MapsTo V S (Twisted.domain phaseBit δ))
    (hV : ContinuousOn V S) (ha : ContinuousOn a S) (hw : ContinuousOn w S) :
    ContinuousOn (fun s => General.dLimit M hi (a s) (w s) (V s)) S := by
  refine temp_path_comp (F:=General.dLimit M hi) hV ha hw ?_
  intro s hs
  exact General.dLimit_temp_joint (v:=V s) hi (hc s hs)
    (admissible_width (Nat.succ_pos M) hp hd (hv hs).2) (hv hs).1

theorem General.split_temp_path (hi : Interior (M+1) (anisotropy t))
    (hc : ∀ B : ℝ, 0 < B → SpinChainBounds B)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (hv : Set.MapsTo V S (Twisted.domain phaseBit δ))
    (hV : ContinuousOn V S) (ha : ContinuousOn a S) (hw : ContinuousOn w S) :
    let D := fun s => General.dLimit M hi (a s) (w s) (V s)
    let G := fun s => logDeriv (stripBulk M t) (V s)
    ContinuousOn (fun s => G s / 2 + D s) S ∧ ContinuousOn (fun s => G s / 2 - D s) S := by
  intro D G
  have hD : ContinuousOn D S := General.dLimit_temp_path hi
    (fun s _ => (hc _ (linkTemperature_pos (a s) (w s) (Real.cos t))).to_expectations)
    hp hd hv hV ha hw
  have hG : ContinuousOn G S :=
    (strip_bulk_continuous (U:=Twisted.domain phaseBit δ) (fun _ h => h.1) M t).comp hV hv
  exact ⟨(hG.div_const 2).add hD,(hG.div_const 2).sub hD⟩

#print axioms XXZ.StringsIX.Resonance.Opp.finite_temp_moving
#print axioms XXZ.StringsIX.Resonance.Opp.General.dLimit_temp_joint
#print axioms XXZ.StringsIX.Resonance.Opp.temp_path_comp
#print axioms XXZ.StringsIX.Resonance.Opp.General.dLimit_temp_path
#print axioms XXZ.StringsIX.Resonance.Opp.General.split_temp_path
end XXZ.StringsIX.Resonance.Opp
end
