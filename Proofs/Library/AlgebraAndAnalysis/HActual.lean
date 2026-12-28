import XXZ.Paper93BHRAt
import XXZ.Paper93BHFrame
import XXZ.Paper93BHSLine
import XXZ.Paper93BHRRegular
/-! Appendix A.3. Recognize the analytic site response on the same
physical line, first off the resonance and then at its centre. -/
noncomputable section
open Polynomial Complex Matrix Filter Metric
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.H
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step60.Free.Reflection
  Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Fixed.Comparison Step61.Site Step65.Det
  Step65.Station Step65.Orbits
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {c K : ℝ}
set_option maxHeartbeats 1600000

theorem regular_all (hr : UnscaledRead P) (hel : Defined P)
    (hc : CurveData P c) (hc₀ : 0 < c) {x : ℝ}
    (hx : x ∈ Set.Ioo (-2:ℝ) 2) (he : x ∉ GB.exceptions n)
    {w : Index n → ℂ} (hw : IsLine (recovered P (param x,0)) w) :
    Estimate (fun θ => recovered P (param x,θ)) w (c*‖sinh (param x)‖/2) := by
  obtain ⟨hd,hg⟩ := GB.gap_bounds hx he
  have hp := resume hx (lt_min zero_lt_one hd) hg
  have hi : (param x).re = 0 := Step65.Ray.pure _
  have hreg := HR.regular_parameter hx he
  rw [param_eq hx] at hreg
  obtain ⟨W,y,hu,hy,hm⟩ := HR.diagonal_frame hreg (param_eq hx) hr (hel _ hp 0)
  obtain ⟨v,hv,ha⟩ := hw
  obtain ⟨i,rfl⟩ := HR.diagonal_member hu hm hv ha
  let Z := fun θ => recovered P (param x,θ)
  have hA (j) : AnalyticAt ℂ (fun θ => Z θ j) 0 := applied_sites (P j) _ 0 trivial
  have hC : ∀ᶠ θ in 𝓝 (0:FcSite n), ∀ j k, Commute (Z θ j) (Z θ k) :=
    Eventually.of_forall fun θ => HR.recovered_commute (hel _ hp θ)
  obtain ⟨χ,hχ,h₀,hl⟩ := HS.joint_line (Z:=Z) hA hC hu hy hm i
  rw [←h₀]
  exact ordinary hr hel hp hi (mul_pos hc₀ (norm_pos_iff.mpr hp.sinh_ne))
    (hc _ hp hi).2 hχ.continuousAt hl

theorem physical_direction (h : Homogeneous n m d U H A B τ) (hr : UnscaledRead P)
    (hel : Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) (i : Word n)
    (hc : CurveData P c) (hc₀ : 0 < c) :
    Estimate (fun θ j => extended P m θ j (angle d m))
      (data n (A i) (B i) (angle d m)) (c*‖sinh (angle d m)‖/2) := by
  let Z := fun p : ℂ × FcSite n => fun j => extended P m p.2 j p.1
  let a : ℂ × FcSite n := (angle d m,0)
  have hA (j) : AnalyticAt ℂ (fun p => Z p j) a := HS.joint_scaled hr hel hm hn hd h0 h1 j 0
  have hp : Tendsto Prod.fst (𝓝 a) (𝓝 (angle d m)) := continuousAt_fst
  have hC : ∀ᶠ p in 𝓝 a, ∀ j k, Commute (Z p j) (Z p k) :=
    (hp.eventually (commutes_near hr hel hm hn hd h0 h1)).mono fun p hp' => hp' p.2
  obtain ⟨hu,hy,he⟩ := HR.exceptional_frame h hr hel hm hn hd h0 h1
  obtain ⟨χ,hχ,hχ₀,hl⟩ := HR.joint_line_at (Z:=Z) a hA hC hu hy he i
  exact at_resonance h hr hel hm hn hd h0 h1 i hc hc₀ hχ hχ₀ hl

theorem exceptional_lines (hr : UnscaledRead P) (hel : Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hc : CurveData P c) (hc₀ : 0 < c)
    {w : Index n → ℂ} (hw : IsLine (fun j => extended P m 0 j (angle d m)) w) :
    Estimate (fun θ j => extended P m θ j (angle d m)) w (c*‖sinh (angle d m)‖/2) := by
  obtain ⟨U,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  obtain ⟨hu,_,he⟩ := HR.exceptional_frame h hr hel hm hn hd h0 h1
  obtain ⟨v,hv,ha⟩ := hw
  obtain ⟨i,rfl⟩ := HR.diagonal_member hu he hv ha
  exact physical_direction h hr hel hm hn hd h0 h1 i hc hc₀

end XXZ.Paper93B.H

