import StringsIX.OppIXPrimitiveAbsolute

/-! For the actual open and twisted systems the gradient can be
substituted into the simultaneous probability limits without changing
the exceptional set. One family of frames suffices to establish the
holomorphy and midline condition for the boundary-independent field. -/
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


open XXZ.StringsIX.SplitIX Product.ScalarQuotient
open Prob Segment.Plane MeasureTheory MeasureTheory.Measure
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

variable {m : (L : ℕ) → Fin (L+1)} {per : Bool} {a g t ν b z : ℝ}
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure]

theorem data_of_frames {c : Model} (hs : c.strip) (G : Frames per c.t a g)
    (hν : 0 < ν) (hν' : ν < 1)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t)) : Data (Real.pi/c.s) (field hs b z) := by
  let _ : ∀ L, Nonempty (Sector L (m L)) :=
    fun L => sector_index_nonempty (Nat.le_of_lt_succ (m L).isLt)
  exact field_data (m := fun L => (m L).val) (V := fun L => G.V L (m L))
    (f := fun L => G.F L (m L)) (q := fun L => G.Q L (m L))
    hs (fun L => G.fixed L (m L)) hν hν' hm hz hU

def odd_at (p s : ℕ) (t : ℝ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hn : sinh (I*t) ≠ 0) (b z : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ (w : ℂ) (hw : w.re ≠ 0), |w.im-Real.pi| < Real.pi/(s:ℝ) →
    let c := observation p s t hs hp hn w hw
    c.mu false b z (Real.cos t) - c.mu true b z (Real.cos t) =
      Odd.value ((s:ℝ)/2) W (w-Real.pi*I)

theorem odd_at_zero (p s : ℕ) (t : ℝ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hn : sinh (I*t) ≠ 0) (b : ℝ) :
    odd_at p s t hs hp hn b 0 (fun _ => 0) := by
  intro w hw _
  simpa only [Odd.zero,observation] using
    odd_zero (observation p s t hs hp hn w hw) b (fun _ => 0) (fun _ => 0)

theorem actual_gradients (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      ∀ᵐ x ∂μ.prod η, Together G P d z x (target b z) p s hs hp hps hn ∧
        ∀ W : ℝ → ℝ, Integrable W → odd_at p s t hs hp hn b z W →
          Together G P d z x
            (fun c h => Odd.grad (minusPotential h b z W) c.w) p s hs hp hps hn := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,hR⟩ :=
    actual_together (μ:=μ) (η:=η) hr hn ht hν hν' b a g φ hm p s hs hp hps hc
  refine ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,?_⟩
  have hU := bulk_cited hc b z (Real.cos t)
  filter_upwards [hR] with x h
  refine ⟨h,fun W hW ho => ⟨h.1,h.2.1,?_⟩⟩
  intro w hw hy hx he
  let c := observation p s t hs hp hn w hw
  have hstrip : c.strip := ⟨hps,hy⟩
  have hd := data_of_frames hstrip G hν (by linarith) hm hD hU
  have eq := (minus_direction hstrip hd hW (ho w hw hy)).gradient
  change General.Both (G.table.openSystem d Route.first (Ends.mk t a g))
    (P.table.periodicSystem d Route.first t φ) x (Odd.grad (minusPotential hstrip b z W) c.w)
  rw [eq]
  exact h.2.2 w hw hy hx he

theorem actual_half_gradient (hr : ∀ L (k : Fin (L+1)), Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 (1/2:ℝ)))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      HasDerivAt (pressure b (Real.cos t)) 0 0 ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      ∀ᵐ x ∂μ.prod η, Together G P d 0 x
        (fun c h => Odd.grad (fun w => potential h b 0 w / 2) c.w) p s hs hp hps hn := by
  obtain ⟨G,P,z,d,hG,hP,_,hD,hM,hB,hR⟩ :=
    actual_gradients (μ:=μ) (η:=η) hr hn ht (by norm_num : (0:ℝ) < 1/2) le_rfl
      b a g φ hm p s hs hp hps hc
  rw [sub_self] at hD
  have hz := half_field hD
  subst z
  refine ⟨G,P,d,hG,hP,hD,hM,hB,?_⟩
  filter_upwards [hR] with x h
  have hz := h.2 (fun _ => 0) (by simp) (odd_at_zero p s t hs hp hn b)
  have he : ∀ (c : Model) (h : c.strip),
      minusPotential h b 0 (fun _ => 0) = fun w => potential h b 0 w / 2 := by
    intro c hc
    funext w
    simp [minusPotential,potential,Odd.potential]
  simpa only [he] using hz

#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.data_of_frames
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.odd_at_zero
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.actual_gradients
#print axioms XXZ.StringsIX.Resonance.Opp.Primitive.actual_half_gradient
end XXZ.StringsIX.Resonance.Opp.Primitive
end
