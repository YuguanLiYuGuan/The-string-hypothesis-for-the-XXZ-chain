import StringsIX.NodeIXTogether
import StringsIX.FlipIXReturn
import StringsIX.OddGradient

/-! At half filling, the pressure equation forces the real field to be
zero. Both the bulk return difference and the terminal density difference
then vanish. At other densities the odd identity remains an explicit
hypothesis of the reduction to the primitive. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob Model XXZ.StringsIX.SlopeIX
open MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
set_option maxHeartbeats 1000000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable {t b z : ℝ} {m : (L : ℕ) → Fin (L+1)}
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure]

theorem odd_zero (c : Model) (b : ℝ) (T l : ℝ → ℝ) :
    c.mu false b 0 (Real.cos c.t) - c.mu true b 0 (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) (fun u => Odd.W (T u) (l u) 0)
        (c.w-Real.pi*Complex.I) := by
  simp [mu_zero_field,Odd.value,Odd.zero]

theorem potential_zero (s : ℕ) (T l : ℝ → ℝ) :
    Odd.potential ((s:ℝ)/2) (fun u => Odd.W (T u) (l u) 0) = 0 := by
  funext w
  simp [Odd.potential,Odd.zero]

theorem target_zero (b : ℝ) :
    target b 0 = fun (c : Model) (hs : c.strip) => (c.jSite-hs.meanOpp b 0)/2 := by
  funext c hs
  rw [target,terminalMean,mu_zero_field,add_sub_cancel_right]

theorem primitive_strip {c : Model} (hs : c.strip) :
    (((c.s:ℝ)/2:ℝ):ℂ)*(c.w-Real.pi*Complex.I) ∈ Odd.strip := by
  have hp : 0 < (c.s:ℝ) := by exact_mod_cast c.hs
  have he := (lt_div_iff₀ hp).mp hs.2
  change |((((c.s:ℝ)/2:ℝ):ℂ)*(c.w-Real.pi*Complex.I)).im| < Real.pi/2
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,
    abs_mul,abs_of_pos (half_pos hp)]
  linarith

/-- The only identity of §5.6 used here is exactly (odd). -/
theorem target_of_odd {c : Model} (hs : c.strip) {W : ℝ → ℝ} (hw : Integrable W)
    (h : c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*Complex.I)) :
    target b z c hs = (c.jSite-hs.meanOpp b z)/2 -
      Odd.grad (Odd.potential ((c.s:ℝ)/2) W) (c.w-Real.pi*Complex.I) := by
  rw [Odd.primitive hw (primitive_strip hs),← h,target,terminalMean]
  ring

/-- A direct specialization at a model with arbitrary length and boundary
data. Its local free return operators use only p, s, t and w. -/
theorem Together.at_model {c : Model} (hs : c.strip) {a g φ : ℝ}
    {G : Frames false c.t a g} {P : Frames true c.t φ 0} {d : Schedule Route.Interval}
    {x : Point} (h : Together G P d z x (target b z) c.p c.s c.hs c.hp hs.1 c.hn)
    (hx : c.w.re = x.1) (hy : (c.w.im : AddCircle (2*Real.pi)) = x.2) :
    Both (G.table.openSystem d Route.first (Ends.mk c.t a g))
      (P.table.periodicSystem d Route.first c.t φ) x (target b z c hs) :=
  h.2.2 c.w c.hw hs.2 hx hy

theorem Together.primitive {c : Model} (hs : c.strip) {a g φ : ℝ}
    {G : Frames false c.t a g} {P : Frames true c.t φ 0} {d : Schedule Route.Interval}
    {x : Point} (h : Together G P d z x (target b z) c.p c.s c.hs c.hp hs.1 c.hn)
    (hx : c.w.re = x.1) (hy : (c.w.im : AddCircle (2*Real.pi)) = x.2)
    {W : ℝ → ℝ} (hw : Integrable W)
    (ho : c.mu false b z (Real.cos c.t) - c.mu true b z (Real.cos c.t) =
      Odd.value ((c.s:ℝ)/2) W (c.w-Real.pi*Complex.I)) :
    Both (G.table.openSystem d Route.first (Ends.mk c.t a g))
      (P.table.periodicSystem d Route.first c.t φ) x ((c.jSite-hs.meanOpp b z)/2 -
      Odd.grad (Odd.potential ((c.s:ℝ)/2) W) (c.w-Real.pi*Complex.I)) := by
  rw [← target_of_odd hs hw ho]
  exact Together.at_model hs h hx hy

theorem half_field (h : HasDerivAt (pressure b (Real.cos t)) 0 z) : z = 0 :=
  field_zero (pressure_strict b _) (pressure_even b _)
    (subgradient_of_hasDerivAt (pressure_convex b _) h)

theorem actual_half (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 (1/2:ℝ)))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      HasDerivAt (pressure b (Real.cos t)) 0 0 ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      ∀ᵐ x ∂μ.prod η, Together G P d 0 x
        (fun c hs => (c.jSite-hs.meanOpp b 0)/2) p s hs hp hps hn := by
  obtain ⟨G,P,z,d,hG,hP,_,hD,hM,hB,h⟩ :=
    actual_together (μ:=μ) (η:=η) hr hn ht (by norm_num : (0:ℝ) < 1/2) le_rfl
      b a g φ hm p s hs hp hps hc
  rw [sub_self] at hD
  have hz := half_field hD
  subst z
  simp only [target_zero] at h
  exact ⟨G,P,d,hG,hP,hD,hM,hB,h⟩

#print axioms odd_zero
#print axioms potential_zero
#print axioms target_zero
#print axioms primitive_strip
#print axioms target_of_odd
#print axioms Together.at_model
#print axioms Together.primitive
#print axioms half_field
#print axioms actual_half
end XXZ.StringsIX.Resonance.Opp.General
end
