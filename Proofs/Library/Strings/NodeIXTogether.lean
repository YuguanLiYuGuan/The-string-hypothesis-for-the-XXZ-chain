import StringsIX.NodeIXTogetherFrame

/-! One path and one choice of prescribed polynomials at every length.
A point on the cylinder can be lifted to the strip about π even across
the discontinuity of the chosen representative of the argument. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob Model
open MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
set_option maxHeartbeats 1250000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable {per : Bool} {a g t ν b z : ℝ} {p s : ℕ}
  {m : (L : ℕ) → Fin (L+1)} {d : Schedule Route.Interval}
  {μ : Measure ℝ} [NullSingletonClass μ] [IsProbabilityMeasure μ]
  {η : Measure (AddCircle (2*Real.pi))} [η.IsAddHaarMeasure]

theorem cylinder_lift (x : Point) {w : ℂ} (hr : w.re = x.1)
    (hi : (w.im : AddCircle (2*Real.pi)) = x.2) :
    ∃ n : ℤ, Segment.Plane.spectral x = w/2 + n*(Real.pi:ℂ)*Complex.I := by
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p:=2*Real.pi)
    (x:=2*(Segment.Plane.spectral x).im-w.im)).mp (by rw [AddCircle.coe_sub,spectral_im,hi,sub_self])
  rw [zsmul_eq_mul] at hn
  refine ⟨n,Complex.ext ?_ ?_⟩
  · simp [Complex.mul_re]
    linarith [spectral_re x]
  simp [Complex.mul_im]
  linarith

theorem Frames.node_at {c : Model} (G : Frames per c.t a g)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hG : ∀ L (k : Fin (L+1)), Selection.Prescribed per L k c.p c.s c.t a g
      (G.V L k) (G.F L k) (G.Q L k))
    (hs : c.strip) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((d.m Route.last L).val:ℝ)/L) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure (d.coupling Route.last) (Real.cos c.t)) (ν-1/2) z)
    (hu : uniformBulk (d.coupling Route.last) z (Real.cos c.t))
    {x : Point} (hx : c.w.re = x.1) (hy : (c.w.im : AddCircle (2*Real.pi)) = x.2)
    (hn : ∀ j, (G.chain d Route.first).Q Route.last j x 0 ≠ 0) :
    let f := G.chain d Route.first
    let B := d.coupling Route.last
    Tendsto (node f Route.last (2*Segment.Plane.spectral x)) (large (f.w Route.last))
      (𝓝 (c.terminalMean B z (c.jSite-hs.meanOpp B z))) := by
  obtain ⟨n,hn'⟩ := cylinder_lift x hx hy
  let A := {c with per := per, b := a, d := g}
  have hA : A.strip := hs
  have hnA (j : Sigma Index) : (G.chain d Route.first).q Route.last j (A.w/2) 0 ≠ 0 := by
    have hh := hn j
    rw [Family.Q,hn',G.chain_vertex,vertex_translate (integer_shift n)] at hh
    rw [G.chain_vertex]
    exact right_ne_zero_of_mul hh
  have h := Frames.node_limit (c:=A) d Route.first Route.last G hA
    (fun L => hr L _) (fun L => hG L _) hν hν' hm hz hu hnA
  have he : 2*Segment.Plane.spectral x = c.w+2*(n*(Real.pi:ℂ)*Complex.I) := by rw [hn']; ring
  dsimp only
  rw [he,show node (G.chain d Route.first) Route.last _ = _ from
    funext fun j => G.node_shift d Route.first Route.last j c.w n]
  exact h

def Both (F H : Family Route.Interval Index) (x : Point) (Y : ℂ) : Prop :=
  Tendsto (node F Route.last (2*Segment.Plane.spectral x)) (large (F.w Route.last)) (𝓝 Y) ∧
  Tendsto (node H Route.last (2*Segment.Plane.spectral x)) (large (H.w Route.last)) (𝓝 Y)

def observation (p s : ℕ) (t : ℝ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (w : ℂ) (hw : w.re ≠ 0) : Model :=
  ⟨false,0,0,p,s,t,0,0,w,hs,hp,hn,hw⟩

/-- Both limiting assertions use the same coefficients, labels, endpoint
sector and law for each chain, with one common exceptional set. -/
def Together {φ : ℝ} (G : Frames false t a g) (P : Frames true t φ 0)
    (d : Schedule Route.Interval) (z : ℝ) (x : Point) (Y : ∀ c : Model, c.strip → ℂ)
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) : Prop :=
  let J := physicalRate t d (Route.field z)
  let F := G.table.openSystem d Route.first (Ends.mk t a g)
  let H := P.table.periodicSystem d Route.first t φ
  F.Results J x ∧ H.Results J x ∧
    ∀ (w : ℂ) (hw : w.re ≠ 0) (hy : |w.im-Real.pi| < Real.pi/(s:ℝ)),
      w.re = x.1 → (w.im : AddCircle (2*Real.pi)) = x.2 →
      let c := observation p s t hs hp hn w hw
      Both F H x (Y c ⟨hps,hy⟩)

def target (b z : ℝ) (c : Model) (hs : c.strip) : ℂ :=
  c.terminalMean b z (c.jSite-hs.meanOpp b z)

theorem together_of_data {φ : ℝ} (G : Frames false t a g) (P : Frames true t φ 0)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hm : Tendsto (fun L => ((d.m Route.last L).val:ℝ)/L) atTop (𝓝 ν))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hG : ∀ L (k : Fin (L+1)), Selection.Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k))
    (hP : ∀ L (k : Fin (L+1)), Selection.Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k))
    (hD : HasDerivAt (pressure (d.coupling Route.last) (Real.cos t)) (ν-1/2) z)
    (hU : uniformBulk (d.coupling Route.last) z (Real.cos t))
    (hR : ∀ᵐ x ∂μ.prod η,
        let J := physicalRate t d (Route.field z)
        (G.table.openSystem d Route.first (Ends.mk t a g)).Results J x ∧
        (P.table.periodicSystem d Route.first t φ).Results J x) :
    ∀ᵐ x ∂μ.prod η, Together G P d z x (target (d.coupling Route.last) z) p s hs hp hps hn := by
  have hQ := G.table.open_regular (μ:=μ) (ν:=η) d Route.first G.opens
  have hQ' := P.table.periodic_regular (μ:=μ) (ν:=η) d Route.first P.twisted
  filter_upwards [hR,hQ,hQ'] with x h hq hq'
  refine ⟨h.1,h.2,?_⟩
  intro w hw hy hx he
  let c := observation p s t hs hp hn w hw
  have hstrip : c.strip := ⟨hps,hy⟩
  constructor
  · apply Frames.node_at (c:=c) G hr hG hstrip hν hν' hm hD hU hx he
    intro j
    have hv := hq Route.last j 0 0
    simp only [Segment.Plane.initial,Nat.cast_zero,zero_mul,sub_zero] at hv
    exact hv
  apply Frames.node_at (c:=c) P hr hP hstrip hν hν' hm hD hU hx he
  intro j
  have hv := hq' Route.last j 0 0
  simp only [Segment.Plane.initial,Nat.cast_zero,zero_mul,sub_zero] at hv
  exact hv

theorem actual_together (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht : 0 ≤ t)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (p s : ℕ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi) (hps : p.Coprime s)
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k p s t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k p s t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      ∀ᵐ x ∂μ.prod η, Together G P d z x (target b z) p s hs hp hps hn := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,hR⟩ :=
    actual (μ:=μ) (η:=η) hr hn ht hν hν' b a g φ hm p s hs hc
  refine ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,?_⟩
  subst m b
  have hU := bulk_cited hc (d.coupling Route.last) z (Real.cos t)
  exact together_of_data G P hr hn hν hν' hm p s hs hp hps hG hP hD hU hR

#print axioms together_of_data
#print axioms cylinder_lift
#print axioms Frames.node_at
#print axioms actual_together
end XXZ.StringsIX.Resonance.Opp.General
end
