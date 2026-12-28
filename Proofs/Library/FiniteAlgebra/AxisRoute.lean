import XXZ.PhaseThreeAxisIsolation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Exterior D.1–D.6, continuation24 R1.5. A meeting of two components
at the same q and joint character admits a switch, including between
different lifts of the logarithm. Assume every such return to a good
real label has that same label. Compact projection supplies a return
from any target, so the component indicators are unambiguous. -/
noncomputable section
open Polynomial Matrix Set Filter Metric
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed Step61.Fixed.Comparison Exterior

variable {n : ℕ} {q x : ℂ → ℂ} {R : ℝ} {a : ℂ} {Y W : Set ℂ}

theorem coordinate_inverse (h : AnalyticAt ℂ q a) (hd : deriv q a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q a) ∧ g (q a) = a ∧
      (∀ᶠ z in 𝓝 a, g (q z) = z) ∧ (∀ᶠ z in 𝓝 (q a), q (g z) = z) := by
  have l := h.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨_,h.analyticAt_localInverse hd,l.self_of_nhds,l,
    h.hasStrictDerivAt.eventually_right_inverse hd⟩

theorem parameter_ne (h : AnalyticAt ℂ q a) (hd : deriv q a ≠ 0) :
    Tendsto q (𝓝[≠] a) (𝓝[≠] q a) := by
  obtain ⟨g,_,hg,hl,_⟩ := coordinate_inverse h hd
  refine tendsto_nhdsWithin_iff.mpr ⟨h.continuousAt.continuousWithinAt,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hl,self_mem_nhdsWithin]
    with z hz nz e
  exact nz (hz.symm.trans ((congrArg g e).trans hg))

def angle (q : ℂ → ℂ) (z : ℂ) := q z + (q z)⁻¹

theorem chart_at {r : ℝ} (hr : 0 < r) (hrY : (r:ℂ) ∈ Y) (hc : IsCompact Y)
    (hp : IsPreconnected Y) (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1)
    {y : ℂ} (hy : Y ∈ 𝓝 y) (e : Complex.exp (-y) = q a)
    (h : AnalyticAt ℂ q a) (hd : deriv q a ≠ 0) :
    ∃ d : Chart q (angle q) a, d.Y = Y ∧ d.r = r := by
  have he : AnalyticAt ℂ Complex.exp (-y) := analyticAt_cexp
  have de : deriv Complex.exp (-y) ≠ 0 := by rw [Complex.deriv_exp];exact Complex.exp_ne_zero _
  obtain ⟨g,hg,gy,_,gr⟩ := coordinate_inverse he de
  rw [e] at hg gy gr
  let b (z : ℂ) := -g (q z)
  have hb : AnalyticAt ℂ b a := (hg.comp h).neg
  have ba : b a = y := by simp only [b,gy,neg_neg]
  have by' : b a ∈ Y := ba.symm ▸ mem_of_mem_nhds hy
  let η (z) : Y := if hz : b z ∈ Y then ⟨b z,hz⟩ else ⟨b a,by'⟩
  have eq : ∀ᶠ z in 𝓝 a, b z = (η z).val := by
    filter_upwards [hb.continuousAt.preimage_mem_nhds (ba.symm ▸ hy)] with z hz
    simp only [η,dite_eq_left (show b z ∈ Y from hz)]
  have cq : ∀ᶠ z in 𝓝 a, q z = Complex.exp (-(η z).val) ∧
      angle q z = 2*Complex.cosh (η z).val := by
    filter_upwards [eq,h.continuousAt.eventually gr] with z hz hq
    have e' : q z = Complex.exp (-(η z).val) := by simp only [←hz,b,neg_neg,hq]
    exact ⟨e',by rw [angle,e',Complex.two_cosh,←Complex.exp_neg,neg_neg,add_comm]⟩
  refine ⟨⟨Y,hc,hp,sm,r,hr,hrY,η,hb.congr eq,?_,cq⟩,rfl,rfl⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨(hb.congr eq).continuousAt.continuousWithinAt,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds cq,
    (parameter_ne h hd).eventually self_mem_nhdsWithin] with z hz ne eq'
  exact ne (hz.1.trans ((congrArg (fun t : ℂ => Complex.exp (-t)) eq').trans cq.self_of_nhds.1.symm))

theorem sequence_at_zero (A : Anchor.Readings n)
    (h : AnalyticAt ℂ q 0) (hd : deriv q 0 ≠ 0) (h0 : q 0 = 0) :
    ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝[≠] 0) ∧ ∀ᶠ k in atTop, q (u k) = (A.p k).q := by
  obtain ⟨g,hg,ge,_,gr⟩ := coordinate_inverse h hd
  rw [h0] at hg ge gr
  have ht := hg.continuousAt.tendsto.comp A.small
  rw [ge] at ht
  have ev := A.small.eventually gr
  refine ⟨fun k => g (A.p k).q,tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩,ev⟩
  filter_upwards [ev] with k hk e
  exact (A.p k).q_ne (hk.symm.trans ((congrArg q e).trans h0))

theorem initial_ratio (h : AnalyticAt ℂ q 0) (hd : deriv q 0 ≠ 0) (h0 : q 0 = 0) :
    Tendsto (fun z => z / q z) (𝓝[≠] 0) (𝓝 (deriv q 0)⁻¹) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp h.differentiableAt.hasDerivAt
  apply (ht.inv₀ hd).congr'
  filter_upwards with z
  simp [slope_def_field,h0]

/-- One real joint character in logarithm coordinates. -/
def reference {p : Frame n} (hp : (p.η:ℂ) ∈ Y) (i : Word n) : graph n Y :=
  ⟨(⟨_,hp⟩,frameCoord p i),(frame_joint p).2 i⟩

theorem reference_full {p : Frame n} (hp : (p.η:ℂ) ∈ Y)
    (u : graph n Y) (he : (proj u).val = p.η) : ∃ i, reference hp i = u := by
  let y : Y := ⟨_,hp⟩
  have sm := norm_exp_small (frame_pos p)
  obtain ⟨v,hv⟩ := complete_exists n y sm
  choose f eq using fun i => hv.cover (reference hp i) rfl sm
  have inj : Function.Injective f := fun i j e => (frame_joint p).1
    (congrArg (fun z : graph n Y => z.val.2) ((eq i).symm.trans
      ((congrArg v e).trans (eq j))))
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_fin]⟩).2
  obtain ⟨j,hj⟩ := hv.cover u (Subtype.ext he) sm
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i,(eq i).symm.trans hj⟩

/-- Transport on an arbitrary compact connected piece of the chosen
work domain W in the q-plane. -/
def Reach (W : Set ℂ) (p : Frame n) (i : Word n) (z : ℂ) (c : Coords n) : Prop :=
  ∃ Y : Set ℂ, IsCompact Y ∧ IsPreconnected Y ∧
    (∀ a ∈ Y, Complex.exp (-a) ∈ W ∧ ‖Complex.exp (-a)‖ < 1) ∧
    ∃ (hp : (p.η:ℂ) ∈ Y) (v : graph n Y), v ∈ connectedComponent (reference hp i) ∧
      Complex.exp (-(proj v).val) = z ∧ v.val.2 = c

theorem self_reach {p : Frame n} (h : p.q ∈ W) (i : Word n) :
    Reach W p i p.q (frameCoord p i) := by
  refine ⟨{(p.η:ℂ)},isCompact_singleton,isPreconnected_singleton,?_,mem_singleton _,
    reference (p:=p) (mem_singleton _) i,mem_connectedComponent,rfl,rfl⟩
  rintro _ (rfl : _ = _)
  exact ⟨h,norm_exp_small (frame_pos p)⟩

structure Route (n : ℕ) (R : ℝ) where
  A : Anchor.Readings n
  W : Set ℂ
  q : ℂ → ℂ
  zero : q 0 = 0
  regular : ∀ a ∈ closedBall (0:ℂ) R, AnalyticAt ℂ q a ∧ deriv q a ≠ 0
  bad : Finset (Word n)
  K : ℕ
  small : ∀ᶠ k in atTop, (A.p k).q ∈ W
  domain : ∀ a ∈ closedBall (0:ℂ) R, a ≠ 0 →
    ∃ (k : ℕ) (Y : Set ℂ) (y : ℂ), K ≤ k ∧ IsCompact Y ∧ IsPreconnected Y ∧
      (∀ z ∈ Y, Complex.exp (-z) ∈ W ∧ ‖Complex.exp (-z)‖ < 1) ∧
      ((A.p k).η:ℂ) ∈ Y ∧ Y ∈ 𝓝 y ∧ Complex.exp (-y) = q a
  returns : ∀ k ≥ K, ∀ l ≥ K, ∀ i ∉ bad, ∀ j z c,
    Reach W (A.p k) i z c → Reach W (A.p l) j z c → i = j

namespace Route
variable (r : Route n R)

def mark (z : ℂ) (i : Word n) (c : Coords n) : ℂ :=
  if ∃ k ≥ r.K, Reach r.W (r.A.p k) i (r.q z) c then 1 else 0

theorem single {k : ℕ} (hk : r.K ≤ k) (hc : IsCompact Y) (hp : IsPreconnected Y)
    (hw : ∀ z ∈ Y, Complex.exp (-z) ∈ r.W ∧ ‖Complex.exp (-z)‖ < 1)
    (hr : ((r.A.p k).η:ℂ) ∈ Y) {i : Word n} (hi : i ∉ r.bad) :
    Single (reference hr i) := by
  intro v he hv
  obtain ⟨j,rfl⟩ := reference_full hr v (congrArg Subtype.val he)
  have h : Reach r.W (r.A.p k) i (r.A.p k).q (frameCoord (r.A.p k) j) :=
    ⟨Y,hc,hp,hw,hr,reference hr j,hv,rfl,rfl⟩
  have eq := r.returns k hk k hk i hi j _ _ h (self_reach (hw _ hr).1 j)
  rw [eq]

theorem lift {a : ℂ} (ha : a ∈ closedBall (0:ℂ) R) (hn : a ≠ 0) :
    ∃ d : Chart r.q (angle r.q) a, ∀ i ∉ r.bad, Good d (fun z => r.mark z i) := by
  obtain ⟨k,Y,y,hk,hc,hp,hw,hr,hy,hq⟩ := r.domain a ha hn
  obtain ⟨d,hY,hd⟩ := chart_at (frame_pos (r.A.p k)) hr hc hp
    (fun z hz => (hw z hz).2) hy hq (r.regular a ha).1 (r.regular a ha).2
  subst Y
  refine ⟨d,fun i hi => ⟨reference hr i,congrArg (fun v : ℝ => (v:ℂ)) hd.symm,r.single hk hc hp hw hr hi,?_⟩⟩
  filter_upwards [d.coords] with z hz v hv
  have eq : Complex.exp (-(proj v).val) = r.q z := by rw [hv,hz.1]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨P,hP,hv'⟩ := hit d.compact d.conn d.sm v ⟨_,hr⟩
    obtain ⟨j,hj⟩ := reference_full hr (atChar hr hP) rfl
    have back : v ∈ connectedComponent (reference hr j) := by
      rw [hj,←connectedComponent_eq hv']
      exact mem_connectedComponent
    have hr' : Reach r.W (r.A.p k) j (r.q z) v.val.2 :=
      ⟨d.Y,hc,hp,hw,hr,v,back,eq,rfl⟩
    rw [r.returns l hl k hk i hi j _ _ h hr']
    exact back
  · exact fun h => ⟨k,hk,d.Y,hc,hp,hw,hr,v,h,eq,rfl⟩

theorem isolation (hR : 0 < R) :
    ∃ d : Isolation n (angle r.q) R, d.A = r.A ∧ d.q = r.q ∧ d.bad = r.bad := by
  obtain ⟨h,hd⟩ := r.regular 0 (mem_closedBall_self hR.le)
  obtain ⟨u,hu,he⟩ := sequence_at_zero r.A h hd r.zero
  have ht := parameter_ne h hd
  rw [r.zero] at ht
  refine ⟨⟨r.A,r.q,r.bad,r.mark,fun _ ha hn => r.lift ha hn,u,hu,he,?_,ht,
    _,initial_ratio h hd r.zero⟩,rfl,rfl,rfl⟩
  filter_upwards [he,r.small,eventually_ge_atTop r.K] with k hk hw hK i hi j
  rw [mark,hk]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨l,hl,h⟩
    exact r.returns l hl k hK i hi j _ _ h (self_reach hw j)
  · rintro rfl
    exact ⟨k,hK,self_reach hw i⟩

theorem scheme (hR : 0 < R) : ∃ e : Scheme n (angle r.q) R, e.bad = r.bad ∧
    ∀ a ∈ closedBall (0:ℂ) R, a ≠ 0 → ‖e.s a‖ ≤ 1 := by
  obtain ⟨d,_,_,hd⟩ := r.isolation hR
  obtain ⟨e,he,_,h⟩ := d.exists_scheme hR
  exact ⟨e,he.trans hd,h⟩

end Route
end XXZ.Arithmetic.Axis
end
