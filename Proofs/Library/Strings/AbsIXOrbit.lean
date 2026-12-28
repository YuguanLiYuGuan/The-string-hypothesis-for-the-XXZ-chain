import StringsIX.AbsIXTerminal
import StringsIX.AbsIXTest

/-! Two candidate limits have a single common difference on the whole
central strip. Here the weak derivatives of the actual potentials exist
on the entire plane, including across the imaginary axis. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

variable {κ : FiniteMeasure (OnePoint ℂ)}

theorem weak_subtract {v : ℂ} {A B g h : ℂ → ℝ}
    (ha : WeakDerivative v A g) (hb : WeakDerivative v B h) :
    WeakDerivative v (fun x => A x - B x) (fun x => g x - h x) := by
  refine ⟨ha.1.sub hb.1,ha.2.1.sub hb.2.1,?_⟩
  intro ψ hp hc
  have ht : Continuous (fun x => fderiv ℝ ψ x v) :=
    (hp.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi {f : ℂ → ℝ} (hf : LocallyIntegrable f) :
      Integrable (fun x => f x * fderiv ℝ ψ x v) :=
    hf.integrable_smul_right_of_hasCompactSupport ht (hc.fderiv_apply ℝ v)
  have hj {f : ℂ → ℝ} (hf : LocallyIntegrable f) :
      Integrable (fun x => f x * ψ x) :=
    hf.integrable_smul_right_of_hasCompactSupport hp.continuous hc
  simp_rw [sub_mul]
  rw [integral_sub (hi ha.1) (hi hb.1),integral_sub (hj ha.2.1) (hj hb.2.1),
    ha.2.2 ψ hp hc,hb.2.2 ψ hp hc]
  ring

theorem re_ne (a : ℝ) : ∀ᵐ x : ℂ ∂volume, x.re ≠ a := by
  have hp : ∀ᵐ w : ℝ × ℝ ∂volume, w.1 ≠ a :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume a)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

theorem im_ne (a : ℝ) : ∀ᵐ x : ℂ ∂volume, x.im ≠ a := by
  have hp : ∀ᵐ w : ℝ × ℝ ∂volume, w.2 ≠ a :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume a)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

def whole (s : ℕ) := {w : ℂ | |w.im-Real.pi| < Real.pi/s}

theorem whole_open (s : ℕ) : IsOpen (whole s) :=
  isOpen_lt (continuous_im.sub continuous_const).abs continuous_const

theorem whole_connected (s : ℕ) : IsPreconnected (whole s) := by
  have he : whole s =
      imCLM ⁻¹' Ioo (Real.pi-Real.pi/s) (Real.pi+Real.pi/s) := by
    ext v
    change |v.im-Real.pi| < Real.pi/s ↔ Real.pi-Real.pi/s < v.im ∧ v.im < Real.pi+Real.pi/s
    rw [abs_lt]
    constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  rw [he]
  exact ((convex_Ioo (𝕜:=ℝ) _ _).linear_preimage imCLM.toLinearMap).isPreconnected

theorem across {hs : c.strip} (h : Node hs b z ρ) (k : Node hs b z κ) :
    ∃ C : ℝ, ∀ᵐ w : ℂ ∂volume, w ∈ whole c.s →
      V ρ (w-I*c.t) - V κ (w-I*c.t) = C := by
  have hz : ∀ x ∈ whole c.s, Direction (fun _ => 0) 0 x := by
    intro x _ v
    simpa only [zero_mul,zero_re] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have hA := weak_subtract (lifted_weak c.t ρ 1) (lifted_weak c.t κ 1)
  have hB := weak_subtract (lifted_weak c.t ρ I) (lifted_weak c.t κ I)
  have he : ∀ᵐ x : ℂ ∂volume, x ∈ whole c.s →
      gradV ρ c.t 1 x - gradV κ c.t 1 x = (0:ℂ).re ∧
      gradV ρ c.t I x - gradV κ c.t I x = -(0:ℂ).im := by
    filter_upwards [terminal_derivatives h,terminal_derivatives k,re_ne 0] with x hx hy hr hm
    have hu : x ∈ central c.s := ⟨hr,hm⟩
    rw [(hx hu).1,(hx hu).2,(hy hu).1,(hy hu).2,sub_self,sub_self,zero_re,zero_im,neg_zero]
    exact ⟨rfl,rfl⟩
  simpa only [zero_add] using compare_on (B:=fun _ => 0) (D:=fun _ => 0)
    (whole_open c.s) (whole_connected c.s) continuousOn_const hz hA hB he


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.weak_subtract
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.re_ne
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.im_ne
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.whole_open
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.whole_connected
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.across
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! Subtract the strict-segment identities of two sources. On a segment
with pairwise distinct interior heights the resulting equalities identify
every internal vertex with the value at the right-hand vertex. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Segment

theorem constant_segment {E A : ℕ → ℝ} {s : ℕ}
    (h : Strict E 0 s) (hj : Set.InjOn E (Ioo 0 s))
    (he : ∀ i j, j ≤ s → Strict E i j → A j = A (i+1)) :
    ∀ k, 0 < k → k ≤ s → A k = A s := by
  have aux (d : ℕ) : ∀ i j, j-i ≤ d → j ≤ s → Strict E i j →
      ∀ k, i < k → k ≤ j → A k = A j := by
    induction d with
    | zero =>
      intro i j hd _ h
      exact ((Nat.sub_pos_of_lt h.1).not_ge hd).elim
    | succ d ih =>
      intro i j hd hs h
      have hij := h.1
      by_cases ht : i+1 = j
      · intro k hk hk'
        exact congrArg A (le_antisymm hk' (ht.ge.trans hk))
      obtain ⟨r,hr,hm⟩ := Finset.exists_max_image (Finset.Ioo i j) E
        ⟨i+1,Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i,lt_of_le_of_ne hij ht⟩⟩
      obtain ⟨hi,hr⟩ := Finset.mem_Ioo.mp hr
      have hh (k : ℕ) (hk : i < k) (hk' : k < j) (hne : k ≠ r) : E k < E r :=
        (hm k (Finset.mem_Ioo.mpr ⟨hk,hk'⟩)).lt_of_ne fun h =>
          hne (hj ⟨Nat.zero_lt_of_lt hk,hk'.trans_le hs⟩
            ⟨Nat.zero_lt_of_lt hi,hr.trans_le hs⟩ h)
      have hL : Strict E i r :=
        ⟨hi,fun k hk hk' => ⟨(h.2 k hk (hk'.trans hr)).1,hh k hk (hk'.trans hr) hk'.ne⟩⟩
      have hR : Strict E r j :=
        ⟨hr,fun k hk hk' => ⟨hh k (hi.trans hk) hk' hk.ne',(h.2 k (hi.trans hk) hk').2⟩⟩
      intro k hk hk'
      by_cases hl : k ≤ r
      · exact (ih i r (by omega) (hr.le.trans hs) hL k hk hl).trans
          ((he i r (hr.le.trans hs) hL).trans (he i j hs h).symm)
      exact ih r j (by omega) hs hR k (lt_of_not_ge hl) hk'
  exact aux s 0 s le_rfl le_rfl h

def edgeValue (t : ℝ) (x : Cylinder) (k : ℕ) := H t x k

def goodOrder (t : ℝ) (x : Cylinder) :=
  ∀ i j : ℤ, H t x i = H t x j ↔ (addOrderOf ((2*t:ℝ) : AddCircle (2*Real.pi)) : ℤ) ∣ i-j

theorem injective_strict {x : Cylinder} (h : Segment.Plane.test t s x) (hx : goodOrder t x) :
    Set.InjOn (edgeValue t x) (Ioo 0 s) := by
  have ne (i j : ℕ) (hij : i < j) (hj : j < s) (he : edgeValue t x i = edgeValue t x j) :
      False := by
    have hd := (hx j i).mp he.symm
    have ha : H t x (↑(j-i:ℕ)) = H t x (↑(0:ℕ)) := by
      apply (hx _ _).mpr
      rwa [Nat.cast_sub hij.le,Nat.cast_zero,sub_zero]
    exact (h.2 (j-i) (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans_lt hj)).1.ne ha
  intro i hi j hj he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (ne i j hij hj.2 he).elim
  · exact hij
  exact (ne j i hij hi.2 he.symm).elim

theorem strict_slide {x : Cylinder} {i j : ℕ} (h : Strict (edgeValue t x) i j) :
    Segment.Plane.test t (j-i) (slide t i x) := by
  have hh : Strict (Segment.shifted (H t x) 0) i (i+(j-i)) := by
    have hv : Segment.shifted (H t x) 0 = edgeValue t x := by
      funext r
      simp only [Segment.shifted,Nat.cast_zero,sub_zero,edgeValue]
    rwa [Nat.add_sub_of_le h.1.le,hv]
  simpa only [Nat.cast_zero,sub_zero] using slide_strict hh

theorem periodic_good (hs : 0 < s) (t : ℝ) :
    ∀ᵐ w : ℂ ∂volume, w ∈ central s → goodOrder t (cylindrical w) :=
  lift_ae hs (same_area.ae_le (periodic_heights General.horizontal General.angular t))


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.constant_segment
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.injective_strict
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.strict_slide
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.periodic_good
end XXZ.StringsIX.Resonance.Opp.Absolute
end
