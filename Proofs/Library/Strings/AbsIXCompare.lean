import StringsIX.AbsIXBezout
import StringsIX.AbsIXProject
import StringsIX.AbsIXOrbit
import StringsIX.AbsIXDifference

/-! Bézout and nearest-integer rounding cover the entire rapidity plane by
countably many translates of the closed central strip. The countable family
of translates preserves the almost-everywhere quantifier. -/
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

theorem nearest_vertex (hs : 0 < s) (h : p.Coprime s)
    (hp : (s:ℝ)*t = p*Real.pi) (x : ℝ) :
    ∃ j < s, ∃ n : ℤ, |x - (j*(2*t)+n*(2*Real.pi))| ≤ Real.pi/s := by
  let δ := Real.pi / s
  have hd : 0 < δ := by unfold δ; positivity
  have hs' : (s:ℝ) ≠ 0 := by positivity
  have ht : (p:ℝ)*δ = t := by
    unfold δ
    rw [← mul_div_assoc,div_eq_iff hs',← hp,mul_comm]
  have hπ : (s:ℝ)*δ = Real.pi := mul_div_cancel₀ _ hs'
  let r := round (x/(2*δ))
  obtain ⟨j,hj,n,he⟩ := bezout_index hs h r
  have he' : (p:ℝ)*j+(s:ℝ)*n = r := by exact_mod_cast he
  have hu : (r:ℝ)*(2*δ) = j*(2*t) + n*(2*Real.pi) := by
    rw [← he']
    linear_combination 2*(j:ℝ)*ht + 2*(n:ℝ)*hπ
  refine ⟨j,hj,n,?_⟩
  have hh := mul_le_mul_of_nonneg_right (abs_sub_round (x/(2*δ)))
    (show 0 ≤ 2*δ by positivity)
  change |x/(2*δ)-r| * (2*δ) ≤ 1/2*(2*δ) at hh
  have hz : |x/(2*δ)-r| * (2*δ) = |x - (j*(2*t)+n*(2*Real.pi))| := by
    have hf : 0 < 2*δ := by positivity
    rw [show |x/(2*δ)-r| * (2*δ) = |(x/(2*δ)-r)*(2*δ)| by
        rw [abs_mul,abs_of_pos hf],sub_mul,div_mul_cancel₀ _ hf.ne',hu]
  rw [hz,show 1/2*(2*δ) = δ by ring] at hh
  exact hh

def move (t : ℝ) (j : ℕ) (n : ℤ) :=
  -(Frames.displacement t j + n*(2*Real.pi*I))

theorem cover (hs : c.strip) (v : ℂ) :
    ∃ j < c.s, ∃ n : ℤ, |(v + move c.t j n).im - Real.pi| ≤ Real.pi/c.s := by
  obtain ⟨j,hj,n,he⟩ := nearest_vertex c.hs hs.1 c.hp (v.im+c.t-Real.pi)
  have h : (v + move c.t j n).im - Real.pi =
      v.im+c.t-Real.pi - (j*(2*c.t) + n*(2*Real.pi)) := by
    simp [move,Frames.displacement]
    ring
  exact ⟨j,hj,n,by rwa [h]⟩

theorem return_exp (v : ℂ) (t : ℝ) (j : ℕ) (n : ℤ) :
    exp (v + move t j n + Frames.displacement t j) = exp v := by
  rw [show v + move t j n + Frames.displacement t j = v + (-n:ℤ)*(2*Real.pi*I) by
    rw [Int.cast_neg]; unfold move; ring,exp_add,exp_int_mul_two_pi_mul_I,mul_one]

theorem global_constant (hs : c.strip) {C : ℝ}
    (h : ∀ᵐ w : ℂ ∂volume, |w.im-Real.pi| ≤ Real.pi/c.s → ∀ j < c.s,
      V ρ (w+Frames.displacement c.t j) - V κ (w+Frames.displacement c.t j) = C) :
    ∀ᵐ w : ℂ ∂volume, V ρ w = V κ w + C := by
  let P := fun w : ℂ => |w.im-Real.pi| ≤ Real.pi/c.s → ∀ j < c.s,
      V ρ (w+Frames.displacement c.t j) - V κ (w+Frames.displacement c.t j) = C
  have hh : ∀ᵐ x : ℂ ∂volume, ∀ (j : ℕ) (n : ℤ), P (x + move c.t j n) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
      (measurePreserving_add_right volume (move c.t j n)).quasiMeasurePreserving.ae h
  filter_upwards [hh] with x hx
  obtain ⟨j,hj,n,he⟩ := cover hs x
  have h₁ := hx j n he j hj
  have h₂ : V ρ (x + move c.t j n + Frames.displacement c.t j) = V ρ x :=
    potential_shift ρ (return_exp x c.t j n)
  have h₃ : V κ (x + move c.t j n + Frames.displacement c.t j) = V κ x :=
    potential_shift κ (return_exp x c.t j n)
  rw [h₂,h₃] at h₁
  exact sub_eq_iff_eq_add'.mp h₁


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.nearest_vertex
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.cover
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.return_exp
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.global_constant
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! For almost every initial point all the difference equations and all
their translates hold at once. The common additive constant therefore
passes from one vertex to all vertices of the full rational period. -/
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

def sameTests (t : ℝ) (ρ κ : FiniteMeasure (OnePoint ℂ)) (x : Cylinder) :=
  ∀ D, Segment.Plane.test t D x →
    Family.gapAt ρ (Frames.displacement t) D x = Family.gapAt κ (Frames.displacement t) D x

theorem shifted_tests (hs : 0 < s)
    (h : ∀ᵐ x ∂General.horizontal.prod General.angular, sameTests t ρ κ x) :
    ∀ᵐ w : ℂ ∂volume, w ∈ central s → ∀ n : ℤ,
      sameTests t ρ κ (slide t n (cylindrical w)) := by
  have hh (n : ℤ) : MeasurePreserving (slide t n) (General.horizontal.prod General.angular)
      (General.horizontal.prod General.angular) :=
    (MeasurePreserving.id _).prod
      (measurePreserving_add_right _ (n • ((2*t:ℝ) : AddCircle (2*Real.pi))))
  have ha : ∀ᵐ x ∂General.horizontal.prod General.angular, ∀ n : ℤ,
      sameTests t ρ κ (slide t n x) := ae_all_iff.mpr fun n => (hh n).quasiMeasurePreserving.ae h
  exact lift_ae hs (same_area.ae_le ha)

theorem slide_exp (w : ℂ) (t : ℝ) (i j : ℕ) :
    exp (2*coord (slide t i (cylindrical w)) + Frames.displacement t j) =
      exp (w + Frames.displacement t (i+j)) := by
  let v := w + I*((i:ℂ)*(2*(t:ℂ)))
  have he : (v.im : AddCircle (2*Real.pi)) = (slide t i (cylindrical w)).2 := by
    change (v.im : AddCircle (2*Real.pi)) = (w.im : AddCircle (2*Real.pi)) +
      (i:ℤ) • ((2*t:ℝ) : AddCircle (2*Real.pi))
    rw [← AddCircle.coe_zsmul,← AddCircle.coe_add,zsmul_eq_mul,Int.cast_natCast]
    congr 1
    simp [v]
  have hr : v.re = (slide t i (cylindrical w)).1 := by
    change v.re = w.re
    simp [v]
  obtain ⟨n,hn⟩ := cylinder_lift (w:=v) (slide t i (cylindrical w)) hr he
  have hd : 2*(v/2+n*(Real.pi:ℂ)*I) + Frames.displacement t j =
      w + Frames.displacement t (i+j) + n*(2*Real.pi*I) := by
    unfold v Frames.displacement
    rw [Nat.cast_add]
    ring
  rw [hn,hd,exp_add,exp_int_mul_two_pi_mul_I,mul_one]

theorem slide_gap (ρ : FiniteMeasure (OnePoint ℂ)) (w : ℂ) (t : ℝ) (i j : ℕ) :
    Family.gapAt ρ (Frames.displacement t) j (slide t i (cylindrical w)) =
      V ρ (w+Frames.displacement t (i+j)) - V ρ (w+Frames.displacement t (i+1)) := by
  rw [Family.gapAt,potential_shift ρ (slide_exp w t i j),
    potential_shift ρ (slide_exp w t i 1)]
  rfl

theorem propagate (hs : c.strip) (hw : w ∈ central c.s)
    (ho : goodOrder c.t (cylindrical w))
    (ht : ∀ n : ℤ, sameTests c.t ρ κ (slide c.t n (cylindrical w))) (j : ℕ) (hj : j < c.s) :
    V ρ (w+Frames.displacement c.t j) - V κ (w+Frames.displacement c.t j) =
      V ρ (w-I*c.t) - V κ (w-I*c.t) := by
  let A k := V ρ (w+Frames.displacement c.t k) - V κ (w+Frames.displacement c.t k)
  rcases Nat.eq_zero_or_pos j with h|h
  · simp [h,Frames.displacement,sub_eq_add_neg]
  have he (i k : ℕ) (_ : k ≤ c.s)
      (hh : Segment.Strict (edgeValue c.t (cylindrical w)) i k) : A k = A (i+1) := by
    have hu := ht i (k-i) (strict_slide hh)
    rw [slide_gap,slide_gap,Nat.add_sub_of_le hh.1.le] at hu
    unfold A
    linarith only [hu]
  have hh := full_test c.hs hs.1 c.hp hw
  have ha : A j = A c.s := constant_segment (E:=edgeValue c.t (cylindrical w))
    (A:=A) hh (injective_strict hh ho) he j h hj.le
  have hz : exp (w+Frames.displacement c.t c.s) = exp (w-I*c.t) := by
    have hk := last_position w c.hp
    rw [exp_add,lift_exp,← exp_add] at hk
    exact hk
  exact ha.trans (congrArg₂ (· - ·) (potential_shift ρ hz) (potential_shift κ hz))

theorem closed_whole {s : ℕ} {P : ℂ → Prop}
    (h : ∀ᵐ w : ℂ ∂volume, w ∈ central s → P w) :
    ∀ᵐ w : ℂ ∂volume, |w.im-Real.pi| ≤ Real.pi/s → P w := by
  filter_upwards [h,re_ne 0,im_ne (Real.pi+Real.pi/s),im_ne (Real.pi-Real.pi/s)]
    with w hw hr hp hn he
  apply hw
  rw [abs_le] at he
  exact ⟨hr,abs_lt.mpr ⟨he.1.lt_of_ne (by intro h; apply hn; linarith),
    he.2.lt_of_ne (by intro h; apply hp; linarith)⟩⟩

theorem common_period {hs : c.strip} (h : Node hs b z ρ) (k : Node hs b z κ)
    (he : ∀ᵐ x ∂General.horizontal.prod General.angular, sameTests c.t ρ κ x) :
    ∃ C : ℝ, ∀ᵐ w : ℂ ∂volume, |w.im-Real.pi| ≤ Real.pi/c.s → ∀ j < c.s,
      V ρ (w+Frames.displacement c.t j) - V κ (w+Frames.displacement c.t j) = C := by
  obtain ⟨C,hC⟩ := across h k
  refine ⟨C,closed_whole ?_⟩
  filter_upwards [hC,shifted_tests c.hs he,periodic_good c.hs c.t] with w hh ht ho hw j hj
  exact (propagate hs hw (ho hw) (ht hw) j hj).trans (hh hw.2)


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.shifted_tests
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.slide_exp
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.slide_gap
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.propagate
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.closed_whole
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.common_period
end XXZ.StringsIX.Resonance.Opp.Absolute
end
