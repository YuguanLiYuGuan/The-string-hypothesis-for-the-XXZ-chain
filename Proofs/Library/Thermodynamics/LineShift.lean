import XXZ.PhaseFourLineCoreGain
import XXZ.PhaseFourLinePoint
import XXZ.PhaseFourLineOrder
/-! Step 70 §6. Uniform separation of the limiting logarithmic heights. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology NNReal
namespace XXZ.Step70.Angular
open Angles Fusion Harmonic
attribute [local instance] Harmonic.period
set_option maxHeartbeats 650000


def low (μ : Measure Cylinder) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :=
  U μ x (θ+i • turn a-half a)
def high (μ : Measure Cylinder) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :=
  U μ x (θ+i • turn a+half a)

-- Parameterizing this hypothesis by the limiting measure allows the
-- finite proof to be changed without touching any comparison lemma.
def Shifts (μ : Measure Cylinder) (a : ℝ) :=
  ∀ θ, Function.Injective (score a θ) → ∀ x, x ≠ 0 →
    Fits (score a θ) (field x a θ) (low μ x a θ) (high μ x a θ)

lemma score_shift (a : ℝ) (θ : CircleAngle) (i k : ℤ) :
    score a (θ+k • turn a) (i-k) = score a θ i := by
  rw [score,score,sub_smul]
  congr 1; abel

lemma field_shift (x a : ℝ) (θ : CircleAngle) (i k : ℤ) :
    field x a (θ+k • turn a) (i-k) = field x a θ i := by
  rw [field,field,score_shift]

lemma bias_sub (i j k : ℤ) : bias (i-k) (j-k)=bias i j := by
  rw [bias,bias]
  push_cast
  ring

lemma main_shift (x a : ℝ) (θ : CircleAngle) (i j k : ℤ) :
    mainA (field x a (θ+k • turn a)) (i-k) (j-k) = mainA (field x a θ) i j := by
  simp only [mainA,bias_sub,field_shift]

lemma allowed_sub {a : ℝ} {θ : CircleAngle} {i j : ℤ} (k : ℤ) (h : Allowed (score a θ) i j) :
    Allowed (score a (θ+k • turn a)) (i-k) (j-k) := by
  refine ⟨sub_lt_sub_right h.1 _,fun b hb hb' => ?_⟩
  have le : score a (θ+k • turn a) b = score a θ (b+k) := by
    simpa only [add_sub_cancel_right] using score_shift a θ (b+k) k
  rw [score_shift,score_shift,le]
  exact h.2 (b+k) (by omega) (by omega)

lemma shift_piece {a x : ℝ} (hx : x ≠ 0) (θ : CircleAngle) (i k j : ℤ) :
    piece a (i-k) (j-k) x (θ+k • turn a) =
      mainA (field x a θ) i j - field x a θ i -
      (mainA (field x a θ) i k - field x a θ i) -
      (mainA (field x a θ) k j - field x a θ k) := by
  have he (t : CircleAngle) (p q : ℤ) : piece a p q x t =
      mainA (field x a t) p q-field x a t p -
      (mainA (field x a t) p 0-field x a t p) -
      (mainA (field x a t) 0 q-field x a t 0) := by
    have hh := remainder_field x a t 0 hx
    rw [zero_smul,add_zero] at hh
    rw [piece,combo,remainder_field _ _ _ _ hx,remainder_field _ _ _ _ hx,hh]
    unfold mainA; ring
  rw [he,←sub_self k,main_shift,main_shift,main_shift,field_shift,field_shift]

lemma low_succ (μ : Measure Cylinder) (x a : ℝ) (θ : CircleAngle) (i : ℤ) :
    low μ x a θ (i+1) = high μ x a θ i := by
  have ha : turn a = half a + half a := by
    rw [turn,half,←AddCircle.coe_add,show 2*π*a=π*a+π*a by ring]
  rw [low, high,add_smul,one_smul,ha]
  congr 1; abel

variable {a x : ℝ} {θ : CircleAngle} {i j : ℤ} {c : ℝ≥0}
  {s : Samples} {ν : FiniteMeasure Cylinder}

private lemma on_pair {i j : ℤ} (hs : s.obeys a) (hu : Tendsto s.u atTop (𝓝 a))
    (hr : Tendsto s.roots atTop (𝓝 ν)) (hh : shadow (ν:Measure Cylinder) c)
    (hi : Function.Injective (score a θ)) (hx : x ≠ 0) (h : Allowed (score a θ) i j) :
    low (ν:Measure Cylinder) x a θ j - high (ν:Measure Cylinder) x a θ i =
       mainA (field x a θ) i j - field x a θ i := by
  have hij := h.1
  by_cases hj : j=i+1
  · subst j
    have he : bias i (i+1)=1/2 := by
      rw [bias,Int.cast_add,Int.cast_one,add_sub_cancel_left]; norm_num
    rw [low_succ,mainA,he];ring
  obtain ⟨k,hk⟩ := exists_pivot hi (show i+1 < j by omega)
  obtain ⟨hl,hk'⟩ := hk.children h
  have ht : segment a (θ+k • turn a) (i-k) (j-k) :=
    ⟨by simpa only [sub_self] using allowed_sub k hl,
      by simpa only [sub_self] using allowed_sub k hk',allowed_sub k h⟩
  have he := radial_shift (θ+k • turn a) ν hx hs hu hr hh ht
  rw [shift_piece hx] at he
  have hr₁ := on_pair hs hu hr hh hi hx hl
  have hr₂ := on_pair hs hu hr hh hi hx hk'
  change high (ν:Measure Cylinder) x a θ k-low (ν:Measure Cylinder) x a θ k=_ at he
  linarith only [hr₁,hr₂,he]
termination_by (j-i).toNat
decreasing_by all_goals have ha := hk.1; have hb := hk.2.1; omega

theorem sample_shifts (hs : s.obeys a) (hu : Tendsto s.u atTop (𝓝 a))
    (hr : Tendsto s.roots atTop (𝓝 ν)) (hh : shadow (ν:Measure Cylinder) c) :
    Shifts (ν:Measure Cylinder) a := by
  intro θ hi x hx i j h
  exact on_pair hs hu hr hh hi hx h

end XXZ.Step70.Angular
end

