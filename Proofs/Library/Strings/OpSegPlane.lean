import StringsIX.OpSegAngles
import StringsIX.OpSegHeight
import StringsIX.OpSegOrbit

/-! For the easy-plane model the starting point has coordinates
(x,θ), with θ modulo 2π. The exceptional sets of starting angles
are independent of the choice of compact x interval. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open Real Filter MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 1100000
local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩

abbrev Point := ℝ × AddCircle (2*π)

def rotate (a : ℝ) (k : ℕ) : Point ≃ᵐ Point :=
  MeasurableEquiv.prodCongr (.refl _) (.addRight (k • ((2*a:ℝ) : AddCircle (2*π))))

def H (a : ℝ) (z : Point) (k : ℤ) :=
  edgeHeight z.1 (z.2+k • ((2*a:ℝ) : AddCircle (2*π)))

theorem H_rotate (a : ℝ) (z : Point) (b r k : ℕ) :
    shifted (H a z) b (b+r+k) = H a (rotate a r z) k := by
  rw [shifted,show ((b+r+k:ℕ):ℤ)-b = (r:ℤ)+k by omega]
  unfold H
  rw [add_smul,natCast_zsmul,natCast_zsmul,← add_assoc]
  rfl

theorem strict_rotate (a : ℝ) (z : Point) (b r D : ℕ)
    (h : Strict (fun k : ℕ => H a (rotate a r z) k) 0 D) :
    Strict (shifted (H a z) b) (b+r) (b+r+D) := by
  refine ⟨by have := h.1; omega,?_⟩
  intro k hk hk'
  have he := h.2 (k-(b+r)) (by omega) (by omega)
  dsimp only at he
  rw [← H_rotate a z b r (k-(b+r)),← H_rotate a z b r D,
    show H a (rotate a r z) ((0:ℕ):ℤ) = shifted (H a z) b (b+r) from (H_rotate a z b r 0).symm,
    show b+r+(k-(b+r))=k by omega] at he
  exact he

variable (μ : Measure ℝ) (ν : Measure (AddCircle (2*π)))
  [ν.IsAddHaarMeasure]

theorem preserves [IsProbabilityMeasure μ] (a : ℝ) (k : ℕ) : MeasurePreserving (rotate a k) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right ν (k • ((2*a:ℝ) : AddCircle (2*π))))

variable [NullSingletonClass μ]

theorem geometry {a : ℝ} (ha : Irrational (a/π)) :
    ∀ᵐ z ∂μ.prod ν, Function.Injective (H a z) ∧
      ∀ n : ℕ, ∃ b j : ℕ, 0 < b ∧ b+n < j ∧ Strict (shifted (H a z) b) 0 j := by
  have hi : Irrational ((2*a)/(2*π)) := by
    rw [mul_div_mul_left _ _ (two_ne_zero (α:=ℝ))]
    exact ha
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  have hu := (quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (ae_distinct_angles ν hi)
  filter_upwards [hn,hu] with z hz hu
  obtain ⟨h₁,h₂⟩ := hu
  let g (k : ℤ) := ‖z.2+k • ((2*a:ℝ) : AddCircle (2*π))‖
  have hm {i j : ℤ} (h : g i < g j) : H a z i < H a z j := edgeHeight_mono hz h
  constructor
  · intro i j he
    rcases lt_trichotomy (g i) (g j) with h | h | h
    · exact ((hm h).ne he).elim
    · exact h₁ h
    exact ((hm h).ne he.symm).elim
  intro n
  obtain ⟨b,j,hb,hj,hs⟩ := irrational_edges (θ:=z.2) hi continuous_norm h₂ n
  refine ⟨b,j,hb,hj,hs.1,?_⟩
  intro k h1 h2
  exact ⟨hm (hs.2 k h1 h2).1,hm (hs.2 k h1 h2).2⟩

#print axioms XXZ.StringsIX.Segment.Plane.strict_rotate
#print axioms XXZ.StringsIX.Segment.Plane.preserves
#print axioms XXZ.StringsIX.Segment.Plane.geometry
end XXZ.StringsIX.Segment.Plane
end
