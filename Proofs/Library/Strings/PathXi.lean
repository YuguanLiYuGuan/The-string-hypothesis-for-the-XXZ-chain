import StringsIX.PathModels
import StringsIX.OpSegPeriod
import StringsIX.OpSegLaw

/-! Direct application of Lemma 5.1. Equal heights occur only at
periodic repetitions almost everywhere. Two equal interior heights
in a strict segment would therefore repeat its left endpoint at an
interior index. This argument works at rational and irrational
angles without a case split. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open Filter MeasureTheory MeasureTheory.Measure
set_option maxHeartbeats 490000

theorem interior_distinct {F : ℤ → ℝ} {s : ℤ}
    (he : ∀ i j : ℤ, F i = F j ↔ s ∣ i-j)
    {b i j : ℕ} (hs : Strict (shifted F b) i j) :
    Set.InjOn (shifted F b) (Set.Ioo i j) := by
  have hn (r t : ℕ) (hr : i < r) (ht : t < j) (hrt : r < t)
      (h : shifted F b r = shifted F b t) : False := by
    have hd : s ∣ ((t:ℤ)-b)-((r:ℤ)-b) := (he _ _).mp h.symm
    have hh : shifted F b (i+(t-r)) = shifted F b i := by
      apply (he _ _).mpr
      rw [show ((i+(t-r):ℕ):ℤ)-b-((i:ℤ)-b) = ((t:ℤ)-b)-((r:ℤ)-b) by omega]
      exact hd
    exact (hs.2 (i+(t-r)) (by omega) (by omega)).1.ne hh
  intro r hr t ht h
  exact le_antisymm (le_of_not_gt fun htr => hn t r ht.1 hr.2 htr h.symm)
    (le_of_not_gt fun hrt => hn r t hr.1 ht.2 hrt h)

namespace Family
variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
  {ι : ℕ → Type} [∀ L, Fintype (ι L)] (f : Family T ι)

/-- At every fixed split the exponent is common to the whole path.
The large-probability event itself may depend on the parameter. -/
def Xi (z : Point) : Prop :=
  ∀ b i k j : ℕ, Strict (shifted (H f.e.α z) b) i j → i < k → k < j →
    (∀ r, i < r → r < j → shifted (H f.e.α z) b r ≤ shifted (H f.e.α z) b k) →
    ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (f.w t),
      let q := f.q t y (initial f.e.α z b)
      let h := f.h y.1 (initial f.e.α z b)
      ‖xi q h i k j‖ + ‖aL q h i k j‖ + ‖aR q h i k j‖ ≤ 42 * Real.exp (-γ*f.scale y)

variable {f} {z : Point} {t : T} {D : ℕ} {I : Point → ℝ}

theorem Forward.xi (hf : f.Forward t D I z)
    (hz : z.1 ≠ 0) (hp : f.InversionAt z)
    {s : ℤ} (he : ∀ i j : ℤ, H f.e.α z i = H f.e.α z j ↔ s ∣ i-j) :
    f.Xi z := by
  intro b i k j hs hl hr hm
  obtain ⟨γ,hγ,_,h⟩ := f.combine hz hp hf b j one_pos
  let d := f.data z hz b γ hγ
  have c : Data.Comparisons d i j := by
    refine ⟨hs,interior_distinct he hs,?_⟩
    intro a a' _ hb hh
    obtain ⟨e,_⟩ := h a a' hb hh
    exact ⟨e⟩
  obtain ⟨hL,hR⟩ := c.children_strict le_rfl le_rfl hs hl hr hm
  obtain ⟨l⟩ := c.pairs i k le_rfl hr.le hL
  obtain ⟨r⟩ := c.pairs k j hl.le le_rfl hR
  obtain ⟨e⟩ := c.pairs i j le_rfl le_rfl hs
  exact ⟨γ,hγ,fun u => Data.decay l r e (c.trees le_rfl hr.le hL l)
    (c.trees hl.le le_rfl hR r) u⟩

variable {μ : Measure ℝ} [NullSingletonClass μ]
  {ν : Measure (AddCircle (2*Real.pi))} [ν.IsAddHaarMeasure]

theorem Strips.xi (hs : f.Strips) (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z)
    (hf : ∀ᵐ z ∂μ.prod ν, f.Forward t D I z) :
    ∀ᵐ z ∂μ.prod ν, f.Xi z := by
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hn,hs.all hq,hf,periodic_heights μ ν f.e.α] with z hz hp hr he
  exact hr.xi hz hp.1 he

#print axioms XXZ.StringsIX.Segment.Plane.interior_distinct
#print axioms XXZ.StringsIX.Segment.Plane.Family.Forward.xi
#print axioms XXZ.StringsIX.Segment.Plane.Family.Strips.xi
end Family
end XXZ.StringsIX.Segment.Plane
end
