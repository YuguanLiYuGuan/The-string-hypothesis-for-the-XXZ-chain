import XXZ.PhaseThreeTangentTipsEqual
import XXZ.PhaseThreePrimitiveSource

/-! Applying Step 26 §3 to the actual sheets. Compare the two columns
on precisely the subsequence chosen for the limiting signs. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison FusionPhysicalFrozenShift

def Sheet.separates (n : ℕ) : Prop :=
  ∀ {p t : ℕ → Line n} (s : Sheet p) (s' : Sheet t),
    s.O = s'.O → (∀ i, (p i).q = (t i).q) →
      RowDiff.Endpoints p t s.f s.b →
      (∀ i, FcWronskian.A n (p i).w ≠ FcWronskian.A n (t i).w) → False

private def Sheet.along {n : ℕ} {p : ℕ → Line n} (s : Sheet p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Sheet (fun i => p (φ i)) where
  f := s.f
  b := s.b
  germ := ⟨fun i => s.germ.roots (φ i), hφ.tendsto_atTop.eventually s.germ.representation,
    fun j => (s.germ.leading j).comp hφ.tendsto_atTop⟩
  small := s.small.comp hφ.tendsto_atTop
  nz := s.nz

theorem source_of_separates (n : ℕ) (h : Sheet.separates n) : Nonempty (Source n) := by
  obtain ⟨p,hp,⟨s⟩⟩ := actual_sheets n
  refine source_core (fun a => (s a).shape) (fun a => (s a).O)
    (fun a => (s a).B) (fun a => (s a).top) p (fun a => (s a).area)
    (fun a => ShapeData.parity (s a).data (s a).total) (fun _ _ => rfl)
    (fun a j hj => (s a).row j (ShapeData.occupied (s a).data (r := j.val) hj))
    (fun a j _ => ShapeData.constant (s a).data j.val)
    (fun a j hj => decide_eq_true (Nat.even_iff.mp (ShapeData.regular (s a).data hj)))
    (fun a => (s a).stop) hp ?_ ?_ ?_
  · intro a j hj
    let S := {z : ℂ | Tendsto (fun i => ((p i).line a).q ^ (-(H (s a).shape j:ℤ)) *
        Fused.value ((p i).line a) (j.val+1) z)
        atTop (𝓝 (z^(2*n-H (s a).shape j)*((s a).B j).eval z))}
    exact ⟨S,Set.infinite_iff_frequently_cofinite.mpr ((s a).low j hj).frequently,
      fun _ hz => hz⟩
  · intro a j hj
    apply Fused.high (s a).germ (s a).small (s a).nz
    intro k
    by_contra! hk
    have e := (s a).live.mpr ((height_iff (f := (s a).f) j.val).mpr ⟨k,by omega⟩)
    omega
  · intro φ r b hφ hr hb hs a c _ ho signs bits
    by_contra ne
    apply h ((s a).along hφ) ((s c).along hφ) ho
      (fun i => ((p (φ i)).q_eq a).trans ((p (φ i)).q_eq c).symm)
    · exact ((s a).along hφ).endpoints ((s c).along hφ) ho (hr a) (hr c)
        (hb a) (bits.symm ▸ hb c) (hs a) signs
    · exact fun i e => ne ((p (φ i)).baxter_injective e)

end XXZ.Step61.Fixed.Anchor
