import StringsIX.OpSegPlane
import StringsIX.OpSegTranslate
import StringsIX.OpSegDifference

/-! The path hypotheses for a strict outer segment need hold only
for almost every observation point. The path may vary with the
segment. Its final rates and samples refer to one fixed law. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1350000
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {T : Type} [TopologicalSpace T] {t : T}
  {w : Prob.Weights ι} {a : ℝ} {D : ℕ} {s : Sigma ι → ℝ} {I : Point → ℝ}
  {q h : Sigma ι → Point → ℕ → ℂ} {z : Point} {b j : ℕ}

def test (a : ℝ) (D : ℕ) (z : Point) : Prop :=
  Strict (fun k : ℕ => H a z k) 0 D

/-- On an enclosing segment, all strict subsegments have rates of
A and B with the inversion estimates along the path. The final
normalized A rate at the original segment is I. Translation allows
arbitrary nonzero common factors of q and h on each sample. -/
def Paths (a : ℝ) (D : ℕ) (w : Prob.Weights ι) (q h : Sigma ι → Point → ℕ → ℂ)
    (s : Sigma ι → ℝ) (I : Point → ℝ) (t : T) (z : Point) : Prop :=
  ∀ b j : ℕ, 0 < b → b+D < j → Strict (shifted (H a z) b) 0 j →
    ∃ d : Data T (Sigma ι), d.H = shifted (H a z) b ∧ d.law t = Prob.large w ∧ d.s t = s ∧
      (∀ i k : ℕ, k ≤ j → Strict d.H i k →
        ∃ e : d.Pair i k, i = b → k = b+D → e.a t - d.H b = I z) ∧
      ∀ᶠ y in d.law t, ∀ r : ℕ, b+r+D < j →
        Translation (d.q t y) (d.h t y) (q y (rotate a r z)) (h y (rotate a r z)) (b+r) D

theorem Paths.enclosed {N : ℕ} (p : Paths a D w q h s I t z)
    (hs : ∀ᶠ y in Prob.large w, (y.1:ℝ) ≤ s y)
    (hin : Function.Injective (H a z)) (hb : 0 < b) (hj : b+(N+D) < j)
    (ho : Strict (shifted (H a z) b) 0 j) :
    Enclosed w (exceptional (test a D) D q h) (rotate a) t N D z := by
  obtain ⟨d,hh,hw,hd,hp,ht⟩ := p b j hb (by omega) ho
  have hc : d.Comparisons 0 j := by
    refine ⟨hh.symm ▸ ho,?_,?_⟩
    · intro i _ k _ he
      rw [hh] at he
      have hi := hin he
      omega
    intro i k _ hk he
    exact ⟨(hp i k hk he).choose⟩
  refine ⟨d,0,j,b,hc,hw,by rwa [hw,hd],Nat.zero_le _,by omega,?_⟩
  filter_upwards [ht] with y hy r hr hE
  obtain ⟨hz,hw'⟩ := (hy r (by omega)).ratios
  rw [hh,hz,hw']
  exact ⟨strict_rotate a z b r D hE.1,hE.2⟩

theorem Paths.left_rate (p : Paths a D w q h s I t z)
    (hb : 0 < b) (hj : b+D < j) (ho : Strict (shifted (H a z) b) 0 j)
    (hz : test a D z) :
    Rate (Prob.large w) s (fun y => A (q y z) (h y z) 0 D / h y z 0) (I z) := by
  obtain ⟨d,hh,hw,hd,hp,ht⟩ := p b j hb hj ho
  have h0 : rotate a 0 z = z := by
    change (z.1,z.2 + (0:ℕ) • ((2*a:ℝ) : AddCircle (2*Real.pi))) = z
    simp
  have hu : Strict d.H b (b+D) := by
    rw [hh]
    exact strict_rotate a z b 0 D (by rw [h0]; exact hz)
  obtain ⟨e,he⟩ := hp b (b+D) hj.le hu
  have ha := e.left t
  have hh' := d.edge t b
  unfold Rate at *
  rw [← hw,← hd,← he rfl rfl]
  refine (ha.sub hh').congr' ?_
  filter_upwards [ht,e.regular t] with y hy he'
  have ht' := (hy 0 hj).all.1
  rw [h0,Nat.add_zero] at ht'
  obtain ⟨⟨hA,_⟩,hB,_⟩ := factors_ne he'
  rw [← ht',norm_div,Real.log_div (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB),sub_div]

#print axioms XXZ.StringsIX.Segment.Plane.Paths.enclosed
#print axioms XXZ.StringsIX.Segment.Plane.Paths.left_rate
end XXZ.StringsIX.Segment.Plane
end
