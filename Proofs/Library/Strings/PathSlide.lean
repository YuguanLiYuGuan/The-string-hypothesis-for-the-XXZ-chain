import StringsIX.PathTransport
import StringsIX.OpSegTranslate

/-! A single forward limit at the physical starting edge gives all
subsegment limits, including those strictly to its left. Integer
rotations preserve the angular law. This allows the exceptional set
to depend on the segment length but not on a path parameter. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion Complex MeasureTheory MeasureTheory.Measure Filter
set_option maxHeartbeats 520000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

def slide (a : ℝ) (n : ℤ) : Point ≃ᵐ Point :=
  MeasurableEquiv.prodCongr (.refl _) (.addRight (n • ((2*a:ℝ) : AddCircle (2*Real.pi))))

theorem slide_zero (a : ℝ) (z : Point) : slide a 0 z = z := by
  change (z.1,z.2+(0:ℤ) • ((2*a:ℝ) : AddCircle (2*Real.pi))) = z
  rw [zero_smul,add_zero]

theorem slide_height (a : ℝ) (z : Point) (b i k : ℕ) :
    shifted (H a z) b (i+k) = H a (slide a ((i:ℤ)-b) z) k := by
  rw [shifted,show ((i+k:ℕ):ℤ)-b = (i:ℤ)-b+k by omega]
  unfold H
  rw [add_smul,← add_assoc]
  rfl

theorem slide_strict {a : ℝ} {z : Point} {b i D : ℕ}
    (h : Strict (shifted (H a z) b) i (i+D)) :
    test a D (slide a ((i:ℤ)-b) z) := by
  refine ⟨by have := h.1; omega,?_⟩
  intro k hk hk'
  dsimp only
  rw [← slide_height a z b i k,← slide_height a z b i 0,← slide_height a z b i D]
  exact h.2 (i+k) (by omega) (by omega)

theorem slide_initial (e : Ends) (z : Point) (b i : ℕ) :
    ∃ k : ℤ, e.u (initial e.α z b) i =
      spectral (slide e.α ((i:ℤ)-b) z) + k*(Real.pi:ℂ)*I := by
  let v := e.u (initial e.α z b) i
  let w := spectral (slide e.α ((i:ℤ)-b) z)
  have hr : 2*v.re = 2*w.re := by
    unfold v w
    rw [e.u_re,initial_re,spectral_re]
    rfl
  have hi : ((2*v.im : ℝ) : AddCircle (2*Real.pi)) =
      ((2*w.im : ℝ) : AddCircle (2*Real.pi)) := by
    unfold v w
    rw [spectral_im,u_initial,show 2*(spectral z + ((i:ℂ)-b)*(I*e.α)).im =
        2*(spectral z).im + ((i:ℤ)-b) • (2*e.α) by simp [mul_im,zsmul_eq_mul]; ring,
      AddCircle.coe_add,spectral_im,AddCircle.coe_zsmul]
    rfl
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p:=2*Real.pi) (x:=2*v.im-2*w.im)).mp
    (by rw [AddCircle.coe_sub,hi,sub_self])
  rw [zsmul_eq_mul] at hk
  refine ⟨k,?_⟩
  change v = w + k*(Real.pi:ℂ)*I
  apply Complex.ext <;> simp [mul_im,mul_re] <;> linarith

namespace Family

variable {T : Type} [TopologicalSpace T] {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  (f : Family T ι) {J : ℕ → T → Point → ℝ}

/-- A forward limit only at the sampled spectral parameter. No shifted
segments, second endpoint limit, or inversion estimate is assumed. -/
def Single (J : ℕ → T → Point → ℝ) (z : Point) : Prop :=
  (∀ t, J 1 t z = 0) ∧ ∀ D : ℕ, 2 ≤ D → test f.e.α D z →
    Continuous (fun u => J D u z) ∧
    J D f.start z = weight D * (H f.e.α z D - H f.e.α z 0) ∧
    ∀ u, Rate (Prob.large (f.w u)) f.scale (fun y =>
        A (f.q u y (spectral z)) (f.h y.1 (spectral z)) 0 D /
          f.h y.1 (spectral z) 0) (J D u z)

variable {f}

theorem Shifts.forward (hs : f.Shifts) {z : Point} (hz : z.1 ≠ 0)
    (hj : ∀ n : ℤ, f.Single J (slide f.e.α n z)) (t : T) (D : ℕ) :
    f.Forward t D (J D t) z := by
  constructor
  · intro he
    rw [he]
    simpa only [slide_zero] using (hj 0).1 t
  intro b i j hij h
  obtain ⟨M,rfl⟩ : ∃ M, j = i+(M+2) := ⟨j-i-2,by omega⟩
  obtain ⟨hc,h0,hr⟩ := (hj ((i:ℤ)-b)).2 (M+2) (by omega) (slide_strict h)
  refine ⟨_,hc,?_,?_,?_⟩
  · rw [Nat.add_sub_cancel_left,slide_height,show shifted (H f.e.α z) b i =
        H f.e.α (slide f.e.α ((i:ℤ)-b) z) 0 from slide_height f.e.α z b i 0]
    exact h0
  · intro u
    obtain ⟨k,hk⟩ := slide_initial f.e z b i
    have he := fun y => (hs u y _ _ i M k (start_regular hz) hk).all.1
    unfold Rate at hr ⊢
    refine (hr u).congr' ?_
    filter_upwards with y
    rw [he y]
  · intro he hd
    have hD : D = M+2 := by omega
    subst i
    rw [sub_self,slide_zero,hD]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  {ν : Measure (AddCircle (2*Real.pi))} [ν.IsAddHaarMeasure]

theorem Shifts.ae_forward (hs : f.Shifts) (hj : ∀ᵐ z ∂μ.prod ν, f.Single J z) (t : T) (D : ℕ) :
    ∀ᵐ z ∂μ.prod ν, f.Forward t D (J D t) z := by
  have hh (n : ℤ) : MeasurePreserving (slide f.e.α n) (μ.prod ν) (μ.prod ν) :=
    (MeasurePreserving.id μ).prod
      (measurePreserving_add_right ν (n • ((2*f.e.α:ℝ) : AddCircle (2*Real.pi))))
  have ha : ∀ᵐ z ∂μ.prod ν, ∀ n : ℤ, f.Single J (slide f.e.α n z) :=
    ae_all_iff.mpr fun n => (hh n).quasiMeasurePreserving.ae hj
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hn,ha] with z hz h
  exact hs.forward hz h t D

#print axioms XXZ.StringsIX.Segment.Plane.slide_strict
#print axioms XXZ.StringsIX.Segment.Plane.slide_initial
#print axioms XXZ.StringsIX.Segment.Plane.Family.Shifts.forward
#print axioms XXZ.StringsIX.Segment.Plane.Family.Shifts.ae_forward
end Family
end XXZ.StringsIX.Segment.Plane
end
