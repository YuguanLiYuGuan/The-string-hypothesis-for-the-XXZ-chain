import StringsIX.OpSegCycle
import StringsIX.OpSegCoordinates

/-! A family of finite samples along the parameter path.
The rates of h, translation of samples and period signs are
verified separately for both boundary conditions. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs.Inversion.Reorder.Fusion MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1300000

structure Family (T : Type) (ι : ℕ → Type) [∀ L, Fintype (ι L)] where
  start : T
  w : T → Prob.Weights ι
  e : Ends
  m : ℕ → ℕ
  ge : ∀ L, L ≤ m L
  h : ℕ → ℂ → ℕ → ℂ
  q : T → Sigma ι → ℂ → ℕ → ℂ
  mq : ∀ t y j, Measurable fun z => q t y (spectral z) j
  mh : ∀ L j, Measurable fun z => h L (spectral z) j
  edge : ∀ (t : T) (z : Point), z.1 ≠ 0 → ∀ b k,
    Rate (Prob.large (w t)) (fun y => (m y.1:ℝ))
      (fun y => h y.1 (initial e.α z b) k) (shifted (H e.α z) b k)
  translate : ∀ (t : T) (z : Point), z.1 ≠ 0 → ∀ b r D y,
    Translation (q t y (initial e.α z b)) (h y.1 (initial e.α z b))
      (q t y (spectral (rotate e.α r z))) (h y.1 (spectral (rotate e.α r z))) (b+r) D
  period : ∀ (t : T) (y : Sigma ι) (v : ℂ) (n k : ℕ), (n:ℝ)*e.α = k*Real.pi →
    ∃ ω : ℂ, ω^2 = 1 ∧ ∀ j : ℕ, q t y v (j+n) = ω * q t y v j

namespace Family
variable {T : Type} [TopologicalSpace T] {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  (f : Family T ι)

def Q (t : T) (y : Sigma ι) (z : Point) := f.q t y (spectral z)
def U (y : Sigma ι) (z : Point) := f.h y.1 (spectral z)
def scale (y : Sigma ι) : ℝ := f.m y.1

omit [TopologicalSpace T] in
theorem length (y : Sigma ι) : (y.1:ℝ) ≤ f.scale y :=
  Nat.cast_le.mpr (f.ge _)

def data (z : Point) (hz : z.1 ≠ 0) (b : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    Data T (Sigma ι) where
  start := f.start
  law t := Prob.large (f.w t)
  proper _ := inferInstance
  q t y := f.q t y (initial f.e.α z b)
  h _ y := f.h y.1 (initial f.e.α z b)
  s _ := f.scale
  scale t := tendsto_atTop_mono f.length
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (Prob.length (f.w t)))
  H := shifted (H f.e.α z) b
  edge t := f.edge t z hz b
  γ := γ
  pos := hγ

def Estimates (t : T) (D b j : ℕ) (I : ℝ) (d : Data T (Sigma ι)) : Prop :=
  ∀ i k : ℕ, k ≤ j → Strict d.H i k →
    ∃ e : d.Pair i k, i = b → k = b+D → e.a t - d.H b = I

def Along (t : T) (D : ℕ) (I : Point → ℝ) (z : Point) : Prop :=
  ∀ (hz : z.1 ≠ 0) (b j : ℕ), 0 < b → b+D < j →
    Strict (shifted (H f.e.α z) b) 0 j →
      ∃ (γ : ℝ) (hγ : 0 < γ), Estimates t D b j (I z) (f.data z hz b γ hγ)

def Around (t : T) (n D : ℕ) (I : Point → ℝ) (z : Point) : Prop :=
  ∀ (hz : z.1 ≠ 0) (b : ℕ), b < n → b+D ≤ n →
    Strict (shifted (H f.e.α z) b) 0 n →
    ∃ (γ : ℝ) (hγ : 0 < γ), let d := f.data z hz b γ hγ
    Estimates t D b n (I z) d ∧
      ∀ᶠ y in d.law t,
        ‖C (d.q t y) (d.h t y) 0 n / d.h t y 0‖ +
        ‖C (d.q t y) (d.h t y) 0 n / d.h t y n‖ ≤ 28*Real.exp (-γ*d.s t y)

theorem paths {t : T} {D : ℕ} {I : Point → ℝ} {z : Point} (hz : z.1 ≠ 0)
    (h : f.Along t D I z) : Paths f.e.α D (f.w t) (f.Q t) f.U f.scale I t z := by
  intro b j hb hj ho
  obtain ⟨γ,hγ,he⟩ := h hz b j hb hj ho
  exact ⟨f.data z hz b γ hγ,rfl,rfl,rfl,he,
    Eventually.of_forall fun y r _ => f.translate t z hz b r D y⟩

theorem cycle {t : T} {n k D : ℕ} {I : Point → ℝ} {z : Point} (hz : z.1 ≠ 0)
    (h : f.Around t n D I z) (hn : (n:ℝ)*f.e.α = k*Real.pi) :
    Cycle f.e.α n D (f.w t) (f.Q t) f.U f.scale I t z := by
  intro b hb hD ho
  obtain ⟨γ,hγ,he,hc⟩ := h hz b hb hD ho
  let d := f.data z hz b γ hγ
  refine ⟨d,rfl,rfl,rfl,he,Eventually.of_forall fun y => ?_,?_⟩
  · have h0 : rotate f.e.α 0 z = z := by
      change (z.1,z.2 + (0:ℕ) • ((2*f.e.α:ℝ) : AddCircle (2*Real.pi))) = z
      simp
    have ht := f.translate t z hz b 0 D y
    rw [h0] at ht
    exact ht
  filter_upwards [hc] with y hy
  obtain ⟨ω,hw,hq⟩ := f.period t y (initial f.e.α z b) n k hn
  have h0 := hq 0
  have h1 := hq 1
  rw [zero_add] at h0
  rw [Nat.one_add] at h1
  exact ⟨ω,hw,h0,h1,hy⟩

#print axioms XXZ.StringsIX.Segment.Plane.Family.paths
#print axioms XXZ.StringsIX.Segment.Plane.Family.cycle
end Family
end XXZ.StringsIX.Segment.Plane
end
