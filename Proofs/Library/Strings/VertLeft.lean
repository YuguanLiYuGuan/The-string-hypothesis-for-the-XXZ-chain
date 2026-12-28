import StringsIX.VertProduct
import StringsIX.VertSecond
import StringsIX.VertDivide
/-! Only the inversion estimate for the product is needed at the target. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {T : Type} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {μ : Measure ℝ} [NullSingletonClass μ] {ν : Measure (AddCircle (2*Real.pi))}

namespace Family
variable [TopologicalSpace T] {f : Family T ι}

open Complex Origin
variable {S R : Sigma ι → ℂ → ℕ → ℂ} {J : ℕ → T → Point → ℝ}

/-- A choice of strip and the centered, multiplied difference estimate
for the very same finite fused values. The imaginary part at zero
coupling is the bulk one-site insertion. -/
def Vertical (f : Family T ι) (S R : Sigma ι → ℂ → ℕ → ℂ)
    (J : ℕ → T → Point → ℝ) (z : Point) (M : ℕ) : Prop :=
  ∃ (w : ℂ) (n : ℤ) (b : Bool) (d : T → ℝ → ℂ),
    w.re ≠ 0 ∧ spectral z = w + n*(Real.pi:ℂ)*I ∧
    let D := M+2
    let y := Twisted.height M b f.e.α w
    let v := center w y
    let δ := (n:ℂ)*(Real.pi:ℂ)*I
    let F := fun r a => S r (a + δ) D
    let G := fun r a => R r (a + δ) D
    ContinuousOn (fun p : T × ℝ => (d p.1 p.2).im) (Set.univ ×ˢ Set.uIcc 0 y) ∧
    (∀ t ∈ Set.uIcc 0 y, (d f.start t).im = (insertion (M+1) f.e.η (vertical v t)).im) ∧
    (∀ u, J D u z = (H f.e.α z D - H f.e.α z 0)/2 +
      (∫ t in (0:ℝ)..y, (d u t).im)) ∧
    ∀ u, ∃ P, Difference (Prob.large (f.w u)) f.scale v y F G P (d u)

theorem Vertical.integral {z : Point} {M : ℕ} (h : f.Vertical S R J z M) :
    f.Integral J z M := by
  obtain ⟨w,n,b,d,hw,he,hc,h₀,hj,_⟩ := h
  exact ⟨w,n,b,fun t x => (d t x).im,hw,he,hc,h₀,hj⟩

theorem Vertical.rate {z : Point} {M : ℕ} (h : f.Vertical S R J z M)
    (hp : f.InversionAt z) (hz : z.1 ≠ 0) (hq : f.Regular z)
    (hS : f.Represents S) (hR : f.RepresentsRight R) (hh : test f.e.α (M+2) z) (u : T) :
    Rate (Prob.large (f.w u)) f.scale (fun y => S y (spectral z) (M+2))
      (H f.e.α z 0 + J (M+2) u z) := by
  obtain ⟨w,n,b,d,hw,he,hc,_,hj,hl⟩ := h
  obtain ⟨P,hP⟩ := hl u
  let y := Twisted.height M b f.e.α w
  have hcont : ContinuousOn (fun x => (d u x).im) (Set.uIcc 0 y) :=
    hc.comp (f:=fun x : ℝ => (u,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨Set.mem_univ _,hx⟩)
  have eq : vertical (center w y) y + (n:ℂ)*(Real.pi:ℂ)*I = spectral z := by
    rw [he]; simp [center,vertical]
  have hl₁ := hp.product hz hh u
  have hprod := hP.limits (a:=H f.e.α z 0) (b:=H f.e.α z (M+2)) hcont
  rw [hj u]
  unfold y at eq
  simp only [eq] at hprod
  refine (hprod ?_).1
  unfold Rate at *
  refine hl₁.congr' ?_
  filter_upwards with r
  rw [hR z hz hq u r (M+2),hS z hz hq u r (M+2)]

#print axioms Vertical.integral
#print axioms Vertical.rate
end Family
end XXZ.StringsIX.Segment.Plane
end
