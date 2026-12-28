import StringsIX.PathModels
import StringsIX.PathSlide

/-! For the left side of the segment one only needs the ordinary
fused eigenvalue at the observation point. Its conditional rate
hypothesis is stated before division by any edge. The right side
is recovered by inversion. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {T : Type} {ι : ℕ → Type} [∀ L, Fintype (ι L)]
  {μ : Measure ℝ} [NullSingletonClass μ] {ν : Measure (AddCircle (2*Real.pi))}

/-- Set I₁ to zero independently of how a limit function is extended. -/
def normalized (J : ℕ → T → Point → ℝ) (D : ℕ) (u : T) (z : Point) :=
  if D = 1 then 0 else J D u z

theorem start_zero (a : ℝ) (z : Point) : initial a z 0 = spectral z := by simp [initial]

theorem spectral_off {z : Point} (hz : z.1 ≠ 0) : (spectral z).re ≠ 0 :=
  fun h => hz (by rw [← spectral_re z,h,mul_zero])

namespace Family
variable (f : Family T ι)

/-- The finite fused eigenvalue at the observed starting edge. -/
def Represents (S : Sigma ι → ℂ → ℕ → ℂ) : Prop :=
  ∀ (z : Point), z.1 ≠ 0 → f.Regular z → ∀ t y D,
    S y (spectral z) D = A (f.Q t y z) (f.U y z) 0 D

variable [TopologicalSpace T]

/-- The analytic input for lengths at least two. The rates concern
only the first eigenvalue in the normalized inversion product. -/
def LeftLimit (S : Sigma ι → ℂ → ℕ → ℂ) (J : ℕ → T → Point → ℝ) (z : Point) : Prop :=
  ∀ D : ℕ, 2 ≤ D → test f.e.α D z →
    Continuous (fun u => J D u z) ∧
    J D f.start z = weight D * (H f.e.α z D - H f.e.α z 0) ∧
    ∀ u, Rate (Prob.large (f.w u)) f.scale (fun y => S y (spectral z) D)
      (H f.e.α z 0 + J D u z)

variable {f} {S : Sigma ι → ℂ → ℕ → ℂ} {J : ℕ → T → Point → ℝ}

theorem InversionAt.divide {z : Point} (hp : f.InversionAt z) (hz : z.1 ≠ 0)
    {D : ℕ} (hh : test f.e.α D z) {u : T} {x : ℝ}
    (hr : Rate (Prob.large (f.w u)) f.scale
      (fun y => A (f.Q u y z) (f.U y z) 0 D) (H f.e.α z 0 + x)) :
    Rate (Prob.large (f.w u)) f.scale
      (fun y => A (f.Q u y z) (f.U y z) 0 D / f.U y z 0) x := by
  have hs : Strict (shifted (H f.e.α z) 0) 0 D := by
    rw [show shifted (H f.e.α z) 0 = (fun k : ℕ => H f.e.α z k) by
      funext k; simp [shifted]]
    exact hh
  obtain ⟨γ,hγ,hc⟩ := hp 0 0 D hs
  have hd : Tendsto (fun y => Real.exp (-γ*f.scale y)) (Prob.large (f.w u)) (𝓝 0) :=
    (f.data z hz 0 γ hγ).tolerance u
  have ht : Tendsto (fun y => p (f.Q u y z) (f.U y z) 0 D) (Prob.large (f.w u)) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
    simpa only [Q,U,start_zero] using hc u
  have he : Rate (Prob.large (f.w u)) f.scale (fun y => f.U y z 0) (H f.e.α z 0) := by
    have h := f.edge u z hz 0 0
    simp only [start_zero,shifted,Nat.cast_zero,sub_zero] at h
    exact h
  unfold Rate at *
  have hl := hr.sub he
  rw [add_sub_cancel_left] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with y hy
  obtain ⟨⟨hA,_⟩,hi,_⟩ := factors_ne hy
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hi),sub_div]

theorem Represents.single (hS : f.Represents S) (hs : f.Strips)
    (hq : ∀ᵐ z ∂μ.prod ν, f.Regular z) (hr : ∀ᵐ z ∂μ.prod ν, f.LeftLimit S J z) :
    ∀ᵐ z ∂μ.prod ν, f.Single (normalized J) z := by
  have hn : ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := quasiMeasurePreserving_fst.ae (μ.ae_ne 0)
  filter_upwards [hq,hr,hn] with z hz hl hx
  refine ⟨fun _ => ite_eq_left rfl,?_⟩
  intro D hD hh
  have hd : D ≠ 1 := by omega
  simp only [normalized,ite_eq_right hd]
  obtain ⟨hc,h0,h⟩ := hl D hD hh
  refine ⟨hc,h0,fun u => (hs.inversion hx hz).divide hx hh ?_⟩
  unfold Rate at h ⊢
  refine (h u).congr' ?_
  filter_upwards with y
  rw [hS z hx hz u y D]

#print axioms XXZ.StringsIX.Segment.Plane.Family.InversionAt.divide
#print axioms XXZ.StringsIX.Segment.Plane.Family.Represents.single
end Family

namespace Table
variable (g : Table) (d : Schedule T) (t₀ : T) {e : Ends} {a φ : ℝ}

def openValue (e : Ends) (y : Sigma Index) (v : ℂ) (D : ℕ) :=
  e.spec y.1 (g.eigen y.1 y.2) v 0 D

def periodicValue (a φ : ℝ) (y : Sigma Index) (v : ℂ) (D : ℕ) :=
  Twisted.spec a φ y.1 (g.eigen y.1 y.2) v 0 D

theorem open_represents (h : g.Open e) :
    (g.openSystem d t₀ e).Represents (g.openValue e) := by
  intro z hz hq t y D
  have hn := hq t y 0
  rw [start_zero] at hn
  have he := e.spec_eq (D:=D) (spectral_off hz) (h y.1 y.2).2.2.2.1
    (fun j _ => hn j) 0 D (by omega)
  rw [Nat.zero_add] at he
  exact he

theorem periodic_represents (h : g.Periodic a φ) :
    (g.periodicSystem d t₀ a φ).Represents (g.periodicValue a φ) := by
  intro z hz hq t y D
  have hn := hq t y 0
  rw [start_zero] at hn
  have he := Twisted.spec_eq (K:=D) (spectral_off hz) (h y.1 y.2).2.2.2.1
    (fun j _ => hn j) 0 D (by omega)
  rw [Nat.zero_add] at he
  exact he

#print axioms XXZ.StringsIX.Segment.Plane.Table.open_represents
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_represents
end Table
end XXZ.StringsIX.Segment.Plane
end
