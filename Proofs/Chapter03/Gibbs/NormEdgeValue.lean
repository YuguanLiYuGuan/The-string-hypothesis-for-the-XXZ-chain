import AnnalsGibbs.NormEdgeMetric

/-! Recover strict positivity of the physical quadratic form at a
zero of the last quantum integer by trace separation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}
open Filter Line Step61.Site.Fusion.Spin.Exchange
open scoped Topology ComplexOrder MatrixOrder
variable {b : Bool} {a t x : ℝ} {X : Type} [TopologicalSpace X] {α u y : X → ℝ}
namespace Admissible

theorem value_cont (ha : Continuous α) (hy : Continuous y) (u : X → ℝ)
    (h : ∀ z, Admissible m b (α z) (y z)) :
    Continuous fun p : X × EndSpace m => Line.value m b (α p.1) (u p.1) (y p.1) p.2 := by
  simp only [Line.value,delta]
  exact form_continuous (B:=fun z => rad m (α z) (y z))
    (d:=fun z => density m b (α z)) (rad_cont m ha hy)
    (den_cont ha h) (fun z => (h z).rad_unit) (fun z => (h z).positive_weight)

theorem value_nonneg (h : Admissible m b a t) (hx : x ≠ 0) (G : EndSpace m) :
    0 ≤ Line.value m b a x t G := by
  let Z := {s : ℝ // Admissible m b s t}
  have H := value_cont (α:=fun z : Z => z.val) (y:=fun _ => t)
    (m:=m) (b:=b) continuous_subtype_val continuous_const
    (fun _ => x) (fun z => z.property)
  have hc := H.comp (show Continuous (fun z : Z => (z,G)) from
    continuous_id.prodMk (continuous_const (y:=G)))
  have hf : ∃ᶠ z in 𝓝 (⟨a,h⟩ : Z), 0 ≤ Line.value m b z.val x t G :=
    h.nearby.mono fun z hz => nonnegative hz hx G
  exact isClosed_Ici.mem_of_frequently_of_tendsto
    (f:=fun z : Z => Line.value m b z.val x t G) hf (hc.tendsto (⟨a,h⟩ : Z))

theorem nonzero (h : Admissible m b a t) : Complex.sinh (anisotropy a) ≠ 0 := by
  simpa [Spin.p] using Recovery.interior_nonzero h.positive 1 one_pos h.size

theorem real_ne (m : ℕ) (b : Bool) (a t : ℝ) (hx : x ≠ 0) : (point m b a x t).re ≠ 0 := by
  rw [point_re]
  exact div_ne_zero hx two_ne_zero

theorem value_pos (h : Admissible m b a t) (hx : x ≠ 0)
    (G : EndSpace m) (hg : G ≠ 0) : 0 < Line.value m b a x t G := by
  have hp : (anisotropy a).re = 0 := by simp [anisotropy]
  have hu := h.rad_unit
  unfold rad at hu
  rw [← delta m b a x t] at hu
  exact Recovery.positive
    (conservation h.bal (mirror m b a x t) hu h.nonzero hp (real_ne m b a (-t) hx))
    (Recovery.interior_nonzero h.positive) hp (real_ne m b a t hx) (h.value_nonneg hx) hg

theorem invariant (h : Admissible m b a t) (hx : x ≠ 0) :
    fixes m (anisotropy a) (point m b a x t) (point m b a x (-t)) (T m b a t) := by
  exact (fixes_raw h.bal (mirror m b a x t) h.nonzero (by simp [anisotropy])
    (real_ne m b a (-t) hx) (R:=rad m a t) (by rw [delta];rfl)).smul _

theorem site_identity (h : Admissible m b a t) (hx : x ≠ 0)
    {C : PairMatrix m m} (hu : IsUnit C) (he : C * T m b a t * Cᴴ = 1) :
    Identity (anisotropy a) (point m b a x t) (J C (density m b a) (rad m a t))
      (part (lifted C (anisotropy a) (point m b a x t) (point m b a x (-t)))) :=
  (metric_of_fixes (h.invariant hx) hu he).identity h.rad_unit h.nonzero
    (by simp [anisotropy]) (real_ne m b a (-t) hx) (by rw [delta];rfl) h.bal (mirror m b a x t)

#print axioms value_pos
#print axioms site_identity
end Admissible
end XXZ.AnnalsGibbs.Product.PassNorm
end
