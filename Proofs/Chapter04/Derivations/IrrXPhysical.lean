import AFOIrrXEdge

/-! The physical derivative at the irrational angle obtained by taking
limits of the identities at rational angles. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane
open XXZ.AnnalsGibbs.TBA.Inv (ID edge0 edgeD dimR)
variable {α b z x y : ℝ} {a : ℕ → ℝ} {j : ℕ}

variable (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
  (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
include h0 h hi ha0 ha2 ha

open Smooth

theorem rowI_deriv_limit (b z : ℝ) (hj : 1 ≤ j) (hx : x ≠ 0)
    (hI : ∀ᶠ n in atTop, ∀ v : ℝ, |v| < π * (row (a n) j).c →
      HasDerivAt (rowI (a n) b z j x) (π * (mulC (XS (a n) b z j) v x).re) v)
    (hy : |y| < π * (row α j).c) :
    HasDerivAt (rowI α b z j x) (π * (Smooth.mulC (XS α b z j) y x).re) y := by
  obtain ⟨y₀, h1, h2⟩ := exists_between hy
  have hy0 : 0 ≤ y₀ := (abs_nonneg y).trans h1.le
  have hU := (Main.strip_convergence h0 h hi ha0 ha2 ha b z hj hy0 h2).2.2
  have hc := (((inf_of_irrational h0 h.le hi).isInf.row_stable h.le ha ha2 j).2.2.const_mul π).eventually (lt_mem_nhds h2)
  have hs : ∀ {v : ℝ}, v ∈ Ioo (-y₀) y₀ → |v| < y₀ := fun hv => abs_lt.2 hv
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Ioo (-y₀) y₀) (f := fun n => rowI (a n) b z j x)
    (f' := fun n y => π * (mulC (XS (a n) b z j) y x).re) (g := rowI α b z j x)
    (g' := fun y => π * (mulC (XS α b z j) y x).re) isOpen_Ioo ?_ ?_ (fun v hv => rowI_limit h0 h hi ha0 ha2 ha b z hj hx ((hs hv).trans h2)) (abs_lt.1 h1)
  · have hπ := Real.pi_pos
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU (ε/π) (by positivity)] with n h3 v hv
    have h4 := h3 (x, v) (hs hv).le
    rw [dist_eq_norm] at h4
    have h5 := (Complex.abs_re_le_norm _).trans_lt h4
    rw [Complex.sub_re] at h5
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hπ, mul_comm, ← lt_div_iff₀ hπ]
    exact h5
  · filter_upwards [hc,hI] with n h3 h4 v hv
    exact h4 v ((hs hv).trans h3)

omit ha0 ha2 ha in
theorem irrational_rowI (b z : ℝ) (hj : 1 ≤ j) (hx : x ≠ 0) :
    rowMean α b z j x = Complex.I * (π * fDf α (fun i => (hole α b z i).fn) j x : ℝ) ∧
    HasDerivAt (rowI α b z j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0 ∧
    ∀ y : ℝ, |y| < π * (row α j).c →
      HasDerivAt (rowI α b z j x) (π * (mulC (XS α b z j) y x).re) y := by
  obtain ⟨r,hr,htr⟩ := rational_seq h0 h.le hi
  have hr0 := fun n => (hr n).1
  have hr2 := fun n => (hr n).2.1
  have hL := inf_of_irrational h0 h.le hi
  have hs := hL.same htr (fun n => isLen_len (hr0 n) (hr2 n)) j
  have hder : ∀ y : ℝ, |y| < π * (row α j).c →
      HasDerivAt (rowI α b z j x) (π * (mulC (XS α b z j) y x).re) y := by
    intro y hy
    refine rowI_deriv_limit h0 h hi hr0 hr2 htr b z hj hx ?_ hy
    filter_upwards [hs] with n hn v hv
    exact (planeX_chain (hr0 n) (hr2 n) b z hj hn.1.le).2.1 x v hx hv
  refine ⟨?_,?_,hder⟩
  · have hD := dMean_angle h0 h.le hi hj hx (temperatures z _ b)
    have hR : Tendsto r atTop (𝓝[Ioc 0 (1/2)] α) :=
      tendsto_nhdsWithin_iff.mpr ⟨htr,.of_forall fun n => ⟨hr0 n,hr2 n⟩⟩
    have hf := (Main.axis_convergence h0 h hi hr0 hr2 htr b z hj).1.tendsto_at x
    have hC := ((Complex.continuous_ofReal.tendsto _).comp (hf.const_mul π)).const_mul Complex.I
    refine tendsto_nhds_unique (hD.tendsto.comp hR) (hC.congr' ?_)
    filter_upwards [hs] with n hn
    exact (imag_plane (hr0 n) (hr2 n) b z hj hn.1.le hx).symm
  · have h0' : |(0:ℝ)| < π * (row α j).c := by
      rw [abs_zero]; exact mul_pos Real.pi_pos (hL.c_pos hj le_top)
    have hn : (j:ℕ∞) ≤ len α := by rw [← hL.eq_len]; exact le_top
    have hD := hder 0 h0'
    rw [(fX_axis h0 h.le b z hj hn x).2,Complex.ofReal_re] at hD
    exact hD

#print axioms rowI_deriv_limit
#print axioms irrational_rowI
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
