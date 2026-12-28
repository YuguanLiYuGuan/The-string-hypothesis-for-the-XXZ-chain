import AFOIrrXMain
import Bridge.StepsAngleTay
import Bridge.Uncond

/-! Microscopic expectation at an irrational angle and convergence of the
integral in the definition of I. The angle dependence is that of AngleCont. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane
open XXZ.AnnalsGibbs.TBA.Inv (ID edge0 edgeD dimR)
variable {α b z x y : ℝ} {a : ℕ → ℝ} {j : ℕ}

def rowMean (α b z : ℝ) (j : ℕ) :=
  dMean (dimR α j - 2) (π*α) (parityD α j) b z

def rowI (α b z : ℝ) (j : ℕ) (x y : ℝ) :=
  ID (edge0 Complex.sinh (π*α) (Ang.phD α j) (dimR α j))
    (edgeD Complex.sinh (π*α) (Ang.phD α j) (dimR α j)) (rowMean α b z j)
      (x + y * Complex.I)

theorem abs_segment {t : ℝ} (ht : t ∈ uIcc 0 y) : |t| ≤ |y| := by
  rcases mem_uIcc.mp ht with ht | ht
  · rw [abs_of_nonneg ht.1, abs_of_nonneg (ht.1.trans ht.2)]
    exact ht.2
  · rw [abs_of_nonpos ht.2, abs_of_nonpos (ht.1.trans ht.2)]
    exact neg_le_neg ht.1

variable (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α)
  (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α))
include h0 h hi ha0 ha2 ha

omit ha0 ha2 in
theorem vertical_means (b z : ℝ) (hj : 1 ≤ j) (hx : x ≠ 0)
    (hy : |y| < π * (row α j).c) :
    TendstoUniformlyOn (fun n (t : ℝ) => (rowMean (a n) b z j (x + t * Complex.I)).im)
      (fun t => (rowMean α b z j (x + t * Complex.I)).im) atTop (uIcc 0 y) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro t ht
  let U := atTop (α:=ℕ) ×ˢ 𝓝[uIcc 0 y] t
  have hz : Tendsto (fun p : ℕ × ℝ => (x:ℂ) + (p.2:ℂ) * Complex.I) U
      (𝓝 ((x:ℂ) + (t:ℂ) * Complex.I)) := by
    have hc : Continuous (fun r : ℝ => (x:ℂ) + (r:ℂ) * Complex.I) := by fun_prop
    exact (hc.continuousWithinAt (s:=uIcc 0 y) (x:=t)).tendsto.comp tendsto_snd
  have hd := dMean_angle_joint (ζ := (x:ℂ) + t * Complex.I) h0 h.le hi hj
    (by simpa using hx) (by simpa using (abs_segment ht).trans_lt hy)
    (temperatures z _ b)
  have hl (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 α)) : Tendsto
      (fun p : ℕ × ℝ => (rowMean (v p.1) b z j (x + p.2 * Complex.I)).im)
      U (𝓝 (rowMean α b z j (x + t * Complex.I)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (hd.tendsto.comp
      ((hv.comp tendsto_fst).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz))))
  exact ((hl (fun _ => α) tendsto_const_nhds).prodMk_nhds (hl a ha)).mono_right (nhds_le_uniformity _)

theorem vertical_integral (b z : ℝ) (hj : 1 ≤ j) (hx : x ≠ 0)
    (hy : |y| < π * (row α j).c) :
    Tendsto (fun n => Inv.vertI (rowMean (a n) b z j) (x + y * Complex.I)) atTop
      (𝓝 (Inv.vertI (rowMean α b z j) (x + y * Complex.I))) := by
  have hU := vertical_means h0 h hi ha b z hj hx hy
  simp [Inv.vertI]
  refine hU.tendsto_intervalIntegral_of_continuousOn ?_
  have hL := inf_of_irrational h0 h.le hi
  have hc := ((hL.isInf.row_stable h.le ha ha2 j).2.2.const_mul π).eventually (lt_mem_nhds hy)
  filter_upwards [hc,hL.same ha (fun n => isLen_len (ha0 n) (ha2 n)) j] with n hn hr
  have hd := (dMean_hol (ha0 n) (ha2 n) b z hj hr.1.le).continuousOn
  exact Complex.continuous_im.comp_continuousOn (hd.comp
    (show ContinuousOn (fun t : ℝ => (x:ℂ) + t * Complex.I) (uIcc 0 y) by fun_prop)
    (fun t ht => ⟨by simpa using (abs_segment ht).trans_lt hn,by simpa using hx⟩))

#print axioms abs_segment
#print axioms vertical_means
#print axioms vertical_integral
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
