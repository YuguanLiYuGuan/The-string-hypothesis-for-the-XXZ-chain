import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The phase on a rectangle as in the appendix. Apply the real mean
value theorem to the real part of a complex divided difference. Its
derivative along the segment is precisely the real part of P'. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}

structure Bounds (P : ℂ → ℂ) (U : Set ℂ) (b M : ℝ) : Prop where
  pos : 0 < b
  conv : Convex ℝ U
  hol : AnalyticOnNhd ℂ P U
  low : ∀ z ∈ U, b ≤ (deriv P z).re
  high : ∀ z ∈ U, ‖deriv P z‖ ≤ M

theorem Bounds.deriv_ne (h : Bounds P U b M) (hz : z ∈ U) : deriv P z ≠ 0 := by
  intro he
  have hp := h.pos.trans_le (h.low z hz)
  simp [he] at hp

theorem Bounds.le (h : Bounds P U b M) (hz : z ∈ U) : b ≤ M :=
  (h.low z hz).trans ((Complex.re_le_norm _).trans (h.high z hz))

theorem Bounds.upper (h : Bounds P U b M) (hz : z ∈ U) (hw : w ∈ U) :
    ‖P w - P z‖ ≤ M * ‖w-z‖ :=
  h.conv.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (h.hol x hx).differentiableAt) h.high hz hw

theorem Bounds.segment (h : Bounds P U b M) (hz : z ∈ U) (hw : w ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : z + t * (w-z) ∈ U := by
  have hs := h.conv hz hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
  convert hs using 1
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem Bounds.slope (h : Bounds P U b M) (hz : z ∈ U) (hw : w ∈ U) (hne : w ≠ z) :
    b ≤ ((P w - P z) / (w-z)).re := by
  let g := fun t : ℂ => (P (z + t * (w-z)) - P z) / (w-z)
  let q := fun t : ℝ => (deriv P (z + t * (w-z))).re
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => (g s).re) (q t) t := by
    have hk := (h.hol _ (h.segment hz hw ht)).differentiableAt.hasDerivAt
    have ha : HasDerivAt (fun s : ℂ => z + s * (w-z)) (w-z) (t:ℂ) := by
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const (w-z)).const_add z)
    have hg : HasDerivAt g (deriv P (z + t * (w-z))) (t:ℂ) := by
      simpa only [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne),g,Function.comp_def] using
        (((hk.comp (t:ℂ) ha).sub_const (P z)).div_const (w-z))
    exact hg.real_of_complex
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => (g s).re) q zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hb : b ≤ q t := h.low _ (h.segment hz hw (Ioo_subset_Icc_self ht))
  rw [he] at hb
  simpa [g] using hb

theorem Bounds.lower (h : Bounds P U b M) (hz : z ∈ U) (hw : w ∈ U) :
    b * ‖w-z‖ ≤ ‖P w - P z‖ := by
  by_cases he : w = z
  · simp [he]
  have hs := (h.slope hz hw he).trans (Complex.re_le_norm _)
  rwa [norm_div,le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))] at hs

theorem Bounds.injective (h : Bounds P U b M) : InjOn P U := by
  intro z hz w hw he
  by_contra hn
  have ht := h.lower hw hz
  rw [he,sub_self,norm_zero] at ht
  exact ht.not_gt (mul_pos h.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

theorem Bounds.open_image (h : Bounds P U b M) {S : Set ℂ}
    (hs : IsOpen S) (hu : S ⊆ U) : IsOpen (P '' S) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have he := (h.hol x (hu hx)).hasStrictDerivAt.map_nhds_eq (h.deriv_ne (hu hx))
  rw [← he]
  exact image_mem_map (hs.mem_nhds hx)

/-- The image of the closed disk is compact. Inside the smaller target
ball every point of that image has its preimage strictly in the interior.
Connectedness therefore gives the disk inclusion. -/
theorem Bounds.ball_image (h : Bounds P U b M) (hr : 0 < R)
    (hd : closedBall z R ⊆ U) : ball (P z) (b*R) ⊆ P '' ball z R := by
  have hz : z ∈ U := hd (mem_closedBall_self hr.le)
  have ho := h.open_image (S:=ball z R) isOpen_ball (ball_subset_closedBall.trans hd)
  have hc : IsCompact (P '' closedBall z R) :=
    (isCompact_closedBall _ _).image_of_continuousOn (h.hol.continuousOn.mono hd)
  have hs : closure (P '' ball z R) ⊆ P '' closedBall z R :=
    closure_minimal (image_mono ball_subset_closedBall) hc.isClosed
  apply (convex_ball (P z) (b*R)).isPreconnected.subset_of_closure_inter_subset ho
    ⟨P z,mem_ball_self (mul_pos h.pos hr),z,mem_ball_self hr,rfl⟩
  rintro v ⟨hv,ha⟩
  obtain ⟨w,hw,rfl⟩ := hs hv
  exact ⟨w,mem_ball_iff_norm.mpr ((mul_lt_mul_iff_right₀ h.pos).mp
    ((h.lower hz (hd hw)).trans_lt (mem_ball_iff_norm.mp ha))),rfl⟩

#print axioms XXZ.StringsIX.GridIX.Bounds.deriv_ne
#print axioms XXZ.StringsIX.GridIX.Bounds.le
#print axioms XXZ.StringsIX.GridIX.Bounds.upper
#print axioms XXZ.StringsIX.GridIX.Bounds.segment
#print axioms XXZ.StringsIX.GridIX.Bounds.slope
#print axioms XXZ.StringsIX.GridIX.Bounds.lower
#print axioms XXZ.StringsIX.GridIX.Bounds.injective
#print axioms XXZ.StringsIX.GridIX.Bounds.open_image
#print axioms XXZ.StringsIX.GridIX.Bounds.ball_image
end XXZ.StringsIX.GridIX
end
