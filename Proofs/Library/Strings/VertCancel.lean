import StringsIX.PathVertical

/-! §3 to §5.1. To obtain a logarithmic rate it suffices to integrate
the antisymmetric derivative. The product is only used at the endpoint. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane.Origin
open Complex Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 890000

variable {α X : Type*} {l : Filter α} {K : Set X}
  {P F : α → X → ℂ} {d : X → ℂ}

theorem prevent_zeros
    (hp : TendstoUniformlyOn P (fun _ => 1) l K) :
    ∀ᶠ n in l, ∀ x ∈ K, 1/2 < ‖P n x‖ := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp (1/2) (by norm_num)] with n hn x hx
  have h₁ := norm_le_norm_sub_add (1:ℂ) (P n x)
  rw [norm_one] at h₁
  have hh : ‖1 - P n x‖ < 1/2 := by simpa [dist_eq_norm] using hn x hx
  linarith

theorem divide_uniform (hp : TendstoUniformlyOn P (fun _ => 1) l K)
    (hd : TendstoUniformlyOn (fun n x => P n x * (F n x - d x)) (fun _ => 0) l K) :
    TendstoUniformlyOn F d l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [prevent_zeros hp,Metric.tendstoUniformlyOn_iff.mp hd (ε/2)
    (by positivity)] with n hne hh x hx
  have h := hh x hx
  rw [dist_comm,dist_eq_norm,sub_zero,norm_mul] at h
  rw [dist_comm,dist_eq_norm]
  nlinarith [hne x hx,norm_nonneg (F n x-d x)]

theorem take_imaginary (hf : TendstoUniformlyOn F d l K) :
    TendstoUniformlyOn (fun n x => (F n x).im) (fun x => (d x).im) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε] with n hn x hx
  rw [Real.dist_eq,← sub_im]
  exact lt_of_le_of_lt (abs_im_le_norm _) (by rw [← dist_eq_norm];exact hn _ hx)

#print axioms divide_uniform
#print axioms take_imaginary
end XXZ.StringsIX.Segment.Plane.Origin
end
