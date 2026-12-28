import XXZ.Paper93BGBReal
import XXZ.Paper93BGBOrbit
import XXZ.PhaseFourDetFixedLog
import Mathlib.LinearAlgebra.Lagrange

/-! Keep the actual order 2k in the Hardy estimate for ordered sites.
The argument before the final inequality follows PhaseFourHardyColumn.direction. -/
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Operator
namespace XXZ.Paper93B.GB
open Step37 Step33 Step61.Site Step37.FcWronskian Step65.Det Step60.Free Step65.Station
variable {R : ℝ} {n : ℕ} {α : ℂ} {P : Formula n}
    {w : Index n → ℂ} {v : Word n → ℂ}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)

set_option maxHeartbeats 1800000 in
theorem regular_column {K : Index n → ℝ} (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ)
    (hR : 0 < R) (hc : Step61.Site.Station.Curves P α R)
    (hu : ∀ θ : FcSite n, (∀ s, ‖θ s‖ ≤ 1/8) → ∀ j, ‖ρ (recovered P (α,θ) j)‖ ≤ K j)
    (hv : v ≠ 0) (ha : ∀ j, recovered P (α,0) j *ᵥ v = w j • v)
    (k : Index n) :
    ∃ y, fderiv ℂ (mapCoeff n (Complex.cosh α)) w y = Pi.single k 1 ∧
      ∀ j, ‖y j‖ ≤ K j/(R/2)^(fcDirectionDegree k) := by
  obtain ⟨r,ho,hw⟩ := normalize_column hv ha
  obtain ⟨ζ,θ,V,B,h0,hθ,hb,hc⟩ := hc k
  let Y := fun t => recovered P (α,θ t)
  have hr' (j) : Y 0 j *ᵥ r = w j • r := by unfold Y;rw [h0];exact hw j
  have hl (j) : star r ᵥ* Y 0 j = w j • star r := by
    apply left_column ho (hr' j)
    have hh := hc.adjoint 0 (mem_closedBall_self hR.le) j
    simpa [hc.zeroB,Y] using hh
  have hK (j) : ‖w j‖ ≤ K j := (value_bound ho (hw j)).trans (hu 0 (by simp) j)
  let F := Universal.fixed n (Complex.cosh α)
  have heq (j) (t : ℂ) : (F j).matrix (Y t) =
      ((Pi.single k (-(t^fcDirectionDegree k)) : Index n → ℂ) j) • 1 :=
    (hP.site_equation (he (θ t)) j).trans (by rw [hθ])
  have hd := fcDirectionDegree_pos k
  have hf (j) : (F j).eval w = 0 := by
    have hnr : r ≠ 0 := fun he' => by simp [he'] at ho
    have hme := ((F j).eigen hl hr').2
    rw [heq j 0] at hme
    have hzero : (F j).eval w • r = 0 := by
      rw [←hme]
      simp [zero_pow hd.ne']
    exact (smul_eq_zero.mp hzero).resolve_right hnr
  rw [Universal.fixed_eval]
  obtain ⟨b,hb₁,hb₂⟩ := Step65.Hardy.per_coordinate hd hR hc k F heq
    (fun j => (norm_nonneg _).trans (hK j)) (fun j t ht => hu _ (hb t ht) j)
    ho hr' hl hf hK
  refine ⟨b,hb₁,fun j => (hb₂ j).trans ?_⟩
  rw [div_pow,div_div_eq_mul_div,mul_comm (K j)]
  have hpow : (2:ℝ) ≤ 2^fcDirectionDegree k := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ fcDirectionDegree k from hd))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow
      ((norm_nonneg _).trans (hK j))) (by positivity)

end XXZ.Paper93B.GB

open Polynomial Finset Real Lagrange
namespace XXZ.Paper93B.GB
open Step65.Orbits.Annulus

/-- If the whole open coefficient ball contains only simple roots, the
linear perturbation cancelling the derivative must leave the ball. -/
theorem derivative_lower {d : ℕ} (hd : 2 ≤ d) {f : ℂ[X]} {r : ℂ} {ε : ℝ}
    (hr : f.IsRoot r)
    (h : ∀ u : ℂ[X], u.degree < d → euclidean u < ε →
      ∀ z, (f-u).IsRoot z → (derivative (f-u)).eval z ≠ 0) :
    ε ≤ ‖(derivative f).eval r‖*(1+‖r‖) := by
  let a := (derivative f).eval r
  let u := C a*(X-C r)
  have hu : u.degree < d := by
    refine degree_le_natDegree.trans_lt ?_
    have hdeg : u.natDegree < d := (natDegree_C_mul_le a (X-C r)).trans_lt
      (by rw [natDegree_X_sub_C];exact (show 1 < d from hd))
    exact_mod_cast hdeg
  by_contra! hlt
  have hn : euclidean u ≤ ‖a‖*(1+‖r‖) := by
    apply euclidean_le (by positivity)
    intro z hz
    rw [show u=C a*(X-C r) from rfl,eval_mul,eval_C,norm_mul,eval_sub,eval_X,eval_C]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le z r).trans_eq (by rw [hz])) (norm_nonneg _)
  have he : (f-u).IsRoot r := by
    simp [IsRoot,u,show f.eval r = 0 from hr]
  apply h u hu (hn.trans_lt hlt) r he
  simp [u,a]

theorem log_distances {d : ℕ} {L S : ℝ} (r : Fin d → ℂ) (i : Fin d) (h₄ : 0 ≤ L)
    (hR : ∀ j, ‖r j‖ ≤ exp L/2)
    (hD : exp (-S) ≤ ‖(derivative (nodal univ r)).eval (r i)‖) :
    (∑ j ∈ univ.erase i, |log ‖r i-r j‖|) ≤
      2*((univ.erase i).card:ℝ)*L+S := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i),eval_nodal,Complex.norm_prod] at hD
  have h₀ := (exp_pos _).trans_le hD
  have h₁ := prod_ne_zero_iff.mp h₀.ne'
  have h₂ := log_le_log (exp_pos _) hD
  rw [log_exp,log_prod h₁] at h₂
  have h (j : Fin d) (hj : j ∈ univ.erase i) :
      |log ‖r i-r j‖| ≤ 2*L - log ‖r i-r j‖ := by
    have h₃ := log_le_log (lt_of_le_of_ne (norm_nonneg _) (h₁ j hj).symm)
      ((norm_sub_le (r i) (r j)).trans (show ‖r i‖+‖r j‖ ≤ exp L by linarith [hR i,hR j]))
    rw [log_exp] at h₃
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine (sum_le_sum h).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith

end XXZ.Paper93B.GB
