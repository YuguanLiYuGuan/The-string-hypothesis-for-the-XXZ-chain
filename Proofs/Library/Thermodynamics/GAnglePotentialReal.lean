import XXZ.PhaseFourSiteStripPhysical
import XXZ.PhaseFourSiteCircleScalar

/-! Step 70, step70_fusion.md §1 and step70_assignment.md §2.
At real angles the recovered coordinates are real by Hermiticity.
Consequently the finite transfer eigenvalues at the reflected
spectral parameters are complex conjugate. The formula without
denominators in Q also covers its zeros. -/
noncomputable section
open Complex Polynomial Matrix Finset
open scoped ComplexConjugate
namespace XXZ.Step70.Angles.Potential
open Step33 Step37 Step37.FcWronskian Step65.Ray Step61.Site
open XXZ.Step70.Fusion

variable {a : ℝ} {n : ℕ} {u η : ℂ}

/-- Every coordinate of the actual real-parameter character is real. -/
theorem coordinates_conj (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (j : Index n) :
    conj (d.w r j) = d.w r j := by
  obtain ⟨P,hP,hv⟩ := regular_read n
  have hp := pivots n ha hi
  have he := hv _ hp.sinh_ne (pivot_all hp) 0
  have hi' : conj (atAngle a) = -atAngle a := by
    rw [atAngle,map_mul,conj_ofReal,conj_I,mul_neg]
  have hr := Step61.Site.Station.isHermitian hP he (pivot_all hp) hi'
    (show Step61.Site.Station.realSites (0:FcSite n) from fun _ => map_zero _) j
  have hw := Step65.Station.action hP he (d.coordinates r) j
  have hb := Step61.Site.Station.conj_eigen (by rw [hr]) hw
  rw [hr,hw] at hb
  exact smul_left_injective ℂ ((Step65.Det.real_frame d.frame (parameter a).symm).2 r).ne hb.symm

theorem eval_input_conj {b : ℂ} (hb : conj b = b) (z : ℂ)
    {v : Fin n → ℂ} (hv : ∀ j, conj (v j) = v j) :
    conj ((input n b v).eval z) = (input n b v).eval (conj z) := by
  induction n with
  | zero => simp [input,hb]
  | succ n ih =>
    simp only [input,eval_add,eval_mul,eval_X,eval_C,map_add,map_mul,hv]
    rw [ih (v:=fun i => v i.succ) (fun _ => hv _)]

theorem eval_Q_conj {w : Index n → ℂ} (hw : ∀ j, conj (w j) = w j) (z : ℂ) :
    conj ((Q n w).eval z) = (Q n w).eval (conj z) :=
  eval_input_conj (map_one _) z (fun _ => hw _)

theorem eval_T_conj {w : Index n → ℂ} (hw : ∀ j, conj (w j) = w j) (z : ℂ) :
    conj ((FcWronskian.T n w).eval z) = (FcWronskian.T n w).eval (conj z) :=
  eval_input_conj (map_zero _) z (fun _ => hw _)

section
open Step61.Site.Fusion

theorem total_conj (hi : conj η = -η) (M : ℕ) (u : ℂ) :
    conj (total η u (M+1)) = -total η (conj u-M*η) (M+1) := by
  rw [total,total,map_sum,←sum_neg_distrib,←sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hl : k ≤ M := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : conj (shift η u (M+1-1-k)) = shift η (conj u-M*η) k := by
    simp only [shift,Nat.add_sub_cancel,Nat.cast_sub hl,map_add,map_sub,map_mul,map_natCast,hi]
    ring
  simp only [Step61.Site.Fusion.weight,map_div₀,map_mul,map_ofNat,←sinh_conj,←cosh_conj,hi,sinh_neg,he]
  ring

theorem xi_conj (hi : conj η = -η) (M : ℕ) (u : ℂ) :
    conj (xi η u 0) = xi η (conj u-M*η) (M+1) ∧
    conj (xi η u (M+1)) = xi η (conj u-M*η) 0 := by
  simp only [xi,s,map_pow,←sinh_conj,shift,map_add,map_sub,map_mul,map_div₀,
    map_natCast,map_ofNat,map_zero,map_one,hi,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  constructor <;> congr 2 <;> ring

theorem rhs_conj (hi : conj η = -η) {w : Index n → ℂ}
    (hw : ∀ j, conj (w j) = w j) (M : ℕ) (u : ℂ) :
    conj (rhs η u w (M+1)) = -rhs η (conj u-M*η) w (M+1) := by
  obtain ⟨h0,h1⟩ := xi_conj hi M u
  simp only [Step61.Site.Fusion.rhs,Step61.Site.Fusion.q,Step61.Site.Fusion.t,map_add,map_sub,map_mul,total_conj hi,eval_Q_conj hw,eval_T_conj hw,h0,h1]
  ring

end

theorem probe_conj (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) {u : ℂ} (hu : u.re ≠ 0) :
    conj (probe d r M u) = probe d r M (conj u-M*atAngle a) := by
  have hs : conj (atAngle a) = -atAngle a := by
    rw [atAngle,map_mul,conj_ofReal,conj_I,mul_neg]
  have hu' : (conj u-M*atAngle a).re ≠ 0 := by simp [Step65.Ray.pure,hu]
  rw [probe_eval d ha hi r M hu,probe_eval d ha hi r M hu',map_div₀,
    rhs_conj hs (coordinates_conj d ha hi r),map_mul,map_ofNat,←sinh_conj,hs,sinh_neg,
    mul_neg,neg_div_neg_eq]

theorem analytic_probe (d : Step65.Physical.Data n a) (r : Word n) (M : ℕ)
    {u : ℂ} (hu : u.re ≠ 0) : AnalyticAt ℂ (probe d r M) u := by
  have hd := Step61.Site.Fusion.in_domain (Step65.Ray.pure a) hu
  unfold probe Matrix.mulVec dotProduct
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun _ _ =>
      (Step61.Site.Fusion.analytic_transfer M hd _ _).mul analyticAt_const)

end XXZ.Step70.Angles.Potential
end
