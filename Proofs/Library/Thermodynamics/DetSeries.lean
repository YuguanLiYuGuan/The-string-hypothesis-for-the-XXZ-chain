import XXZ.PhaseFourDetRational
import XXZ.PhaseFourDetWronskian

/-! The rational functions in the scalar TQ equation as power series.
The factor 1/2 in the transfer row comes from the auxiliary trace. -/
noncomputable section
open Complex PowerSeries
namespace XXZ.Step65.Det.Ray
open Step37 Step37.FcWronskian
variable {η : ℝ} {n : ℕ}

def D (z : ℂ) : S := 1+C z*X
def tSeries (z : ℂ) := PowerSeries.map (Series.eval (2*z)) Series.t
def far (z : ℂ) : S :=
  C (2*z) * (C (nu z) * D z ^ 2 * (1 + y z)) + C (z-1) - plus z

theorem repr_D (hη : 0 < η) :
    Represents (w η) (fun u => sinh ((u.val:ℂ)+η) / (sinh η * cosh u.val)) (D (cosh η)) := by
  refine ((Represents.one (w η)).add ((Represents.const _ (cosh η)).mul (Represents.var _))).congr
    (fun u => ?_) rfl
  have hn := sn hη
  have hc := cn u.val
  rw [w,sinh_add]
  field_simp
  ring

theorem repr_t (hη : 0 < η) :
    Represents (w η) (fun u => t η u.val) (tSeries (cosh η)) := by
  apply (Represents.var _).divide (repr_D hη)
  · intro h
    have hh := congrArg constantCoeff h
    simp [D] at hh
  · have h := congrArg (PowerSeries.map (Series.eval (2*cosh η))) Series.param_eq
    rw [map_mul,map_X,Series.D,map_add,map_one,map_mul,map_C,eval_q,map_X] at h
    exact h
  · intro u
    have hn := sn hη
    have hc := cn u.val
    have hd := sn_add hη u
    rw [w,t]
    field_simp

theorem repr_m (hη : 0 < η) : Represents (w η) (fun u => μ η u.val) (m (cosh η)) := by
  refine ((Represents.const _ (nu (cosh η))).mul (Represents.var (w η))).congr
    (fun u => ?_) rfl
  have hn := sn hη
  have hc := cn u.val
  rw [w,μ,cosh_nu]
  field_simp

theorem repr_y (hη : 0 < η) : Represents (w η) (fun u => s u.val) (y (cosh η)) := by
  have h := (Represents.const _ (nu (cosh η))).mul ((Represents.var (w η)).pow 2)
  refine h.divide ((Represents.one _).sub h) (d_ne _) (d_y _) ?_
  intro u
  have hn := sn hη
  have hc := cn u.val
  rw [w,s,cosh_nu]
  field_simp
  linear_combination (sinh u.val)^2 * cosh_sq_sub_sinh_sq u.val

theorem repr_plus (hη : 0 < η) :
    Represents (w η) (fun u => s (u.val + (η:ℂ)/2)) (plus (cosh η)) := by
  rw [plus_eq]
  exact (((Represents.const _ (alpha (cosh η))).add
    ((Represents.const _ (cosh η)).mul (repr_y hη))).add
    ((repr_m hη).mul ((Represents.one _).add (repr_y hη)))).congr
      (fun u => (shifts η u.val (cn _)).1.symm) rfl

theorem repr_minus (hη : 0 < η) :
    Represents (w η) (fun u => s ((u.val:ℂ) - (η:ℂ)/2)) (Odd.flip (plus (cosh η))) := by
  rw [minus_eq]
  exact (((Represents.const _ (alpha (cosh η))).add
    ((Represents.const _ (cosh η)).mul (repr_y hη))).sub
    ((repr_m hη).mul ((Represents.one _).add (repr_y hη)))).congr
      (fun u => (shifts η u.val (cn _)).2.symm) rfl

theorem repr_far (hη : 0 < η) :
    Represents (w η) (fun u => s (u.val+3*(η:ℂ)/2)) (far (cosh η)) := by
  have hs : Represents (w η) (fun u => s ((u.val:ℂ)+η))
      (C (nu (cosh η)) * D (cosh η)^2 * (1+y (cosh η))) := by
    refine (((Represents.const _ _).mul ((repr_D hη).pow 2)).mul
      ((Represents.one _).add (repr_y hη))).congr (fun u => ?_) rfl
    have hn := sn hη
    have hc := cn u.val
    rw [cosh_nu,s,s,show 1+sinh u.val^2 = cosh u.val^2 by
      linear_combination -cosh_sq_sub_sinh_sq u.val]
    field_simp
  refine ((((Represents.const _ _).mul hs).add (Represents.const _ _)).sub
    (repr_plus hη)).congr (fun u => ?_) rfl
  have h := argSum_eval ((u.val:ℂ)+η) η
  rw [argSum,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_C,show (u.val:ℂ)+η+(η:ℂ)/2 = u.val+3*(η:ℂ)/2 by ring,
    show (u.val:ℂ)+η-(η:ℂ)/2 = u.val+(η:ℂ)/2 by ring] at h
  exact sub_eq_of_eq_add h

theorem repr_E (hη : 0 < η) :
    Represents (w η) (fun u => E η u.val) (C (cosh η) + m (cosh η)) := by
  refine ((Represents.const _ _).add (repr_m hη)).congr (fun u => ?_) rfl
  have hc := cn u.val
  rw [E,μ,cosh_add]
  field_simp

theorem repr_Eμ (hη : 0 < η) :
    Represents (w η) (fun u => E η u.val * μ η ((u.val:ℂ)+η))
      (C (nu (cosh η)) * D (cosh η)) := by
  refine ((Represents.const _ _).mul (repr_D hη)).congr (fun u => ?_) rfl
  have hn := sn hη
  have hc := cn u.val
  have hd : cosh ((u.val:ℂ)+η) ≠ 0 := by rw [←ofReal_add]; exact cn _
  rw [E,μ,cosh_nu]
  field_simp

theorem repr_N (hη : 0 < η) :
    Represents (w η) (fun u => N η u.val)
      (PowerSeries.map (Series.eval (2*cosh η)) Series.normFactor) := by
  have he : Series.eval (2*cosh η) Series.half = 1/2 := by
    simp [Series.eval,Series.half]
  rw [Series.normFactor,map_mul,map_mul,map_C,he,Series.D,map_add,map_one,map_mul,map_C,
    eval_q,map_X,map_sub,map_one,map_pow]
  refine (((Represents.const _ (1/2)).mul (repr_D hη)).mul
    ((Represents.one _).sub ((repr_t hη).pow 2))).congr (fun u => ?_) rfl
  have hn := sn hη
  have hc := cn u.val
  have hd := sn_add hη u
  have hs := s_sub ((u.val:ℂ)+η) u.val
  rw [s,s,add_sub_cancel_left,show (u.val:ℂ)+η+u.val = 2*u.val+η by ring] at hs
  rw [t,N]
  field_simp
  linear_combination hs

theorem repr_row (hη : 0 < η) (n : ℕ) (e : ℕ → ℂ) :
    Represents (w η) (fun u => row n e η u.val)
      (Series.eigenRow n (2*cosh η) e) := by
  unfold row A Series.eigenRow
  apply (repr_N hη).mul
  exact Represents.sum _ (fun k _ => (Represents.const _ (e k)).mul ((repr_t hη).pow k))

end XXZ.Step65.Det.Ray
