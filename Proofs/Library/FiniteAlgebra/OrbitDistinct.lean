import XXZ.PhaseThreeOrbitZ

/-! The complete orbit has m different nodes on the open half-plane Re v > 0.
Polynomial cross products propagate even at intermediate zeros. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step60.Fusion
open Step37 FcWronskian
variable {η : ℂ} {m : ℕ} {q r : ℂ[X]}

theorem diff_s (a b : ℂ) : s a - s b = sinh (a-b) * sinh (a+b) := by
  rw [s,s,sinh_sub,sinh_add]
  linear_combination sinh b^2 * (cosh_sq_sub_sinh_sq a) -
    sinh a^2 * (cosh_sq_sub_sinh_sq b)

theorem sinh_right {v : ℂ} (hv : 0 < v.re) : sinh v ≠ 0 := by
  intro h
  rw [sinh,div_eq_zero_iff] at h
  have h' := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp (h.resolve_right two_ne_zero))
  simp only [norm_exp,neg_re,Real.exp_eq_exp] at h'
  linarith

theorem orbit_nodes (hp : η.re = 0)
    (hη : ∀ k : ℕ, 0 < k → k < m → sinh ((k:ℂ)*η) ≠ 0)
    {v : ℂ} (hv : 0 < v.re) :
    Function.Injective (fun i : Fin m => s (v + (i.val:ℂ)*η)) := by
  have h (i j : Fin m) (hij : i < j) :
      s (v+(j.val:ℂ)*η) ≠ s (v+(i.val:ℂ)*η) := by
    have hji : i.val < j.val := hij
    refine sub_ne_zero.mp ?_
    rw [diff_s,show v+(j.val:ℂ)*η - (v+(i.val:ℂ)*η) = ((j.val-i.val:ℕ):ℂ)*η by
      rw [Nat.cast_sub hji.le];ring]
    apply mul_ne_zero (hη _ (by omega) (by omega))
    apply sinh_right
    simp [hp,hv]
  intro i j he
  rcases lt_trichotomy i j with hi|hi|hi
  · exact (h i j hi he.symm).elim
  · exact hi
  · exact (h j i hi he).elim

theorem EqualShifts.iterate (h : EqualShifts q r η) (hr : r ≠ 0) (i : ℕ) (v : ℂ) :
    q.eval (s (v+(i:ℂ)*η)) * r.eval (s v) = r.eval (s (v+(i:ℂ)*η)) * q.eval (s v) := by
  induction i generalizing v with
  | zero => simp [mul_comm]
  | succ i ih =>
    have hL : ContinuousAt (fun w : ℂ => q.eval (s (w+((i+1:ℕ):ℂ)*η)) * r.eval (s w)) v := by
      unfold s; fun_prop
    have hR : ContinuousAt (fun w : ℂ => r.eval (s (w+((i+1:ℕ):ℂ)*η)) * q.eval (s w)) v := by
      unfold s; fun_prop
    refine tendsto_nhds_unique_of_frequently_eq hL.tendsto hR.tendsto ?_
    apply (mem_closure_iff_frequently.mp (dense_eval (2*(i:ℂ)*η) r hr v)).mono
    intro w hw
    change r.eval (s (w+2*(i:ℂ)*η/2)) ≠ 0 at hw
    rw [show 2*(i:ℂ)*η/2 = (i:ℂ)*η by ring] at hw
    apply mul_left_cancel₀ hw
    have he := h (w+(i:ℂ)*η+η/2)
    rw [show w+(i:ℂ)*η+η/2+η/2 = w+((i+1:ℕ):ℂ)*η by push_cast;ring,add_sub_cancel_right] at he
    linear_combination r.eval (s w) * he + r.eval (s (w+((i+1:ℕ):ℂ)*η)) * ih w

end XXZ.Step60.Fusion

