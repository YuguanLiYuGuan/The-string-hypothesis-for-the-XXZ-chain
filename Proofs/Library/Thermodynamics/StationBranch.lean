import XXZ.PhaseFourStationEntry
import XXZ.PhaseFourStationRegular
import XXZ.PhaseFourIdentities

/-! Uniform bound in step 70 determinant (2) on *every* physical branch.
The disks are precisely the ones that feed the interval estimate. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Orbits Step70 Step70.Termwise Step70.Shift Physical
variable {n m : ℕ} {a b c B : ℝ}

theorem branch (hn : 0 < n) (ha : a ∈ Ioo (0:ℝ) 1) (hd : 0 < c)
    (hg : Avoids n (exp (-(c*n))) (2*point a)) (hb : 0 ≤ b) (hu : Uniform n m b)
    (hB : (5*b+1)*cost (2*point a) + m*c ≤ B) (s : Physical.Data n a) (i : Word n) :
    |s.logRate i| ≤ 4+2*(640+2*B) := by
  have hx : 2*point a ∈ Ioo (-2:ℝ) 2 :=
    ⟨by linarith [(point_mem ha).1],by linarith [(point_mem ha).2]⟩
  have hx' : ‖(↑(2*point a):ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  have hp := exp_pos (-(c*n))
  obtain ⟨R,K,hh,hr,hR,hk,hK⟩ :=
    hu _ hx _ ⟨hp, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩ hg
  have hm := enlarge hn hx hp hR hK
  have hm' := hK.trans (control_le hx hb hp)
  have hl : control n m (2*point a) (5*b+1) (exp (-(c*n))) ≤ exp (B*n) := by
    rw [control,←exp_nat_mul,←exp_sub,exp_le_exp]
    convert mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) n) using 1
    ring
  have he : param (2*point a) = Ray.atAngle a := by
    rw [param,show 2*point a/2=point a by ring,angleOf_point (Ioo_subset_Icc_self ha)]
  rw [he] at hh
  have hc := hh.coordinate s.frame (Ray.parameter a).symm s.coordinates
  obtain ⟨D,hD,hD'⟩ := hh.inverse s.frame (Ray.parameter a).symm s.coordinates hr hk i
  have hnB : 0 ≤ B := by
    have h := one_cost hx
    have ht : 0 ≤ cost (2*point a) := by linarith
    exact le_trans (by positivity) hB
  have he' : 1 ≤ exp (B*n) := one_le_exp_iff.mpr (by positivity)
  have hw (j) := (hc i j).trans (hm'.trans hl)
  have hj := entries hx' he' hw
  rw [← Ray.parameter a,mul_div_cancel_left₀ _ two_ne_zero] at hj
  exact det_bound hn (fun j k => (hj j k).trans (max_cost hn))
    (fun j k => (hD' j k).trans ((hm.trans hl).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))) hD

end XXZ.Step65.Station
end
