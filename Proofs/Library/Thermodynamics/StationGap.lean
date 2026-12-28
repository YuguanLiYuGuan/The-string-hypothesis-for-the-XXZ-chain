import XXZ.PhaseFourOrbit
import XXZ.PhaseFourPhysicalData

/-! Real input for the primitive Wronskian system. We distinguish a
distance to the whole resonance grid (including 2 and -2) from a
distance to one chosen node. -/
noncomputable section
open Filter Set Real Finset
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Arithmetic Arithmetic.Near Step70 Step70.Shift Orbits
variable {n m : ℕ} {x δ b : ℝ}

def param (x : ℝ) := Ray.atAngle (angleOf (x/2))

theorem param_eq (h : x ∈ Ioo (-2:ℝ) 2) :
    (x:ℂ) = 2*Complex.cosh (param x) := by
  have hx : x/2 ∈ Icc (-1:ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [param,Ray.parameter,point_angleOf hx,show 2*(x/2)=x by ring]

theorem resume (h : x ∈ Ioo (-2:ℝ) 2) (hd : 0 < δ)
    (ha : Avoids n δ x) : Pivots n (param x) := by
  apply Ray.pivots_off
  · rw [←param_eq h]; norm_cast; linarith [h.2]
  · rw [←param_eq h,←Complex.ofReal_ofNat (n:=2),← Complex.ofReal_neg]; exact fun he => (ne_of_gt h.1) (Complex.ofReal_injective he)
  rw [←param_eq h]
  rintro ⟨s,hs,r,hr,he⟩
  have hi := mem_Icc.mp hs
  obtain ⟨hp,hq,hc⟩ := Angle.valid hi.1 hr
  have hx : x ∈ grid n := by
    refine mem_biUnion.mpr ⟨s,mem_range.mpr (by omega),?_⟩
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,hq⟩,hc.symm⟩,
      (Complex.ofReal_injective he).symm⟩
  have hu := ha.2.2 x hx
  rw [sub_self,abs_zero] at hu
  exact hd.not_ge hu

def control (n m : ℕ) (x b δ : ℝ) := exp (b*n*cost x) / δ^m

theorem enlarge {R K : ℝ}
    (hn : 0 < n) (hx : x ∈ Ioo (-2:ℝ) 2) (hd : 0 < δ)
    (hR : exp (-(b*cost x)) ≤ R) (hK : K ≤ control n m x b δ) :
    2*K/R^(4*n) ≤ control n m x (5*b+1) δ := by
  have h : 2 ≤ exp (n*cost x) :=
    le_trans (by nlinarith [one_cost hx,show (1:ℝ) ≤ n by exact_mod_cast hn]) (add_one_le_exp _)
  have h0 := (exp_pos _).trans_le hR
  have he : 0 ≤ control n m x b δ := by unfold control; positivity
  refine (div_le_div₀ (by positivity : 0 ≤ 2 * control n m x b δ)
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 < exp (-(b*cost x))^(4*n))
    (pow_le_pow_left₀ (exp_pos _).le hR (4*n))).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h he) (by positivity)).trans ?_
  unfold control
  rw [←exp_nat_mul,←mul_div_assoc,div_right_comm,←exp_add,←exp_sub]
  apply le_of_eq
  push_cast
  congr 2
  ring

end XXZ.Step65.Station
end
