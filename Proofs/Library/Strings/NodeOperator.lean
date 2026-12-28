import StringsIX.CoreLower
import StringsIX.LowerIXIdentify
import StringsIX.AxisDiagonal
import AnnalsGibbs.FuseVIIFamily

/-! Operator norm bounds uniform in chain length on a compact spectral
neighbourhood. Only the interior row, never its derivatives, is estimated. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Product.PassNorm
variable {b z Δ : ℝ}


variable {K : Type} [TopologicalSpace K] [CompactSpace K]
variable {W : K → ℂ}

theorem norm_lower_unit (h : c.strip) (π : Equiv.Perm (Fin n)) (i j : c.Core) :
    ‖c.lowerPass π i j 0‖ = ‖c.unitRow π i j‖ := by
  have hi := c.midWeight_ne h.1 i
  have hj := c.midWeight_ne h.1 j
  obtain ⟨v,hv,eq⟩ := normalized_interior h.1 i j
  rw [c.lower_zero h.1,eq,norm_smul,norm_smul,hv,←mul_assoc,←norm_mul,
    show c.midWeight j / c.midWeight i * (c.midWeight i / c.midWeight j) = 1 by
      field_simp, norm_one,one_mul]

theorem uniform_lower (hW : Continuous W) (hw : ∀ y, (W y).re ≠ 0)
    (ha : ∀ y, (c.observe (W y) (hw y)).strip) :
    ∃ B : ℝ, 0 < B ∧ ∀ y n (π : Equiv.Perm (Fin n)) (i j : c.Core),
      ‖(c.observe (W y) (hw y)).lowerPass π i j 0‖ ≤ B := by
  have he : (((c.s-2:ℕ):ℝ)+2)*c.t = c.p*Real.pi := by
    rw [add_mul,c.fixed_length]
  obtain ⟨B,hB,e⟩ := Terminal.row_bound (M:=c.s-2) (b:=Gauge.pick c.p) he
    (show Continuous (fun y => (W y).re) by fun_prop)
    (show Continuous (fun y => (W y).im-Real.pi) by fun_prop)
    (fun y => (ha y).angle) hw
  refine ⟨B,hB,?_⟩
  intro y n π i j
  exact (norm_lower_unit (ha y) π i j).trans_le (e y n π i j)

theorem uniform_edges (hW : Continuous W) (hw : ∀ y, (W y).re ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ y (i j : c.Core),
      ‖(c.observe (W y) (hw y)).lowerTwist i‖ ≤ B ∧
        (c.per = false → ‖(c.observe (W y) (hw y)).lowerMobile i j 0‖ ≤ B) := by
  let V (y : K) := W y/2
  have hv (y) : (V y).re ≠ 0 := (c.observe (W y) (hw y)).off_v₀
  have hV : Continuous V := by unfold V; fun_prop
  let F (p : K × c.Core × c.Core) :=
      c.ends₀.weight (V p.1) 1 (c.s-2) p.2.1 p.2.2 / c.ends₀.coeff (V p.1) 0
  have h : Continuous F := by
    rw [continuous_prod_of_discrete_right]
    intro p
    exact (c.ends₀.weight_continuous V hV hv 1 (c.s-2) p.1 p.2).div
      (c.ends₀.coeff_continuous V hV hv 0) (fun y => c.ends₀.coeff_ne (hv y) 0)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i => ‖c.lowerTwist i‖)).bddAbove
  refine ⟨|B|+|C|+1,by positivity,?_⟩
  intro y i j
  refine ⟨(hC (Set.mem_range_self i)).trans ?_,?_⟩
  · linarith [le_abs_self C, abs_nonneg B]
  intro hp
  refine (congrArg norm ((c.observe (W y) (hw y)).lowerMobile_zero hp i j)).trans_le ?_
  refine (hB (y,i,j) (Set.mem_univ _)).trans ?_
  linarith [le_abs_self B,abs_nonneg C]

#print axioms norm_lower_unit
#print axioms uniform_lower
#print axioms uniform_edges
end XXZ.StringsIX.Resonance.Model
end
