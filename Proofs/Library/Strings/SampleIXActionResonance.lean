import StringsIX.SampleIXUniform

/-! For a reduced angle the open boundary multiplier is one at a
single point off the imaginary axis if and only if the two coefficients
of the period product agree. This gives the converse of resonance_m
needed to extract the boundary sequence in Prescribed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open Set Filter Complex
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable (c : Model)

theorem open_period_one (hp : c.p.Coprime c.s) {w : ℂ} (hw : w.re ≠ 0) :
    (c.ends c.t).r (w/2) c.s = 1 ↔
      let g := Boundary.field (I*c.t) c.b
      let d := Boundary.field (I*c.t) c.d
      Boundary.coeff g d ^ c.s = Boundary.coeff (-g) (-d) ^ c.s := by
  have hv : (w/2).re ≠ 0 := by simp [hw]
  have hd : ∏ i ∈ Finset.range c.s, (c.ends c.t).B (-(c.ends c.t).u (w/2) i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (c.ends c.t).reflected_ne hv i)
  have h := Boundary.periodprod c.hs hp w c.b c.d
  rw [c.field_angle] at h
  dsimp only at h ⊢
  rw [Ends.r,Finset.prod_div_distrib,div_eq_one_iff_eq hd,← sub_eq_zero]
  change (∏ i ∈ Finset.range c.s, Q.ends sinh cosh (I*c.t) c.b c.d (w/2+i*(I*c.t))) -
    (∏ i ∈ Finset.range c.s, Q.ends sinh cosh (I*c.t) c.b c.d (-(w/2+i*(I*c.t)))) = 0 ↔ _
  rw [h,mul_eq_zero,or_iff_left (sub_ne_zero.mpr (Boundary.exp_distinct c.hs hw)),
    mul_eq_zero,or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),sub_eq_zero]

theorem m_one_not_nonresonant (hp : c.p.Coprime c.s) (hm : c.m = 1) :
    ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d := by
  by_cases h : c.per
  · simp only [m,Nonresonant,ite_eq_left h] at hm ⊢
    exact fun h' => h' hm
  simp only [m,Nonresonant,ite_eq_right h] at hm ⊢
  rintro ⟨v,hv,hr⟩
  have hw : (2*v).re ≠ 0 := by simp [two_mul,hv]
  have he := (c.open_period_one hp hw).mpr ((c.open_period_one hp c.hw).mp hm)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] at he
  exact hr he

theorem m_one_iff (hp : c.p.Coprime c.s) :
    c.m = 1 ↔ ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d :=
  ⟨c.m_one_not_nonresonant hp,c.resonance_m⟩

#print axioms XXZ.StringsIX.Resonance.Model.open_period_one
#print axioms XXZ.StringsIX.Resonance.Model.m_one_not_nonresonant
#print axioms XXZ.StringsIX.Resonance.Model.m_one_iff
end XXZ.StringsIX.Resonance.Model
end
