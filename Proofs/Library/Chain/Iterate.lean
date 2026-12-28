import Kernel

/-! Fubini for two consecutive steps. The intermediate Boolean is counted once.
No interchange is made until the corresponding weighted slice is integrable. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

theorem bool_split (f : Record × Bool → ℂ) (hm : Measurable f)
    (h : ∀ l, Integrable (fun D => f (D,l)) pathMeasure) :
    (∫ p, f p ∂tailLaw) = (∫ D, f (D,false) ∂pathMeasure) +
      (∫ D, f (D,true) ∂pathMeasure) := by
  have hf : Integrable f tailLaw := (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall h, Integrable.of_finite⟩
  rw [integral_prod_symm _ hf, integral_count, Fintype.sum_bool, add_comm]

theorem step_slice (b Δ w : ℂ) (s : Triple) (l : Bool) :
    MemLp (fun t => stepTerm b Δ w l (s,t)) 2 siteLaw := by
  have hm : Measurable (fun t => stepTerm b Δ w l (s,t)) := (step_measurable b Δ w l).comp (measurable_const.prodMk
    (measurable_id : Measurable (id : Triple → Triple)))
  exact ((endWeight_L2 b).norm.const_mul (cost b Δ w ^ 2)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => step_bound b Δ w l (s,t))

theorem twoStep_integral (b Δ w : ℂ) (F : H) (s : Triple) :
    (∫ t, kernel b Δ w (s,t) * F t ∂siteLaw) =
    ∫ p : Record × Bool, link b Δ w s (s.2.1,p) *
      (∫ q : Record × Bool, link b Δ w (s.2.1,p) (p.1,q) * F (p.1,q) ∂tailLaw) ∂tailLaw := by
  let f (p : Record × Bool) := link b Δ w s (s.2.1,p) *
      (∫ q : Record × Bool, link b Δ w (s.2.1,p) (p.1,q) * F (p.1,q) ∂tailLaw)
  have hi (l : Bool) : Integrable (fun t => stepTerm b Δ w l (s,t) * F t) siteLaw :=
    (step_slice b Δ w s l).integrable_mul (Lp.memLp F)
  have he (l : Bool) (D : Record) :
      (∫ q, stepTerm b Δ w l (s,(D,q)) * F (D,q) ∂tailLaw) = f (D,l) := by
    simp only [stepTerm, middle, mul_assoc, integral_const_mul, f]
  have hf (l : Bool) : Integrable (fun D => f (D,l)) pathMeasure := by
    simp_rw [← he l]
    exact (hi l).integral_prod_left
  have hm : Measurable f := by
    have ms : Measurable (fun p : Record × Bool => (s.2.1,p)) :=
      measurable_const.prodMk measurable_id
    have mt : Measurable (fun p : (Record × Bool) × (Record × Bool) => (p.1.1,p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have mi := ((link_measurable b Δ w).comp ((ms.comp measurable_fst).prodMk mt)).mul
      ((Lp.stronglyMeasurable F).measurable.comp mt)
    exact ((link_measurable b Δ w).comp (measurable_const.prodMk ms)).mul
      (mi.stronglyMeasurable.integral_prod_right' (ν := tailLaw)).measurable
  have hfs := bool_split f hm hf
  simp only [kernel, add_mul]
  rw [integral_add (hi false) (hi true), integral_prod _ (hi false), integral_prod _ (hi true)]
  simp_rw [he]
  exact hfs.symm

end XXZ.AnnalsGibbs.Original
