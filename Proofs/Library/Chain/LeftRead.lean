import ComplexTrace

/-! Evaluation at the empty triple of occupation zero is a continuous
linear functional on the product L² space. Its singleton has mass one.
A single step with no interaction fixes the incoming record to be empty
and gives the entire left boundary in the field variable.
Uses Mathlib 4.36.0, L2.inner_def, integral_prod and integral_singleton
(leanprover-community/mathlib4, fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0). -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

def readBase : H →L[ℂ] ℂ :=
  innerSL ℂ (RealPart.I siteLaw (deltaPath false))

theorem readBase_apply (F : H) : readBase F = F (base false) := by
  change inner ℂ (RealPart.I siteLaw (deltaPath false)) F = _
  rw [L2.inner_def]
  calc
    _ = ∫ s, ({base false} : Set Triple).indicator F s ∂siteLaw := by
      apply integral_congr_ae
      filter_upwards [RealPart.I_ae (deltaPath false),deltaPath_ae false] with s hi hs
      rw [RCLike.inner_apply',hi,hs,Complex.conj_ofReal]
      by_cases h : s = base false <;> simp [unitPath,h]
    _ = _ := by
      rw [integral_indicator (measurableSet_singleton _),integral_singleton]
      simp [measureReal_def,mass_base]

theorem leftEnd_tail (b z : ℝ) (F : H) :
    leftEnd b z F =
      ∫ q : Record × Bool, (leftWeight b z (empty,q) : ℂ) * F (empty,q) ∂tailLaw := by
  let g (s : Triple) := (leftWeight b z s : ℂ) * F s
  have hi : Integrable g siteLaw :=
    ((leftWeight_memLp b z).ofReal (K := ℂ)).integrable_mul (Lp.memLp F)
  rw [leftEnd_apply,integral_prod g hi]
  have h0 (D : Record) (h : D ∉ ({empty} : Set Record)) :
      (∫ q, g (D,q) ∂tailLaw) = 0 := by
    have hd : D ≠ empty := h
    simp [g,leftWeight,hd]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,integral_singleton]
  simp only [measureReal_def,empty_mass,ENNReal.toReal_one,one_smul]
  rfl

theorem left_read (b : ℝ) (w : ℂ) :
    readBase.comp (oneStep b 0 w) = complexLeft b w := by
  ext1 F
  rw [ContinuousLinearMap.comp_apply,readBase_apply,
    at_atom (mass_base false) (oneStep_ae b 0 w F)]
  let c := 2 - Complex.exp w
  let d := Complex.exp w - 1
  have hi (a : ℝ) : Integrable
      (fun q : Record × Bool => (leftWeight b a (empty,q) : ℂ) * F (empty,q)) tailLaw :=
    at_atom empty_mass
      (((leftWeight_memLp b a).ofReal (K := ℂ)).integrable_mul (Lp.memLp F)).prod_right_ae
  change (∫ q : Record × Bool, link b 0 w (base false) (empty,q) * F (empty,q) ∂tailLaw) =
    c * leftEnd b 0 F + d * leftEnd b (Real.log 2) F
  rw [leftEnd_tail,leftEnd_tail,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi _).const_mul c) ((hi _).const_mul d)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  by_cases h : legal (empty,q)
  · cases hn : q.2 <;>
      simp [link,leftWeight,legal_base,h,hn,c,d,Real.exp_log (by norm_num : (0:ℝ) < 2)] <;>
      ring
  · simp [link,leftWeight,h]

end XXZ.AnnalsGibbs.Original
