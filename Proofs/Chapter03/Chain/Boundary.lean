import Weights
import One
import RealPart

/-! Real free-end data in the product-space realization, thermal/03_gibbs.tex:44–48.
Both weights are extended by zero on inadmissible sites. Pointwise evaluations
used below take place at atoms of mass one. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

def leftWeight (b z : ℝ) (s : Triple) : ℝ :=
  if s.1 = empty ∧ legal s then
    b ^ s.2.1.events.length * Real.exp (if s.2.2 then z else 0)
  else 0

theorem leftWeight_nonneg (b z : ℝ) (s : Triple) : 0 ≤ leftWeight b z s := by
  unfold leftWeight
  split
  · exact mul_nonneg ((even_events s.2.1.balanced).pow_nonneg b) (Real.exp_pos _).le
  · exact le_rfl

theorem leftWeight_base (b z : ℝ) (n : Bool) :
    leftWeight b z (base n) = Real.exp (if n then z else 0) := by
  rw [leftWeight, ite_eq_left ⟨rfl, legal_base n⟩]
  cases n <;> simp [base,empty]

/-- The left weight can be read off from the slice at an empty site
with the interaction set to zero. -/
theorem leftWeight_memLp (b z : ℝ) : MemLp (leftWeight b z) 2 siteLaw := by
  have h := HilbertSchmidt.memLp_prod_mul
    (memLp_const (μ := pathMeasure) (p := 2) (1 : ℂ))
    (link_slice_memLp b 0 z (base false))
  have he : leftWeight b z = {s : Triple | s.1 = empty}.indicator
      (fun s : Triple => ‖(1 : ℂ) * link b 0 z (base false) (empty,s.2)‖) := by
    funext s
    by_cases hs : s.1 = empty
    · rw [indicator_of_mem hs, one_mul, ← Complex.ofReal_zero, link_rate, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (rate_nonneg _ _ _ _ _)]
      rw [show (empty,s.2) = s by rw [← hs]]
      simp [leftWeight, hs, rate, legal_base]
    · rw [indicator_of_notMem hs]
      simp [leftWeight,hs]
  rw [he]
  have hm : MeasurableSet {s : Triple | s.1 = empty} :=
    measurable_fst (measurableSet_singleton empty)
  exact h.norm.indicator hm.nullMeasurableSet

def leftReal (b z : ℝ) : RSpace := (leftWeight_memLp b z).toLp _

theorem leftReal_ae (b z : ℝ) : ⇑(leftReal b z) =ᵐ[siteLaw] leftWeight b z :=
  (leftWeight_memLp b z).coeFn_toLp

def leftEnd (b z : ℝ) : H →L[ℂ] ℂ :=
  innerSL ℂ (RealPart.I siteLaw (leftReal b z))

theorem leftEnd_apply (b z : ℝ) (F : H) :
    leftEnd b z F = ∫ s, (leftWeight b z s : ℂ) * F s ∂siteLaw := by
  change inner ℂ (RealPart.I siteLaw (leftReal b z)) F = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [RealPart.I_ae (leftReal b z), leftReal_ae b z] with s hi hs
  rw [RCLike.inner_apply', hi, hs, Complex.conj_ofReal]

theorem leftEnd_real (b z : ℝ) (u : RSpace) :
    leftEnd b z (RealPart.I siteLaw u) = ((∫ s, leftWeight b z s * u s ∂siteLaw : ℝ) : ℂ) := by
  rw [leftEnd_apply, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [RealPart.I_ae u] with s hs
  rw [hs, Complex.ofReal_mul]

theorem leftEnd_pos (b z : ℝ) {u : RSpace} (hu : 0 ≤ u) (ha : 0 < u (base false)) :
    0 < (leftEnd b z (RealPart.I siteLaw u)).re := by
  rw [leftEnd_real, Complex.ofReal_re]
  have hn : 0 ≤ᵐ[siteLaw] (fun s => leftWeight b z s * u s) := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr hu] with s hs
    exact mul_nonneg (leftWeight_nonneg _ _ _) hs
  have hi : Integrable (fun s => leftWeight b z s * u s) siteLaw :=
    (leftWeight_memLp b z).integrable_mul (Lp.memLp u)
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  have hm : 0 < siteLaw {base false} := by rw [mass_base]; exact one_pos
  apply hm.trans_le
  apply measure_mono
  apply singleton_subset_iff.mpr
  change leftWeight b z (base false) * u (base false) ≠ 0
  rw [leftWeight_base]
  exact (mul_pos (Real.exp_pos _) ha).ne'

theorem leftEnd_ne (b z : ℝ) {u : RSpace} (hu : 0 ≤ u) (ha : 0 < u (base false)) :
    leftEnd b z (RealPart.I siteLaw u) ≠ 0 := by
  intro h
  have hp := leftEnd_pos b z hu ha
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl _) hp

def rightWeight : Triple → ℝ :=
  {s : Triple | legal s ∧ s.2.1 = empty}.indicator (fun _ => 1)

theorem rightWeight_memLp : MemLp rightWeight 2 siteLaw := by
  have hm : MeasurableSet {s : Triple | legal s ∧ s.2.1 = empty} :=
    legal_measurable.inter (measurable_snd.fst (measurableSet_singleton empty))
  exact (memLp_const (1 : ℝ)).indicator hm.nullMeasurableSet

def rightReal : RSpace := rightWeight_memLp.toLp _

theorem rightReal_ae : ⇑rightReal =ᵐ[siteLaw] rightWeight := rightWeight_memLp.coeFn_toLp

theorem rightReal_support : ∀ᵐ s ∂siteLaw, ¬ legal s → rightReal s = 0 := by
  filter_upwards [rightReal_ae] with s hs
  intro h
  simp [hs,rightWeight,h]

theorem rightReal_nonneg : 0 ≤ rightReal := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [rightReal_ae] with s hs
  simp only [hs,rightWeight,Pi.zero_apply,indicator]
  split <;> simp

theorem rightReal_base (n : Bool) : rightReal (base n) = 1 := by
  have he : rightReal (base n) = rightWeight (base n) := at_atom (mass_base n) rightReal_ae
  rw [he, rightWeight, indicator_of_mem (show legal (base n) ∧ (base n).2.1 = empty from
    ⟨legal_base n, rfl⟩)]

theorem rightReal_ge_atom (n : Bool) : deltaPath n ≤ rightReal := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [deltaPath_ae n, (Lp.coeFn_nonneg _).mpr rightReal_nonneg] with s hs hp
  rw [hs,unitPath]
  by_cases h : s = base n
  · subst s
    rw [indicator_of_mem (mem_singleton _),rightReal_base]
  · rw [indicator_of_notMem h]
    exact hp

theorem rightReal_ne : rightReal ≠ 0 := by
  intro h
  exact deltaPath_ne false (le_antisymm ((rightReal_ge_atom false).trans_eq h) (deltaPath_pos _))

def rightEnd : H := RealPart.I siteLaw rightReal

theorem rightEnd_ae : ⇑rightEnd =ᵐ[siteLaw] fun s => (rightWeight s : ℂ) := by
  filter_upwards [RealPart.I_ae rightReal, rightReal_ae] with s hi hs
  exact hi.trans (congrArg Complex.ofReal hs)

theorem rightEnd_ne : rightEnd ≠ 0 := RealPart.I_ne_zero rightReal_ne

theorem rightEnd_pair {φ : StrongDual ℝ RSpace}
    (hφ : ∀ u : RSpace, 0 ≤ u → u ≠ 0 → (∀ᵐ s ∂siteLaw, ¬ legal s → u s = 0) → 0 < φ u) :
    RealPart.extend φ rightEnd ≠ 0 := by
  rw [rightEnd, RealPart.extend_I]
  exact Complex.ofReal_ne_zero.mpr
    (hφ rightReal rightReal_nonneg rightReal_ne rightReal_support).ne'

/-- Positivity on either one of the two atoms also suffices. -/
theorem rightEnd_pair_of_atom {φ : StrongDual ℝ RSpace} (hφ : Monotone φ)
    (n : Bool) (ha : 0 < φ (deltaPath n)) : RealPart.extend φ rightEnd ≠ 0 := by
  rw [rightEnd, RealPart.extend_I]
  exact Complex.ofReal_ne_zero.mpr (ha.trans_le (hφ (rightReal_ge_atom n))).ne'

/-- For a single site both records are empty. The two occupations contribute
1 and exp z, before restoring the common factor exp (−z/2). -/
theorem one_site_ends (b z : ℝ) : leftEnd b z rightEnd = 1 + (Real.exp z : ℂ) := by
  have he : (fun s => leftWeight b z s * rightReal s) =ᵐ[siteLaw]
      (fun s => unitPath false s + Real.exp z * unitPath true s) := by
    filter_upwards [rightReal_ae] with s hs
    rw [hs]
    by_cases h₁ : s.1 = empty
    · by_cases h₂ : s.2.1 = empty
      · have hh : s = base s.2.2 := Prod.ext h₁ (Prod.ext h₂ rfl)
        obtain ⟨n,rfl⟩ : ∃ n, s = base n := ⟨_,hh⟩
        rw [leftWeight_base, rightWeight,
          indicator_of_mem (show legal (base n) ∧ (base n).2.1 = empty from ⟨legal_base n,rfl⟩)]
        cases n <;> simp [unitPath,base]
      · have hne (n : Bool) : s ≠ base n := fun h => h₂ (h ▸ rfl)
        simp [rightWeight,h₂,unitPath,hne]
    · have hne (n : Bool) : s ≠ base n := fun h => h₁ (h ▸ rfl)
      simp [leftWeight,h₁,unitPath,hne]
  have hi (n : Bool) : Integrable (unitPath n) siteLaw := (unitPath_mem n).integrable
    (by norm_num)
  have hI (n : Bool) : (∫ s, unitPath n s ∂siteLaw) = 1 := by
    rw [unitPath, integral_indicator (measurableSet_singleton _), integral_singleton]
    simp [measureReal_def, mass_base]
  rw [rightEnd, leftEnd_real, integral_congr_ae he, integral_add (hi false)
    ((hi true).const_mul _), integral_const_mul, hI, hI, mul_one, Complex.ofReal_add,
    Complex.ofReal_one]

end XXZ.AnnalsGibbs.Original
end
