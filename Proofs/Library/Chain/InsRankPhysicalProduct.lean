import InsRankPhysicalTrace
import InsLocalWord

/-! Integrate the physical block together with both exterior sites.
The joint absolute integral permits Fubini for the unrestricted records
and the two balanced triples. No factorization of spin traces is assumed. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 1050000
variable {d e : ℕ} {F : H} {f g : Triple → ℂ}

def sampleLaw (d : ℕ) : Measure (Sample d) :=
  (siteLaw.prod siteLaw).prod (interiorLaw d)

def weightedTerm (Δ : ℝ) (w : Params) (X : Physical d) (g f : Triple → ℂ)
    (x : Bits d) (a : Sample d) : ℂ :=
  g a.1.1 * f a.1.2 * term (physical d) X w.1 w.2 Δ x a

theorem weightedTerm_integrable (Δ : ℝ) (w : Params) (X : Physical d)
    (hg : MemLp g 2 siteLaw) (hf : MemLp f 2 siteLaw) (x : Bits d) :
    Integrable (weightedTerm Δ w X g f x) (sampleLaw d) := by
  let W (p : Triple × Triple) := g p.1 * f p.2
  have hW : MemLp W 2 (siteLaw.prod siteLaw) := HilbertSchmidt.memLp_prod_mul hg hf
  let c := factor d ‖w.1‖ (‖w.2‖ + ‖w.1 * (Δ:ℂ)‖) X
  have hc : 0 ≤ c := by unfold c factor; positivity
  have hi := hW.norm.integrable_mul ((exterior_L2 ‖w.1‖).const_mul c)
  have hm : AEStronglyMeasurable (weightedTerm Δ w X g f x) (sampleLaw d) :=
    hW.aestronglyMeasurable.comp_fst.mul
      (term_measurable (physical d) X w.1 w.2 Δ x).aestronglyMeasurable
  refine ⟨hm,?_⟩
  rw [hasFiniteIntegral_def,sampleLaw,lintegral_prod _ hm.aemeasurable.eNorm]
  refine lt_of_le_of_lt (lintegral_mono ?_) hi.hasFiniteIntegral
  intro p
  change (∫⁻ B, ‖W p * term (physical d) X w.1 w.2 Δ x (p,B)‖ₑ ∂interiorLaw d) ≤
    ‖‖W p‖ * (c * exterior ‖w.1‖ p)‖ₑ
  have hn : 0 ≤ c * exterior ‖w.1‖ p := by unfold exterior; positivity
  rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) hn),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  simp_rw [eNorm_mul]
  rw [lintegral_const_mul' ‖W p‖ₑ _ eNorm_ne_top]
  refine mul_le_mul_right ?_ _
  exact (Finset.single_le_sum (f := fun y =>
    ∫⁻ B, ‖term (physical d) X w.1 w.2 Δ y (p,B)‖ₑ ∂interiorLaw d)
    (fun _ _ => zero_le) (Finset.mem_univ x)).trans
      (absolute_bound (physical d) X le_rfl le_rfl p)

def weightedBlock (Δ : ℝ) (w : Params) (X : Physical d) (g f : Triple → ℂ)
    (a : Sample d) : ℂ := ∑ x, weightedTerm Δ w X g f x a

theorem weightedBlock_integrable (Δ : ℝ) (w : Params) (X : Physical d)
    (hg : MemLp g 2 siteLaw) (hf : MemLp f 2 siteLaw) :
    Integrable (weightedBlock Δ w X g f) (sampleLaw d) :=
  integrable_finsetSum _ fun x _ => weightedTerm_integrable Δ w X hg hf x

theorem weightedBlock_product (hd : 0 < d) (Δ : ℝ) (w : Params) (X : Physical d)
    (g f : Triple → ℂ) (a : Sample d) :
    weightedBlock Δ w X g f a =
      ∑ x, g a.1.1 * f a.1.2 * (X x ((physical d).output x a) *
        ∏ i : Fin (d+1), hopWeight w.1 w.2 Δ (node x a i.val) (node x a (i.val+1))) := by
  simp only [weightedBlock,weightedTerm,term_eq_prod hd]

theorem weightedBlock_slice (Δ : ℝ) (w : Params) (X : Physical d)
    (g f : Triple → ℂ) (p : Triple × Triple) :
    (∫ B, weightedBlock Δ w X g f (p,B) ∂interiorLaw d) =
      g p.1 * (kernel (physical d) X w.1 w.2 Δ p * f p.2) := by
  have hi (x : Bits d) :
      Integrable (fun B => weightedTerm Δ w X g f x (p,B)) (interiorLaw d) :=
    (term_integrable (physical d) X w.1 w.2 Δ x p).const_mul (g p.1 * f p.2)
  rw [show (fun B => weightedBlock Δ w X g f (p,B)) =
    (fun B => ∑ x, weightedTerm Δ w X g f x (p,B)) by rfl,
    integral_finsetSum _ (fun x _ => hi x)]
  simp only [weightedTerm,integral_const_mul,kernel,← Finset.mul_sum]
  ring

theorem weightedBlock_integral (Δ : ℝ) (w : Params) (p : ℕ) (X : Physical d)
    (hf : ⇑F =ᵐ[siteLaw] f) :
    pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X F)) =
      ∫ a, weightedBlock Δ w X (leftDensity Δ w p) f a ∂sampleLaw d := by
  have hi := weightedBlock_integrable Δ w X (leftDensity_memLp Δ w p)
    ((memLp_congr_ae hf).mp (Lp.memLp F))
  rw [block_integral Δ w p X hf,sampleLaw,integral_prod _ hi]
  simp only [weightedBlock_slice]

theorem one_sample_integral (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical d) :
    let n := p+(d+1)+q
    physicalOne Δ w p q X = pref w n *
      (∫ a, weightedBlock Δ w X (leftDensity Δ w p) (rightDensity Δ w q) a ∂sampleLaw d) /
      matrixPairZ Δ (n+1) w := by
  intro n
  rw [physicalOne, one, weightedBlock_integral Δ w p X (rightDensity_ae Δ w q), normalize]

theorem two_sample_integral (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical d) (Y : Physical e) :
    let n := p+(d+1)+m+(e+1)+q
    physicalTwo Δ w p m q X Y = pref w n *
      (∫ a, weightedBlock Δ w X (leftDensity Δ w p) (afterBlock Δ w m q Y) a ∂sampleLaw d) /
      matrixPairZ Δ (n+1) w := by
  intro n
  rw [physicalTwo, two, weightedBlock_integral Δ w p X (afterBlock_ae Δ w m q Y), normalize]

#print axioms one_sample_integral
#print axioms two_sample_integral
#print axioms weightedTerm_integrable
#print axioms weightedBlock_product
#print axioms weightedBlock_integral
end XXZ.AnnalsGibbs.Original.Insertion
end
