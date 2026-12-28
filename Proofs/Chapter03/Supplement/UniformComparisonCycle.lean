import AFRUPlane
import AFRUFamily
/-! The cycle at a terminal level, including the uniform compact
comparison between the product and the short observable. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 350000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Coeff Fixed periodic_levels open_levels)
open Step61.Site.Fusion.Spin.MetricForm
open Product.PassNorm Product.ScalarQuotient
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Twisted

variable {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
  {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2)

/-- The terminal cycle identity extends to all points off the imaginary
axis, including any zeros of the sampled Baxter polynomial. -/
theorem open_cycle_at {m : ℕ → ℕ} {V : Ends.Bases m} {f : Ends.Values m}
    {q M : ℕ} (e : Inversion.Reorder.Fusion.Ends) (hη : Complex.sinh e.η ≠ 0) (h : e.Lines V f)
    (hp : ((M+2:ℕ):ℝ) * e.α = q*π) (L : ℕ) (i : Sector L (m L)) {v : ℂ} (hv : v.re ≠ 0) :
    e.P L (M+2) (f L i) v =
      (1+1*e.X L M (f L i) v) * (1 + (e.coeff v 0 / e.coeff v (M+2)) * (1*e.X L M (f L i) v)) := by
  let U := {z : ℂ | z.re ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun Complex.continuous_re continuous_const
  have ht : ∀ z ∈ U, z.re ≠ 0 := fun _ hz => hz
  have hn (z : U) : z.val.re ≠ 0 := z.property
  have hc : Continuous (fun z : U => z.val) := continuous_subtype_val
  obtain ⟨c,hq⟩ := (h L i).2.2
  have hd := e.cycle (M:=M) hp ho ht (h L i).1 hq
    (fun v h' j _ n _ => e.full_step h' L j n)
  have hh := e.family _ hc hn hη (M+1) (M+1) (M+2)
  have hr := (e.coeff_continuous _ hc hn 0).div (e.coeff_continuous _ hc hn (M+2))
    (fun z => e.coeff_ne (hn z) _)
  exact (Data.cycle_dense (d:=fun z : U => e.data (M+1) (M+1) (M+2) z)
    (P:=U.domRestrict (e.P L (M+2) (f L i))) (X:=U.domRestrict (e.X L M (f L i)))
    (r:=fun z => e.coeff z 0 / e.coeff z (M+2)) (one_pow _) hd (hh.apply _)
    (e.P_holomorphic ht (h L i).2.1 L (M+2)).continuousOn.domRestrict
    (e.X_holomorphic ht (h L i).2.1 L M).continuousOn.domRestrict hr ⟨v,hv⟩).2

theorem mean_sup_le_of_norm {I : Type} [MeasurableSpace I] {μ : Measure I}
    {E : Set ℂ} {F G : I → ℂ → ℂ} {A B : ℝ} (ha : 0 ≤ A)
    (h : ∀ i ζ, ζ ∈ E → ‖F i ζ‖ ≤ A*‖G i ζ‖)
    (hg : ∫⁻ i, (⨆ ζ : E, ‖G i ζ‖ₑ) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ i, (⨆ ζ : E, ‖F i ζ‖ₑ) ∂μ ≤ ENNReal.ofReal (A*B) := by
  rw [ENNReal.ofReal_mul ha]
  refine le_trans ?_ (mul_le_mul_right hg _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro i
  dsimp only
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun ζ => ?_
  have h' := ENNReal.ofReal_le_ofReal (h i ζ ζ.property)
  rw [ENNReal.ofReal_mul ha, ofReal_norm, ofReal_norm] at h'
  exact h'


include hK h0 h1 in
theorem cycle_comparison {j q : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
    (hcyc : (dimR α j:ℝ)*(π*α) = q*π) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ A : ℝ, 0 < A ∧ ∀ a g : ℝ, |a| ≤ β → |g| ≤ β →
      ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Ends.Values m),
      (∀ L, Joint false L (m L) (π*α) a g (V L) (f L)) →
      ∀ L i ζ, ζ ∈ K →
      ‖pD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
         (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ - 1‖ ≤
       A * ‖cD (ends false a g) Complex.sinh Complex.cosh ((π*α : ℝ)*Complex.I)
         (π*α) (Ang.phD α j) (dimR α j) L (f L i) ζ‖ := by
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨W, hw, hk, hs⟩ := exists_compact_between hK (offLines_open _ isClosed_singleton) hKU
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let l : Boxes β W → ℝ := fun s => s.2.1.val
  let g₀ : Boxes β W → ℝ := fun s => s.2.2.val
  have hl : Continuous l := by unfold l; fun_prop
  have hg₀ : Continuous g₀ := by unfold g₀; fun_prop
  let v := fun s : Boxes β W => rowShift M α j s.1.val
  let r := fun s : Boxes β W => 2*(v s).re
  let y := fun s : Boxes β W => Twisted.height M (parityD α j) (π*α) (v s)
  have hv : Continuous v := by unfold v; exact (rowShift_continuous M j α).comp (by fun_prop)
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hn (s : Boxes β W) : r s ≠ 0 := mul_ne_zero two_ne_zero (rowShift_mem (M:=M) (hs s.1.property)).1
  have had (s : Boxes β W) : Admissible (M+1) (parityD α j) (π*α) (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (rowShift_mem (M:=M) (hs s.1.property)).2
  have hrec (s : Boxes β W) : Line.point (M+1) (parityD α j) (π*α) (r s) (y s) = v s :=
    Twisted.recover_point _ _ _ _
  have hne (s : Boxes β W) : (v s).re ≠ 0 := (rowShift_mem (M:=M) (hs s.1.property)).1
  have hη : Complex.sinh (Complex.I * ((π*α : ℝ) : ℂ)) ≠ 0 := Twisted.sinh_ne hp
  let e (s : Boxes β W) := Ends.mk (π*α) (l s) (g₀ s)
  have hfamily := EndWeights.plane_family hη hl hg₀ hv hne (M+1) (M+1) (M+2)
  obtain ⟨D,hD⟩ := interior_product hfamily (fun _ => rfl)
    (continuous_const (y:=π*α)) hr hy had hn (fun s => (e s).coordinates)
    (fun s => (hrec s).symm)
  obtain ⟨hc,_⟩ := EndWeights.plane (π*α) hl hg₀ hv hne
  have hratio := (hc 0).div (hc (M+2)) (fun s => (e s).coeff_ne (hne s) _)
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hratio.continuousOn
  refine ⟨max (2+D+3*R) 1, zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro a g ha hg m V f h L i ζ hζ
  let s : Boxes β W := (⟨ζ,interior_subset (hk hζ)⟩,⟨a,abs_le.mp ha⟩,⟨g,abs_le.mp hg⟩)
  choose Q hQ using fun k => (h k).fixed
  have hB := open_levels (t:=π*α) hη hQ
  rw [hM] at hcyc
  have hp' := open_cycle_at (M:=M) (q:=q) (e s) hη hB.1 hcyc L i (hne s)
  have ht := (e s).matrix_action (M:=M) (hne s) (hB.1 L i).1
  have hbd := eigen_bound (lift_unit (Selection.lifted V L) i) ht ((norm_op _).trans_le (hD s L))
  have hle := cycle_estimate hp' (norm_one : ‖(1:ℂ)‖ = 1) hbd (hR s (Set.mem_univ s))
  rw [pD_rowShift hM (h L),cD_rowShift hM (h L)]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

#print axioms open_cycle_at
#print axioms mean_sup_le_of_norm
#print axioms cycle_comparison
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
