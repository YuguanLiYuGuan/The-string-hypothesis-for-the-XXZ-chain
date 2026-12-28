import AFRUEnds
/-! Simultaneous compact estimates for both end fields and the spectral variable. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 450000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Finset
open Q.Generic.ABA
open Step61.Site.Fusion

variable {T : Type} [TopologicalSpace T] {a g : T → ℝ} {V : T → ℂ}

namespace EndWeights

theorem all_terms {J : Type} [Fintype J] [CompactSpace T]
    {F : T → J → ℂ} (h : ∀ j, Continuous fun t => F t j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t j, ‖F t j‖ ≤ C := by
  have hc : Continuous fun t => ∑ j, ‖F t j‖ :=
    continuous_finsetSum _ fun j _ => (h j).norm
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,le_max_right _ _, fun t j => ?_⟩
  exact (single_le_sum (f:=fun j => ‖F t j‖) (fun _ _ => norm_nonneg _)
    (mem_univ j)).trans ((Real.le_norm_self _).trans ((hC t (Set.mem_univ t)).trans
      (le_max_left _ _)))

theorem rat_factor [CompactSpace T] (ha : Continuous a) (hg : Continuous g)
    (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0) (M N m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (s : Terms M N), ‖(RatEnds.mk (a t) (g t)).factor m (V t) s‖ ≤ C := by
  obtain ⟨hc,hw⟩ := rat ha hg hV hv
  let e : T → RatEnds := fun t => RatEnds.mk (a t) (g t)
  apply all_terms
  rintro ⟨i,j,k,l,q,p⟩
  have hn (t : T) := mul_ne_zero ((e t).coeff_ne (hv t) 0) ((e t).coeff_ne (hv t) (m+1))
  exact ((((hc 0).mul (hc (m+1))).inv₀ hn).mul (hw 1 M i j) |>.mul
    (hw 0 N k l)).mul (Inversion.Reorder.Linear.coeff_continuous hV hv j l (i,k) q p)

theorem plane_family {α : ℝ} (ht : Complex.sinh (Complex.I * α) ≠ 0)
    (ha : Continuous a) (hg : Continuous g) (hV : Continuous V)
    (hv : ∀ t, (V t).re ≠ 0) (M N D : ℕ) :
    Data.Family (fun t => (Ends.mk α (a t) (g t)).data M N D (V t)) := by
  let e : T → Ends := fun t => Ends.mk α (a t) (g t)
  obtain ⟨hc,hw⟩ := plane α ha hg hV hv
  have hf (t : T) := (e t).family _ hV hv ht M N D
  refine ⟨fun t => (hf t).valid t,continuous_const (y:=Complex.I*α),hV,?_,fun t => (hf t).ne t,?_,
    hw 1 M,hw 0 N⟩
  · simp only [Ends.data,Ends.η,Spin.scalar,Spin.S]
    fun_prop
  · exact ((hc 0).mul (hc D)).inv₀
      fun t => mul_ne_zero ((e t).coeff_ne (hv t) _) ((e t).coeff_ne (hv t) _)


theorem sine_family {α : ℝ} (ht : 0 < α)
    (ha : Continuous a) (hg : Continuous g) (hV : Continuous V)
    (hv : ∀ t, Real.sin (2*(V t).im) ≠ 0) (M N D : ℕ) :
    Sine.Family (fun t => (SineEnds.mk α (a t) (g t)).data M N D (V t)) := by
  let e : T → SineEnds := fun t => SineEnds.mk α (a t) (g t)
  obtain ⟨hc,hw⟩ := sine α ha hg hV hv
  have hf (t : T) := (e t).family _ hV hv ht M N D
  refine ⟨fun t => (hf t).valid t,continuous_const (y:=(α:ℂ)),hV,?_,fun t => (hf t).ne t,?_,
    hw 1 M,hw 0 N⟩
  · simp only [SineEnds.data,SineEnds.η,Spin.scalar,Spin.S]
    fun_prop
  · exact ((hc 0).mul (hc D)).inv₀
      fun t => mul_ne_zero ((e t).coeff_ne (hv t) _) ((e t).coeff_ne (hv t) _)

theorem short_bound [CompactSpace T] (α : ℝ) (ha : Continuous a) (hg : Continuous g)
    (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (s : Fin (M+1) × Fin (M+1)),
      ‖(Ends.mk α (a t) (g t)).short M (V t) s.1 s.2‖ ≤ C := by
  obtain ⟨hc,hw⟩ := plane α ha hg hV hv
  apply all_terms
  intro s
  exact ((hc 0).inv₀ (fun t => (Ends.mk α (a t) (g t)).coeff_ne (hv t) 0)).mul (hw 1 M s.1 s.2)

#print axioms all_terms
#print axioms rat_factor
#print axioms plane_family
#print axioms sine_family
#print axioms short_bound
end EndWeights
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
