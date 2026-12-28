import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNRow
import AFRUCycle
import Bridge.StepsRate
import AFNWeights

set_option maxHeartbeats 1150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit

open Inversion.Reorder.Fusion.Selection (Fixed periodic_levels)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.Resonance.Opp (twistW)
open StringsIX.Resonance.Opp.General (stripProduct strip_off residual residual_action open_bound periodic_bound
  start_local_bounds strip_difference stripFactor stripDen BothBounds)
variable {M : ℕ} {ph : Bool} {t δ : ℝ}

/-- The shift derivative is uniformly O(L) on a compact subset with
both end fields bounded or with arbitrary real twist. -/
theorem plane_residual (per : Bool) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Twisted.domain ph δ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a g : ℝ, Allowed per β a g → ∀ w ∈ K,
      ∀ L : ℕ, 1 ≤ L → ‖residual per (M+1) L t a g (Twisted.start M t w) 0‖ ≤ C * L := by
  obtain ⟨B,H⟩ := compact_const hK
    (P:=fun B w => BothBounds (M+1) (Line.anisotropy t) (Twisted.start M t w) B B)
    (fun _ _ _ h h' => ⟨fun r i j n => (h'.1 r i j n).trans h,fun r i j n =>
      (h'.2 r i j n).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩)
    (fun v hv => by
      obtain ⟨R,D,_,_,h⟩ := start_local_bounds (hKU hv) hp hd
      refine ⟨max R D,h.mono fun w hw => ⟨fun r i j n =>
        (hw.1 r i j n).trans (le_max_left _ _), fun r i j n =>
        (hw.2 r i j n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))⟩⟩)
  cases per
  · let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let X := K × (Set.Icc (-β) β) × (Set.Icc (-β) β)
    obtain ⟨W,_,hw⟩ := EndWeights.plane_bound (α:=t)
      (a:=fun p : X => p.2.1) (g:=fun p : X => p.2.2)
      (V:=fun p : X => Twisted.start M t p.1)
      (by unfold X; fun_prop) (by unfold X; fun_prop)
      ((Twisted.start_continuous M t).comp (continuous_subtype_val.comp continuous_fst))
      (fun p => strip_off (hKU p.1.2).1 M t) (M+1)
    refine ⟨|∑ _ : Inversion.Reorder.Terms (M+1) (M+1), (W*(B*B) + W*(B*B + B*B))|,
      abs_nonneg _,fun a g ha w h L hL => ?_⟩
    have hB := (norm_nonneg _).trans ((H w h).1 false (0,0) (0,0) 0)
    have h' := hw (⟨w,h⟩,⟨a,abs_le.mp (ha rfl).1⟩,⟨g,abs_le.mp (ha rfl).2⟩)
    exact (open_bound (Twisted.sinh_ne hp) (strip_off (hKU h).1 M t) (H w h)
      hB hB h' hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
  · refine ⟨|∑ _ : Aux (M+1), B|,abs_nonneg _,fun a g _ w h L _ => ?_⟩
    have h' := periodic_bound (H w h) a g L
    simp only [twistW,Twisted.weight,norm_mul,norm_inv,norm_pow,Twisted.norm_twist,
      one_pow,inv_one,one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))

theorem plane_difference (per : Bool) (β : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ Twisted.domain ph δ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ w ∈ K, ∀ L (x : Vec per t a g L),
      ‖StringsIX.SplitIX.difference (scale per L) (stripFactor per M L t a g (x.f x.i) 0)
        (stripFactor per M L t a g (x.f x.i) 1) (stripDen per M L t a g) w‖ ≤ C := by
  obtain ⟨C,hC,H⟩ := plane_residual per β hK hKU hp hd
  refine ⟨C,fun a g ha w h L x => ?_⟩
  have hn := Twisted.sinh_ne hp
  have hw := (hKU h).1
  have h2 := H a g ha w h
  rw [strip_difference hw (x.fixed.analytic x.i), norm_div, Complex.norm_real]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h3 : scale per 0 = 0 := by cases per <;> simp [scale]
    rw [h3, norm_zero, div_zero]; exact hC
  have he := residual_action hn (strip_off hw M t) x.fixed (M+1) x.i 0
  simp only [mul_zero, zero_mul, sub_zero] at he
  have h3 := Inversion.eigen_bound (P := op (residual per (M+1) L t a g (Twisted.start M t w) 0)) (lift_unit (spinBasis x.V) x.i)
    (congrArg (WithLp.toLp 2) he) ((norm_op _).le.trans (h2 L hL))
  have h4 : (L:ℝ) ≤ ‖scale per L‖ := by
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    cases per
    · change (L:ℝ) ≤ ‖2 * (L:ℝ)‖
      rw [Real.norm_of_nonneg (by linarith)]; linarith
    · change (L:ℝ) ≤ ‖(L:ℝ)‖
      rw [Real.norm_of_nonneg h5]
  have h5 : (0:ℝ) < L := by exact_mod_cast hL
  rw [div_le_iff₀ (h5.trans_le h4)]
  exact h3.trans (mul_le_mul_of_nonneg_left h4 hC)

#print axioms plane_residual
#print axioms plane_difference
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
