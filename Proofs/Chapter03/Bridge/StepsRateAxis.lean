import Bridge.StepsRatePlane
import Bridge.StepsNormDerAxis

/-!
**The rate before (3.14)**, 04_inversion.tex:320-330, for the finite chains with Δ ≥ 1 and all D ≥ 2, in the form `RateDer` of
`StepsRatePlane.lean`:

  𝔼_M|p_D((B'/B - A'/A)/(2rL) - d_D(ζ; b, z_L))| ≤ CL^{-1/4}√(log L),

where 𝔼_M is the mean over the canonical Gibbs law of an orthonormal basis of joint eigenvectors in the sector N = M_L and z_L is
the field with p_z(b,z_L) = M_L/L - 1/2.

The order of the quantifiers: given Δ, D, the ends with their parameters, b, ε > 0 and the compact set K of the ζ, there is a
constant C such that the estimate holds for all sequences M_L with ε ≤ M_L/L ≤ 1-ε for all large L, all joint eigenbases in the
sectors N = M_L and the fields z_L.  For given ν in (0,1) one such ε serves for all sequences with M_L/L → ν (`density_window`),
and the fields z_L exist for all large L (`field_seq`).

* `der_rate_isotropic`: Δ = 1, ζ in a compact subset of |Im ζ| < 1, Re ζ ≠ 0, d_D = `dRat`.
* `der_rate_easyAxis`: Δ > 1, ζ in a compact subset of |Im ζ| < arcosh Δ, sin Re ζ ≠ 0, d_D = `dSin`.
* `pass_sinh`: (3.13) at Δ > 1 for the pass with the weight sinh.

The chains are periodic with a twist or open with two end fields, b is real.  There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Inversion.Reorder.Fusion
open Gibbs.Bond (liftVector lift_unit pressure)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale)
open AxPass (localF passR derR ringR lOpen rOpen Reg dRat dSin)

variable (per : Bool) (a g b : ℝ) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K)

/-- The two fields and the twist of `reducedD`. -/
theorem reducedD_eq (Δ : ℝ) (L : ℕ) : reducedD Δ per a g L =
    Gibbs.Bond.reduced Δ (if per then 0 else a) (if per then 0 else g) (if per then a else 0) per L := by
  cases per <;> rfl

/-! ### Δ = 1 -/

section Isotropic
variable (hKU : K ⊆ offLines 1 {0})

include hε hK hKU in
/-- The rate at Δ = 1 from a double row with regular coefficients. -/
theorem rate_rat_of_ring {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) {A : T → ℂ → ℂ → ℂ}
    (ha : ∀ t, Reg {v : ℂ | v.re ≠ 0} (A t))
    (hring : ∀ {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m},
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      ∀ L i ζ y, ζ ∈ offLines 1 {0} → ζ+y ∈ offLines 1 {0} → ζ-y ∈ offLines 1 {0} →
      (ringR per (localF id (M+1) Complex.I (Twisted.Linear.start M ζ)) (fun t => A t (Twisted.Linear.start M ζ)) l r L
        (2*1*y)).mulVec (liftVector (spinBasis (V L) i)).ofLp =
      (factorRat per M L a g (f L i) 1 (ζ+y) * factorRat per M L a g (f L i) 0 (ζ-y) / denRat per M L a g ζ) •
        (liftVector (spinBasis (V L) i)).ofLp) :
    ∃ C : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b 1) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbsD 1 per a g V b) 1 0 (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
        (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dRat b (s L) (M+2)) K C := by
  have hU := offLines_open 1 (isClosed_singleton (x := (0:ℝ)))
  have hW : IsOpen {v : ℂ | v.re ≠ 0} := isOpen_ne_fun Complex.continuous_re continuous_const
  obtain ⟨C, L₀, hL₀, H₁⟩ := ring_rate (H := fun ζ => localF id (M+1) Complex.I (Twisted.Linear.start M ζ))
    (a := fun ζ t => A t (Twisted.Linear.start M ζ)) (d := fun w ζ => dRat b w (M+2) ζ) hK b 1 (if per then 0 else a)
    (if per then 0 else g) (if per then a else 0) per hε per l r one_ne_zero
    (fun ζ _ => AxPass.localF_smooth (fun _ => analyticAt_id) _ _ _) (fun ζ hζ t => (ha t).diff _ (AxPass.lin_ne M (hKU hζ)))
    (fun ζ₀ h0 => by
      obtain ⟨C₁, h1⟩ := AxPass.local_rat M (hKU h0)
      obtain ⟨C₂, -, h2⟩ := AxPass.Reg.bounded ha hW (AxPass.lin_differentiable M).continuous.continuousAt
        (AxPass.lin_ne M (hKU h0))
      exact ⟨max C₁ C₂, by filter_upwards [h1, h2] with ζ k1 k2 using
        ⟨fun n i j => (k1 n i j).trans (le_max_left _ _), fun t => (k2 t).trans (le_max_right _ _)⟩⟩)
    (fun z => by
      obtain ⟨C, hC⟩ := pass_isotropic (D := M+2) (by omega) b z hK hKU
      refine ⟨C, hC.mono fun w hw ζ hζ L hL r i j => ?_⟩
      have h1 := hw ζ hζ L hL r i j
      have h2 : (ζ - ((M+2:ℕ):ℂ)*Complex.I)/2 = Twisted.Linear.start M ζ :=
        (AxPass.pt_strip M ζ).trans (AxPass.lin_start M ζ).symm
      dsimp only at h1
      rw [h2] at h1
      exact h1)
  refine ⟨C, fun m V f s _ hw hF hs => ?_⟩
  have he := levels_isotropic hF
  simp only [reducedD_eq] at he
  filter_upwards [he, hw, eventually_ge_atTop L₀, hs] with L h1 h2 h3 h4 ζ hζ
  have hf := fun i => AxPass.factors_rat per M L a g ((hF L).analytic i)
  have h5 := H₁ L h3 (m L) h2.1 h2.2 (s L) h4 (spinBasis (V L)) (levelsD 1 per a g V L) h1 ζ hζ
    (fun i => factorRat per M L a g (f L i) 0) (fun i => factorRat per M L a g (f L i) 1) (denRat per M L a g)
    (fun i => ((hf i).left ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ)))
    (fun i => ((hf i).right ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ))) fun i => by
      filter_upwards [AxPass.near_both hU (hKU hζ)] with y hy
      exact hring hF L i ζ y (hKU hζ) hy.1 hy.2
  refine lint_le _ (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h5)
  have e1 := (quot_wron_rat per M L a g (f L i) ζ).2 (scale per L)
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [(quot_wron_rat per M L a g (f L i) ζ).1, e1, ends_r per a g L, one_mul, prodRat_quot]
  rfl

include hε hK hKU in
/-- **The rate before (3.14) at Δ = 1**, D ≥ 2, K compact in |Im ζ| < 1, Re ζ ≠ 0: one constant C for all sequences M_L with
ε ≤ M_L/L ≤ 1-ε for all large L and all joint eigenbases. -/
theorem der_rate_isotropic {D : ℕ} (hD : 2 ≤ D) :
    ∃ C : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) 0 1 a g (V L) (f L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b 1) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbsD 1 per a g V b) 1 0 (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
        (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D (fun L => (ends per a g).r * L)
        (fun L => dRat b (s L) D) K C := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have e1 (ζ y : ℂ) : Twisted.Linear.start M ζ + 2*1*y/4 = Twisted.Linear.start M (ζ+y) := by
    unfold Twisted.Linear.start; ring
  have e0 (ζ y : ℂ) : Twisted.Linear.start M ζ - 2*1*y/4 = Twisted.Linear.start M (ζ-y) := by
    unfold Twisted.Linear.start; ring
  cases per
  · refine rate_rat_of_ring false a g b hε hK hKU M lOpen rOpen (AxPass.reg_ratEnds (RatEnds.mk a g) (M+1))
      fun hF L i ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_ratEnds (RatEnds.mk a g) (M := M+1) (L := L) (AxPass.lin_ne M h2) (s := 2*1*y)
      (by rw [e0]; exact AxPass.lin_ne M h0)
    rw [e1, e0] at hS
    exact AxPass.product_action hS ((RatEnds.mk a g).fused_action (JointZ.rat hF).1 L i (AxPass.lin_ne M h1) 1 (M+1))
      ((RatEnds.mk a g).fused_action (JointZ.rat hF).1 L i (AxPass.lin_ne M h0) 0 (M+1))
  · refine rate_rat_of_ring true a g b hε hK hKU M (fun t => (t,t)) (fun t => (t,t)) (AxPass.reg_aPer (M+1) a)
      fun hF L i ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_linear (M+1) a L (Twisted.Linear.start M ζ) (2*1*y)
    rw [e1, e0] at hS
    exact AxPass.product_action hS (Twisted.Linear.fused_eigen (AxPass.lin_ne M h1) (JointZ.lin hF L i).1 1 (M+1))
      (Twisted.Linear.fused_eigen (AxPass.lin_ne M h0) (JointZ.lin hF L i).1 0 (M+1))
end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0})

/-- (3.13) at Δ > 1 for the pass with the weight sinh and the parameter η = arcosh Δ. -/
theorem pass_sinh (hΔ : 1 < Δ) (M : ℕ) (a g b z : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ ζ ∈ K, ∀ L : ℕ, 2 ≤ L → ∀ (r : Bool) (i j : Aux (M+1)),
      StringsIX.Resonance.Opp.Both (StringsIX.Resonance.Model.rootAt b w Δ)
        ((L:ℂ)⁻¹ • derR (localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) L r i j -
          (Complex.I * dSin hΔ b w (M+2) ζ) •
            passR (localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) L r 0 i j)
        (C * Real.sqrt (Real.log L / L)) := by
  obtain ⟨C, hC⟩ := pass_easyAxis hΔ (D := M+2) (by omega) b z hK hKU
  refine ⟨C, hC.mono fun w hw ζ hζ L hL r i j => ?_⟩
  have h1 := (hw ζ hζ L hL r i j).scale (v := Complex.I) (J := 1) (by simp)
  have h2 : -Complex.I * ((ζ - ((M+2:ℕ):ℂ) * (Complex.I * Real.arcosh Δ))/2) = (SineEnds.mk (Real.arcosh Δ) a g).start M ζ := by
    rw [AxPass.sin_start, ← PairAxis.par_sine]; rfl
  dsimp only at h1
  rw [one_mul, PairAxis.derR_sine, PairAxis.passR_sine, h2, mul_zero] at h1
  convert h1 using 1
  rw [smul_sub, smul_smul, smul_smul, smul_smul]
  congr 2
  linear_combination ((L:ℂ)⁻¹) * Complex.I_mul_I

include hε hK hKU in
/-- The rate at Δ > 1 from a double row with regular coefficients. -/
theorem rate_sin_of_ring {T : Type} [Fintype T] (M : ℕ) (l r : T → Aux (M+1) × Aux (M+1)) {A : T → ℂ → ℂ → ℂ}
    (ha : ∀ x, Reg {v : ℂ | Real.sin (2*v.im) ≠ 0} (A x))
    (hring : ∀ {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m},
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      ∀ L i ζ y, ζ ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} →
      ζ+y ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} → ζ-y ∈ offLines (Real.arcosh Δ) {x | Real.sin x = 0} →
      (ringR per (localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ))
        (fun x => A x ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) l r L (2*(-Complex.I)*y)).mulVec
          (liftVector (spinBasis (V L) i)).ofLp =
      (factorSin per M L (Real.arcosh Δ) a g (f L i) 1 (ζ+y) * factorSin per M L (Real.arcosh Δ) a g (f L i) 0 (ζ-y) /
        denSin per M L (Real.arcosh Δ) a g ζ) • (liftVector (spinBasis (V L) i)).ofLp) :
    ∃ C : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbsD Δ per a g V b) (Real.arcosh Δ) 0
        (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) (M+2) (fun L => (ends per a g).r * L)
        (fun L => dSin hΔ b (s L) (M+2)) K C := by
  have ht := Real.arcosh_pos hΔ
  have hU := offLines_open (Real.arcosh Δ) closed_sin
  have hW : IsOpen {v : ℂ | Real.sin (2*v.im) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)) continuous_const
  obtain ⟨C, L₀, hL₀, H₁⟩ := ring_rate
    (H := fun ζ => localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ))
    (a := fun ζ x => A x ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ)) (d := fun w ζ => Complex.I * dSin hΔ b w (M+2) ζ)
    hK b Δ (if per then 0 else a) (if per then 0 else g) (if per then a else 0) per hε per l r (neg_ne_zero.mpr Complex.I_ne_zero)
    (fun ζ _ => AxPass.localF_smooth (fun _ => by fun_prop) _ _ _) (fun ζ hζ x => (ha x).diff _ (AxPass.sin_ne a g M (hKU hζ)))
    (fun ζ₀ h0 => by
      obtain ⟨C₁, h1⟩ := AxPass.local_sin a g M (hKU h0)
      obtain ⟨C₂, -, h2⟩ := AxPass.Reg.bounded ha hW (AxPass.sin_differentiable (Real.arcosh Δ) a g M).continuous.continuousAt
        (AxPass.sin_ne a g M (hKU h0))
      exact ⟨max C₁ C₂, by filter_upwards [h1, h2] with ζ k1 k2 using
        ⟨fun n i j => (k1 n i j).trans (le_max_left _ _), fun t => (k2 t).trans (le_max_right _ _)⟩⟩)
    (fun z => pass_sinh hΔ M a g b z hK hKU)
  refine ⟨C, fun m V f s _ hw hF hs => ?_⟩
  have he := (eventually_ge_atTop 2).mono fun L hL => levels_easyAxis ht hF hL
  rw [Real.cosh_arcosh hΔ.le] at he
  simp only [reducedD_eq] at he
  filter_upwards [he, hw, eventually_ge_atTop L₀, hs] with L h1 h2 h3 h4 ζ hζ
  have hf := fun i => AxPass.factors_sin per M L (Real.arcosh Δ) a g ((hF L).analytic i)
  have h5 := H₁ L h3 (m L) h2.1 h2.2 (s L) h4 (spinBasis (V L)) (levelsD Δ per a g V L) h1 ζ hζ
    (fun i => factorSin per M L (Real.arcosh Δ) a g (f L i) 0) (fun i => factorSin per M L (Real.arcosh Δ) a g (f L i) 1)
    (denSin per M L (Real.arcosh Δ) a g)
    (fun i => ((hf i).left ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ)))
    (fun i => ((hf i).right ζ (hKU hζ)).differentiableAt (hU.mem_nhds (hKU hζ))) fun i => by
      filter_upwards [AxPass.near_both hU (hKU hζ)] with y hy
      exact hring hF L i ζ y (hKU hζ) hy.1 hy.2
  refine lint_le _ (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h5)
  have e1 := (quot_wron_sin per M L (Real.arcosh Δ) a g (f L i) ζ).2 (scale per L)
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  rw [(quot_wron_sin per M L (Real.arcosh Δ) a g (f L i) ζ).1, e1, ends_r per a g L, prodSin_quot,
    show -Complex.I * (Complex.I * dSin hΔ b (s L) (M+2) ζ) = dSin hΔ b (s L) (M+2) ζ by
      linear_combination (-dSin hΔ b (s L) (M+2) ζ) * Complex.I_mul_I]
  rfl

include hε hK hKU in
/-- **The rate before (3.14) at Δ > 1**, D ≥ 2, K compact in |Im ζ| < arcosh Δ, sin Re ζ ≠ 0: one constant C for all sequences M_L
with ε ≤ M_L/L ≤ 1-ε for all large L and all joint eigenbases. -/
theorem der_rate_easyAxis {D : ℕ} (hD : 2 ≤ D) :
    ∃ C : ℝ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) (s : ℕ → ℝ)
      [∀ L, Nonempty (Sector L (m L))], (∀ᶠ L : ℕ in atTop, ε * L ≤ m L ∧ (m L:ℝ) ≤ (1-ε) * L) →
      (∀ L, JointZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L)) →
      (∀ᶠ L in atTop, HasDerivAt (pressure b Δ) ((m L:ℝ)/L - 1/2) (s L)) →
      RateDer (gibbsD Δ per a g V b) (Real.arcosh Δ) 0
        (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
        (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D (fun L => (ends per a g).r * L)
        (fun L => dSin hΔ b (s L) D) K C := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have ht := Real.arcosh_pos hΔ
  have e1 (ζ y : ℂ) : (SineEnds.mk (Real.arcosh Δ) a g).start M ζ + 2*(-Complex.I)*y/4 =
      (SineEnds.mk (Real.arcosh Δ) a g).start M (ζ+y) := by
    unfold SineEnds.start; ring
  have e0 (ζ y : ℂ) : (SineEnds.mk (Real.arcosh Δ) a g).start M ζ - 2*(-Complex.I)*y/4 =
      (SineEnds.mk (Real.arcosh Δ) a g).start M (ζ-y) := by
    unfold SineEnds.start; ring
  cases per
  · refine rate_sin_of_ring false a g b hε hK hΔ hKU M lOpen rOpen
      (AxPass.reg_sineEnds (SineEnds.mk (Real.arcosh Δ) a g) ht (M+1)) fun hF L i ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_sineEnds (SineEnds.mk (Real.arcosh Δ) a g) (M := M+1) (L := L) ht (AxPass.sin_ne a g M h2)
      (s := 2*(-Complex.I)*y) (by rw [e0]; exact Inversion.Reorder.Sine.sin_half (AxPass.sin_ne a g M h0))
    rw [e1, e0] at hS
    exact AxPass.product_action hS
      ((SineEnds.mk (Real.arcosh Δ) a g).fused_action (JointZ.sine ht hF).1 L i (AxPass.sin_ne a g M h1) 1 (M+1))
      ((SineEnds.mk (Real.arcosh Δ) a g).fused_action (JointZ.sine ht hF).1 L i (AxPass.sin_ne a g M h0) 0 (M+1))
  · refine rate_sin_of_ring true a g b hε hK hΔ hKU M (fun x => (x,x)) (fun x => (x,x)) (AxPass.reg_aPer (M+1) a)
      fun hF L i ζ y h2 h1 h0 => ?_
    have hS := AxPass.ring_trig (M+1) a L (Real.arcosh Δ) ((SineEnds.mk (Real.arcosh Δ) a g).start M ζ) (2*(-Complex.I)*y)
    rw [e1, e0, AxPass.trig_start, AxPass.trig_start, AxPass.trig_start] at hS
    exact AxPass.product_action hS
      (Twisted.Trig.fused_eigen (AxPass.trig_ne M h1) ((JointZ.trig ht hF).1 L i).1 1 (M+1))
      (Twisted.Trig.fused_eigen (AxPass.trig_ne M h0) ((JointZ.trig ht hF).1 L i).1 0 (M+1))
end EasyAxis

#print axioms der_rate_isotropic
#print axioms der_rate_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
