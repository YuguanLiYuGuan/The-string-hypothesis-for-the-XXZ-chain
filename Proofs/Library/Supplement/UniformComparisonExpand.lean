import AFRUCompare
/-! Uniform bounds on Gibbs means from normalized operator identities.
The contraction may depend on the spectral parameter and the end fields.
Only the bounds in the identity need to be uniform. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp


/-- Free Gibbs states on the compact parameter set used in the estimates. -/
abbrev FieldBox (R ε : ℝ) :=
  Set.Icc (-R) R × Set.Icc (-(maxField R ε)) (maxField R ε)

def boxRoot (Δ R ε : ℝ) (t : FieldBox R ε) :=
  root (freeExponent t.1.val t.2.val Δ)

theorem boxFree (Δ R ε : ℝ) : ∃ C, Free (boxRoot Δ R ε) C :=
  free_actual (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) continuous_const

/-- A finite decomposition at one spectral point. Only one factor must
decay in free norm. The other can be any uniformly bounded operator. -/
def Decomp (J : Type) [Fintype J] (Δ R ε W A B γ : ℝ)
    {L : ℕ} {I : Type} (x : I → State L) (f : I → ℂ) : Prop :=
  ∃ (c : J → ℂ) (U : J → State L →L[ℂ] State L) (V : J → Product.Physical L),
    (∀ j, ‖c j‖ ≤ W) ∧ (∀ j, ‖U j‖ ≤ A) ∧
    (∀ j t, Product.freeNorm (boxRoot Δ R ε t) (V j) ≤ B * Real.exp (-γ*L)) ∧
    ∀ i, (∑ j, (c j • U j) * op (V j)) (x i) = f i • x i

/-- Specialization to a twisted trace. -/
theorem decomp_trace {J : Type} [Fintype J] {Δ R ε B γ : ℝ} {L : ℕ} {I : Type}
    {x : I → State L} {f : I → ℂ} {c : J → ℂ} {V : J → Product.Physical L}
    (hc : ∀ j, ‖c j‖ = 1)
    (hv : ∀ j t, Product.freeNorm (boxRoot Δ R ε t) (V j) ≤ B * Real.exp (-γ*L))
    (he : ∀ i, op (∑ j, c j • V j) (x i) = f i • x i) :
    Decomp J Δ R ε 1 1 B γ x f := by
  refine ⟨c,fun _ => 1,V,fun j => (hc j).le,fun _ => ?_,hv,?_⟩
  · simp
  intro i
  simpa only [op,map_sum,map_smul,smul_mul_assoc,one_mul] using he i

/-- Uniform over the inverse temperature, sector, basis and the two end
fields or unrestricted twist. The estimate starts at a common length. -/
theorem sup_box (J : Type) [Fintype J] {Δ R ε W A B γ : ℝ} (hΔ : |Δ| ≤ R) (hε : 0 < ε)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ)
    {K U : Set ℂ} (hK : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (per : Bool) (a g b : ℝ), |b| ≤ R → (per = false → |a| ≤ R ∧ |g| ≤ R) →
      ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) [∀ L, Nonempty (Sector L (m L))],
      ∀ L ≥ N, ε*L ≤ m L → (m L : ℝ) ≤ (1-ε)*L →
      (∀ i, reducedD Δ per a g L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
          (levelsD Δ per a g V L i : ℂ) • ofLp (liftVector (spinBasis (V L) i))) →
      ∀ F : Sector L (m L) → ℂ → ℂ, (∀ i, DifferentiableOn ℂ (F i) U) →
      (∀ ζ ∈ U, Decomp J Δ R ε W A B γ
        (fun i => liftVector (spinBasis (V L) i)) (fun i => F i ζ)) →
      ∫⁻ i, (⨆ ζ : K, ‖F i ζ‖ₑ) ∂gibbsD Δ per a g V b L ≤
        ENNReal.ofReal (C * Real.exp (-(κ * L))) := by
  obtain ⟨D,hD,hd⟩ := Inversion.compact_mean_sup hK ho hu
  obtain ⟨H,hH,N,hN⟩ := sector_moment_box R hε
  let C₀ := Fintype.card J * ((W * A) * (H * B)) * (1+2/γ)
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  refine ⟨D * C₀ + 1,γ/2,by positivity,half_pos hγ,N+2,by omega,?_⟩
  intro per a g b hb hag m V ne L hL hM hM' he F hf hF
  obtain ⟨z,hz,_,h⟩ := hN L (by omega) b Δ hb hΔ _ hM hM'
  let t : FieldBox R ε := (⟨b,abs_le.mp hb⟩,⟨z,abs_le.mp hz⟩)
  have hR : 0 ≤ R := (abs_nonneg b).trans hb
  have hends : |if per then 0 else a| ≤ R ∧ |if per then 0 else g| ≤ R := by
    cases per
    · exact hag rfl
    · simp [hR]
  rw [reducedD_eq] at he
  have hm := h _ _ _ hends.1 hends.2 per (spinBasis (V L)) _ he
  let w := StringsIX.Boundary.thermal b (levelsD Δ per a g V)
  have hsum : ∀ ζ ∈ U, ∑ i, w.p L i * ‖F i ζ‖ ≤ C₀ * Real.exp (-(γ/2)*L) := by
    intro ζ hζ
    obtain ⟨c,P,Q,hc,hp,hq,hj⟩ := hF ζ hζ
    have hx := lift_unit (spinBasis (V L))
    have hex := weighted_expansion rfl hc hp (fun j => hm (Q j) B γ (hq j t)) hx hj
    refine (expansion_mean (w.pos L) (sum_boltzmann _) hx (mul_nonneg hW hA)
      (by positivity) hex).trans ?_
    simpa only [C₀,mul_assoc] using mul_le_mul_of_nonneg_left (Inversion.absorb hγ L)
      (show 0 ≤ (Fintype.card J:ℝ) * ((W * A) * (H * B)) by positivity)
  unfold gibbsD
  rw [lint_lawM]
  refine (hd _ F (w.pos L) hf hsum).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,neg_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

#print axioms boxFree
#print axioms decomp_trace
#print axioms sup_box
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
