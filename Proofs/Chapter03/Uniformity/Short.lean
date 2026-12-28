import AFRUExpand
import AnnalsGibbs.GibbsVariance
/-! For Proposition 3.6, remove the asymptotic starting length from AFRUExpand.sup_box.
In a fixed finite volume multiplication by the square root of a faithful
Gibbs density is invertible. Use the continuous inverse from Euclidean
coordinates to operators, then take the maximum over the missing lengths.
Uses Mathlib v4.36.0 (Apache-2.0), LinearMap.toContinuousLinearMap
and EuclideanSpace.norm_sq_eq. -/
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



open Step61.Site.Fusion.Spin.Pass
theorem short_operator {L : ℕ} (S : Product.Physical L) (hS : IsUnit S) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ A : Product.Physical L, ‖op A‖ ≤ H * Real.sqrt (Product.weighted S A) := by
  let e : Product.Physical L := ↑hS.unit⁻¹
  let U : EuclideanSpace ℂ (Bits L × Bits L) →ₗ[ℂ] Product.Physical L :=
    { toFun := fun v => Matrix.of fun i j => v (i,j)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  let T := U.toContinuousLinearMap
  refine ⟨‖T‖ * ‖e‖,by positivity,fun A => ?_⟩
  let v : EuclideanSpace ℂ (Bits L × Bits L) := toLp 2 fun p => (A*S) p.1 p.2
  have hv : ‖v‖ = Real.sqrt (Product.weighted S A) := by
    rw [← Real.sqrt_sq (norm_nonneg v),EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
    rfl
  have he : S * e = 1 := hS.unit.mul_inv
  have ht : T v * e = A := by
    change (A*S) * e = A
    rw [Matrix.mul_assoc,he,Matrix.mul_one]
  calc
    ‖op A‖ = ‖A‖ := Matrix.l2_opNorm_toEuclideanCLM A
    _ = ‖T v * e‖ := by rw [ht]
    _ ≤ ‖T v‖ * ‖e‖ := norm_mul_le _ _
    _ ≤ (‖T‖ * ‖v‖) * ‖e‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [hv]; ring

#print axioms short_operator

theorem sup_box_two (J : Type) [Fintype J] {Δ R ε W A B γ : ℝ} (hΔ : |Δ| ≤ R) (hε : 0 < ε)
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ)
    {K U : Set ℂ} (hK : IsCompact K) (ho : IsOpen U) (hu : K ⊆ U) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∃ N : ℕ, N = 2 ∧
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
  obtain ⟨C,κ,hC,hκ,N,_,H⟩ := sup_box J hΔ hε hW hA hB hγ hK ho hu
  have hR : 0 ≤ R := (abs_nonneg _).trans hΔ
  have hZ : 0 ≤ maxField R ε := by
    unfold maxField pairBound
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  let t : FieldBox R ε := (⟨0,abs_le.mp (by simpa using hR)⟩,⟨0,abs_le.mp (by simpa using hZ)⟩)
  choose d hd hh using fun L : ℕ => short_operator (boxRoot Δ R ε t L)
    (root_unit (free_self _ _ _ L))
  obtain ⟨A₀,hA₀⟩ := ((Set.finite_Iio N).image d).bddAbove
  let G := (Fintype.card J:ℝ) * ((W*A) * (|A₀| * B))
  refine ⟨max C G,min κ γ,hC.trans_le (le_max_left ..),lt_min hκ hγ,2,rfl,?_⟩
  intro per a g b hb hag m V ne L hl hm hm' he F hf hF
  by_cases h : N ≤ L
  · refine (H per a g b hb hag m V L h hm hm' he F hf hF).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hC.le.trans (le_max_left ..))
  have hL : d L ≤ |A₀| := (hA₀ (Set.mem_image_of_mem d (show L ∈ Set.Iio N from lt_of_not_ge h))).trans
    (le_abs_self _)
  have point (i : Sector L (m L)) (ζ : K) :
      ‖F i ζ‖ ≤ G * Real.exp (-(γ * L)) := by
    obtain ⟨c,P,Q,hc,hp,hq,hj⟩ := hF ζ (hu ζ.property)
    have hbound (j : J) : ‖op (Q j)‖ ≤ |A₀| * (B * Real.exp (-γ*L)) :=
      (hh L (Q j)).trans (mul_le_mul hL (hq j t) (Real.sqrt_nonneg _) (abs_nonneg _))
    have hx := lift_unit (spinBasis (V L)) i
    have hi := ((∑ j, (c j • P j) * op (Q j))).le_opNorm (liftVector (spinBasis (V L) i))
    rw [hj i,norm_smul,hx,mul_one,mul_one] at hi
    refine hi.trans ((weighted_operator rfl hc hp hbound).trans_eq ?_)
    simp only [G,neg_mul,mul_assoc]
  refine le_trans (b := ∫⁻ _ : Sector L (m L),
    ENNReal.ofReal (G * Real.exp (-(γ * L))) ∂gibbsD Δ per a g V b L) ?_ ?_
  · refine lintegral_mono fun i => iSup_le fun ζ => ?_
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (point i ζ)
  · rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right ..)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ..)
      (Nat.cast_nonneg _)))) (Real.exp_pos _).le (hC.le.trans (le_max_left ..)))

#print axioms sup_box_two
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
