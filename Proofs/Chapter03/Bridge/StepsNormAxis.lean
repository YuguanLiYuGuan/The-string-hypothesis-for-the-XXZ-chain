import Bridge.StepsNorm

/-!
Proposition 3.2 (04_inversion.tex:160-168) for the finite chains with Δ ≥ 1 and all D ≥ 2: the statements that `StepsBase.lean`
does not contain, in the notation of `StepsNorm.lean`.  Here φ_D = 0, the strip is |Im ζ| < 1 without Re ζ = 0 for Δ = 1 and
|Im ζ| < arcosh Δ without Re ζ ∈ πℤ for Δ > 1.  There is no premise on the chain.

* `mean_rate_isotropic`, `mean_rate_easyAxis`: E|p_D(ζ) - 1| ≤ Ce^{-γL} with one C and one γ on every compact set.
* `norm_p_isotropic`, `norm_p_easyAxis`: the matrix 𝐩_D is bounded in operator norm.
-/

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
open Step61.Site.Fusion.Spin.MetricForm

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b : ℝ} [∀ L, Nonempty (Sector L (m L))]

/-! ### Δ = 1 -/

/-- **Proposition 3.2, the mean absolute errors**, at Δ = 1, D ≥ 2. -/
theorem mean_rate_isotropic (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) :
    RateM (gibbsD 1 per a g V b) 1 0 1 {0} (fun L => (ends per a g).h id (fun _ => 1) Complex.I L)
      (fun L i => fusedT (ends per a g) id (fun _ => 1) 1 L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  intro K hKU hK
  obtain ⟨W, -, h2, -, γ, h3⟩ := control_isotropic b (fun L => (hF L).joint) hm hi M K hK hKU
  obtain ⟨C, γ', hγ', h4⟩ := control_mean h3 h2
  refine ⟨C, γ', hγ', h4.mono fun L h5 ζ hζ => ?_⟩
  refine le_trans (le_of_eq ?_) (h5 ζ hζ)
  simp only [(quot_wron_rat per M L a g _ _).1]
  rfl

/-- The matrix 𝐩_D(ζ), D = M+2, at Δ = 1: the product of the two fused transfer matrices with the eigenvalues F_{0D}, F_{1,D+1}
at w = ζ - iD, divided by h_0h_D. -/
def pMatR (per : Bool) (M L : ℕ) (a g : ℝ) (ζ : ℂ) : Product.Physical L :=
  if per then Twisted.Linear.pMatrix L (M+1) (Twisted.Linear.start M ζ) a
  else (RatEnds.mk a g).pMatrix L M (Twisted.Linear.start M ζ)

/-- **Proposition 3.2, last sentence**, at Δ = 1: for ζ in a compact set and all L the matrix 𝐩_D(ζ) on the 2^L spin
configurations has norm at most C, and it has the eigenvalue p_D(ζ) at every vector of the basis.  Hence |p_D(ζ)| ≤ C for every
joint eigenvector. -/
theorem norm_p_isotropic (hF : ∀ L, FixedZ per L (m L) 0 1 a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    let p : ∀ L, Sector L (m L) → ℂ → ℂ := fun L i ζ =>
      Inv.quot (fun w => (ends per a g).h id (fun _ => 1) Complex.I L 0 w * (ends per a g).h id (fun _ => 1) Complex.I L D w)
        (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 0 D) (fusedT (ends per a g) id (fun _ => 1) 1 L (f L i) 1 (D+1))
        (shiftD 1 0 D ζ)
    (∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMatR per (D-2) L a g ζ‖ ≤ C ∧ ∀ i,
      op (pMatR per (D-2) L a g ζ) (liftVector (lifted V L i)) = p L i ζ • liftVector (lifted V L i)) ∧
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L i, ‖p L i ζ‖ ≤ C := by
  intro p
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hp : ∀ L i ζ, prodRat per M L a g (f L i) ζ = p L i ζ := fun L i ζ => ((quot_wron_rat per M L a g (f L i) ζ).1).symm
  have key : ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMatR per M L a g ζ‖ ≤ C ∧ ∀ i,
      op (pMatR per M L a g ζ) (liftVector (lifted V L i)) = p L i ζ • liftVector (lifted V L i) := by
    cases per
    · have hB := JointZ.rat fun L => (hF L).joint
      obtain ⟨W, h1, h2, h3, ⟨C, hC⟩, -⟩ := (RatEnds.mk a g).compact_basis hB (-2) 0 0 hm hi M K hK (hKU.trans domain_rat.le)
      refine ⟨C, fun ζ hζ L => ⟨hC ζ (h2 hζ) L, fun i => ?_⟩⟩
      rw [← hp]
      exact hB.2.2 L i _ (Twisted.Linear.start_re M (domain_rat.le (hKU hζ)).1) M
    · have hB := JointZ.lin fun L => (hF L).joint
      obtain ⟨W, h1, h2, h3, ⟨C, hC⟩, -⟩ := Twisted.Linear.on_compact_for_basis hB (-2) 0 0 hm hi M hK (hKU.trans domain_rat.le)
      refine ⟨C, fun ζ hζ L => ⟨hC ζ (h2 hζ) L a, fun i => ?_⟩⟩
      rw [← hp]
      exact Twisted.Linear.p_eigen (Twisted.Linear.start_re M (domain_rat.le (hKU hζ)).1) (hB L i).1 (M+1)
  refine ⟨key, ?_⟩
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun ζ hζ L i => (eigen_le (lift_unit _ _) ((hC ζ hζ L).2 i)).trans (hC ζ hζ L).1⟩

/-! ### Δ > 1 -/

/-- **Proposition 3.2, the mean absolute errors**, at Δ > 1, D ≥ 2. -/
theorem mean_rate_easyAxis {Δ : ℝ} (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hΔ : 1 < Δ)
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) :
    RateM (gibbsD Δ per a g V b) (Real.arcosh Δ) 0 (Real.arcosh Δ) {x | Real.sin x = 0}
      (fun L => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i)) D := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  intro K hKU hK
  obtain ⟨W, -, h2, -, γ, h3⟩ := control_easyAxis (Real.arcosh_pos hΔ) b (fun L => (hF L).joint) hm hi M K hK hKU
  rw [Real.cosh_arcosh hΔ.le] at h3
  obtain ⟨C, γ', hγ', h4⟩ := control_mean h3 h2
  refine ⟨C, γ', hγ', h4.mono fun L h5 ζ hζ => ?_⟩
  refine le_trans (le_of_eq ?_) (h5 ζ hζ)
  simp only [(quot_wron_sin per M L (Real.arcosh Δ) a g _ _).1]
  rfl

/-- The matrix 𝐩_D(ζ), D = M+2, at Δ = cosh t > 1: the product of the two fused transfer matrices with the eigenvalues F_{0D},
F_{1,D+1} at w = ζ - iDt, divided by h_0h_D. -/
def pMatS (per : Bool) (M L : ℕ) (t a g : ℝ) (ζ : ℂ) : Product.Physical L :=
  if per then Twisted.Trig.pMatrix L (M+1) (Line.anisotropy t) (Twisted.start M t ζ) a
  else (SineEnds.mk t a g).pMatrix L M ((SineEnds.mk t a g).start M ζ)

/-- **Proposition 3.2, last sentence**, at Δ > 1, t = arcosh Δ: the statement of `norm_p_isotropic`. -/
theorem norm_p_easyAxis {Δ : ℝ} (hF : ∀ L, FixedZ per L (m L) Complex.I (Real.arcosh Δ) a g (V L) (f L) (q L)) (hΔ : 1 < Δ)
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    let p : ∀ L, Sector L (m L) → ℂ → ℂ := fun L i ζ =>
      Inv.quot (fun w => (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 w *
          (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D w)
        (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 0 D)
        (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f L i) 1 (D+1)) (shiftD (Real.arcosh Δ) 0 D ζ)
    (∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMatS per (D-2) L (Real.arcosh Δ) a g ζ‖ ≤ C ∧ ∀ i,
      op (pMatS per (D-2) L (Real.arcosh Δ) a g ζ) (liftVector (lifted V L i)) = p L i ζ • liftVector (lifted V L i)) ∧
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L i, ‖p L i ζ‖ ≤ C := by
  intro p
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have ht := Real.arcosh_pos hΔ
  have hp : ∀ L i ζ, prodSin per M L (Real.arcosh Δ) a g (f L i) ζ = p L i ζ :=
    fun L i ζ => ((quot_wron_sin per M L (Real.arcosh Δ) a g (f L i) ζ).1).symm
  have key : ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMatS per M L (Real.arcosh Δ) a g ζ‖ ≤ C ∧ ∀ i,
      op (pMatS per M L (Real.arcosh Δ) a g ζ) (liftVector (lifted V L i)) = p L i ζ • liftVector (lifted V L i) := by
    cases per
    · have hB := JointZ.sine ht fun L => (hF L).joint
      obtain ⟨W, h1, h2, h3, ⟨C, hC⟩, -⟩ := (SineEnds.mk (Real.arcosh Δ) a g).compact_basis hB (-2) 0 0 hm hi ht M K hK
        (hKU.trans (domain_sin _ a g).le)
      refine ⟨C, fun ζ hζ L => ⟨hC ζ (h2 hζ) L, fun i => ?_⟩⟩
      rw [← hp]
      exact hB.2.2 L i _ (((SineEnds.mk (Real.arcosh Δ) a g).in_strip M ζ).2 ((domain_sin _ a g).le (hKU hζ))).1 M
    · have hB := JointZ.trig ht fun L => (hF L).joint
      obtain ⟨W, h1, h2, h3, ⟨C, hC⟩, -⟩ := Twisted.Trig.on_compact_for_basis hB hm hi (-2) 0 0 M hK (hKU.trans (domain_trig _))
      refine ⟨C, fun ζ hζ L => ⟨hC ζ (h2 hζ) L a, fun i => ?_⟩⟩
      rw [← hp]
      exact hB.2.2 L i _ (by rw [Twisted.Trig.start_re]; exact (domain_trig _ (hKU hζ)).1) (M+1)
  refine ⟨key, ?_⟩
  obtain ⟨C, hC⟩ := key
  exact ⟨C, fun ζ hζ L i => (eigen_le (lift_unit _ _) ((hC ζ hζ L).2 i)).trans (hC ζ hζ L).1⟩

#print axioms mean_rate_isotropic
#print axioms norm_p_isotropic
#print axioms mean_rate_easyAxis
#print axioms norm_p_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
