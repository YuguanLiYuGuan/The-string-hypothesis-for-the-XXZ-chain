import XXZ.FcMain
import XXZ.ArithmeticApplication
import XXZ.ArithmeticAway
import XXZ.ArithmeticCompact

/-! Arithmetic plan §3. The variable of the primitive polynomial is X = 2Δ.
The sequence k ↦ n = k+2 runs over all even lengths 2n starting with 4.
The positive lower limit is an explicit hypothesis in each application. -/
noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology ENNReal
namespace XXZ.Arithmetic
open Step37 Step22 Step33

def xxzPoly (n : ℕ) : ℤ[X] := paperPoly n (coeffCommute_all n)

theorem xxzPoly_noReal (n : ℕ) : NoRealRoots (xxzPoly n) :=
  paperPoly_noReal n (coeffCommute_all n)

theorem xxzPoly_degree (n : ℕ) : (xxzPoly n).natDegree = M n := by
  obtain ⟨_,_,_,_,_,h⟩ := paperPoly_spec n (coeffCommute_all n)
  exact h

/-- Inputs from the full rank, radius and leading coefficient arguments. -/
structure JointBounds : Prop where
  full : ∀ n, 2 ≤ n → FullRank n
  radiusBound : ∀ n, 2 ≤ n → ∀ z ∈ (polyC (xxzPoly n)).roots, ‖z/2‖ ≤ coarseRadius
  leading : ∃ C : ℝ, ∀ᶠ n in atTop, Real.log ((xxzPoly n).leadingCoeff : ℝ) ≤
    C * dimR n * lengthR n * Real.log (2 * lengthR n)

def JointBounds.laws (d : JointBounds) (k : ℕ) : ProbabilityMeasure ℂ :=
  rootLaw (xxzPoly (k+2))
    (paperPoly_pos (by omega : 2 ≤ k+2) (coeffCommute_all _) (d.full _ (by omega)))

/-- The exterior support theorem, stated for limits of the joint zero measures. -/
def JointBounds.exterior (d : JointBounds) : Prop :=
  ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ μ : ProbabilityMeasure ℂ,
    Tendsto (d.laws ∘ j) atTop (𝓝 μ) → ∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀

/-- The conclusion concerns a strip about the real axis. -/
def JointBounds.away (d : JointBounds) : Prop :=
  ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ᶠ k in atTop,
    c ≤ (d.laws k : Measure ℂ).real {z | ε < |z.im|}

theorem JointBounds.limit (d : JointBounds) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (d.laws ∘ j) atTop (𝓝 μ)) :
    JointLimit (fun k => j k + 2) μ := by
  have ht : Tendsto (fun k => j k + 2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (j k) 2) hj
  refine ⟨fun k => by omega, ht, fun _ => coeffCommute_all _,
    fun _ => d.full _ (by omega), fun _ => d.radiusBound _ (by omega), ?_, hw⟩
  obtain ⟨C,hC⟩ := d.leading
  exact ⟨C,ht.eventually hC⟩

theorem JointBounds.ae_bound (d : JointBounds) (k : ℕ) :
    ∀ᵐ z ∂(d.laws k : Measure ℂ), ‖z‖ ≤ coarseRadius := by
  have ho : IsOpen {z : ℂ | coarseRadius < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  rw [ae_iff]
  simp only [not_le]
  change (((xxzPoly (k+2)).natDegree : ℝ≥0∞)⁻¹ •
    rootSum (polyC (xxzPoly (k+2))).roots) {z | coarseRadius < ‖z‖} = 0
  rw [smul_apply, rootSum_null ho.measurableSet (fun z hz =>
    not_lt.mpr (d.radiusBound (k+2) (by omega) z hz)), smul_zero]

theorem JointBounds.away_of_test (d : JointBounds) (hs : d.exterior) (v : ℤ[X] → ℝ)
    (hpos : 0 < liminf (fun k : ℕ => (v (xxzPoly (k+2)) : EReal)) atTop)
    (hu : ∀ (j : ℕ → ℕ) (μ : ProbabilityMeasure ℂ),
      RootLimit (fun k => xxzPoly (j k + 2)) μ →
      (∀ᵐ z ∂(μ : Measure ℂ), z ∈ S₀) → (∀ᵐ z ∂(μ : Measure ℂ), z.im = 0) →
      ∀ b : ℝ, 0 < b → ∀ᶠ k in atTop, v (xxzPoly (j k + 2)) < b) :
    d.away := by
  apply away_of_no_real d.ae_bound
  intro j hj μ hw hreal
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hpos
  have hlow := hj.eventually (eventually_lt_of_lt_liminf hb')
  have hhigh := hu j μ (d.limit hj hw).rootLimit (hs j hj μ hw) hreal b
    (by simpa using hb)
  obtain ⟨k,hk,hk'⟩ := (hlow.and hhigh).exists
  exact (EReal.coe_lt_coe_iff.mp hk).asymm hk'

theorem JointBounds.away_of_potential (d : JointBounds) (hs : d.exterior)
    {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1)
    (hpos : 0 < liminf (fun k : ℕ => (potential (xxzPoly (k+2)) x : EReal)) atTop) :
    d.away := by
  apply d.away_of_test hs (fun P => potential P x) hpos
  intro j μ h hS hreal b hb
  exact h.eventually_potential_lt (fun k => xxzPoly_noReal _) hS hreal hx hb

theorem JointBounds.away_of_resultant (d : JointBounds) (he : d.exterior)
    {s : ℕ} (hs : 2 ≤ s)
    (hpos : 0 < liminf (fun k : ℕ => (angleValue (xxzPoly (k+2)) s : EReal)) atTop) :
    d.away := by
  apply d.away_of_test he (fun P => angleValue P s) hpos
  intro j μ h hS hreal b hb
  exact h.eventually_angle_lt (fun k => xxzPoly_noReal _) hS hreal (by omega) hb

end XXZ.Arithmetic
