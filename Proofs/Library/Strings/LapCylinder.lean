import StringsIX.LapPlane
import StringsIX.LapChart
import StringsIX.JoinMeasure

/-! Recovering the source on the cylinder. In x = exp(P w), extension
across x = 0 introduces a delta term. Its coefficient is known from
the filling and is retained even when the source charges 0 or infinity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 245000

variable {P Q R : ℂ → ℂ} {K : ℂ → Point → ℝ} {α : ℝ}
    {ψ : ℂ → ℝ} {ρ κ : FiniteMeasure (OnePoint ℂ)}

theorem origin_loc : LocallyIntegrable (fun x => planeKernel x (.inl 0)) := by
  have he : chart ((0:ℂ) : OnePoint ℂ) = Sum.inl 0 := rfl
  simpa only [add_zero,he] using
    locally_integrable_of_windows (kernel_mem (rational_lp (p:=1) (by norm_num)) 0
      ((0:ℂ) : OnePoint ℂ))

theorem origin_pairing (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, planeKernel x (.inl 0) * lap ψ x) = 2 * Real.pi * ψ 0 :=
  point_laplacian ((0:ℂ) : OnePoint ℂ) hψ hc

theorem corrected_pairing (ρ : FiniteMeasure (OnePoint ℂ)) (c : ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, (limitPotential ρ planeKernel x - c * planeKernel x (.inl 0)) * lap ψ x) =
      2 * Real.pi * ((∫ z, ψ z ∂finitePart ρ) - c * ψ 0) := by
  simp_rw [sub_mul,mul_assoc c]
  rw [integral_sub (lap_integrable (plane_loc ρ) hψ hc)
    ((lap_integrable origin_loc hψ hc).const_mul c),integral_const_mul,
    plane_laplacian ρ hψ hc,origin_pairing hψ hc]
  ring

theorem Projection.laplacian (hp : Projection P Q) (ρ : FiniteMeasure (OnePoint ℂ))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, limitPotential ρ (projectedKernel P) (Q (log x)) * lap ψ x) =
    2 * Real.pi * ((∫ z, ψ z ∂finitePart ρ) - mass ρ / 2 * ψ 0) := by
  have hg : LocallyIntegrable
      (fun x => limitPotential ρ planeKernel x - mass ρ / 2 * planeKernel x (.inl 0)) :=
    (plane_loc ρ).sub (origin_loc.smul (mass ρ / 2))
  exact (pairing_congr (hp.potential_eq ρ) hg hψ hc).trans (corrected_pairing ρ _ hψ hc)

theorem Projection.origin_free (hp : Projection P Q) (ρ : FiniteMeasure (OnePoint ℂ))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (h₀ : ψ 0 = 0) :
    (∫ x, limitPotential ρ (projectedKernel P) (Q (log x)) * lap ψ x) =
      2 * Real.pi * ∫ z, ψ z ∂finitePart ρ := by
  rw [hp.laplacian ρ hψ hc,h₀,mul_zero,sub_zero]

theorem Projection.loc (hp : Projection P Q) (ρ : FiniteMeasure (OnePoint ℂ)) :
    LocallyIntegrable (fun x => limitPotential ρ (projectedKernel P) (Q (log x))) := by
  have hg : LocallyIntegrable
      (fun x => limitPotential ρ planeKernel x - mass ρ / 2 * planeKernel x (.inl 0) + shift ρ) :=
    ((plane_loc ρ).sub (origin_loc.smul (mass ρ / 2))).add continuous_const.locallyIntegrable
  exact hg.congr (Filter.EventuallyEq.symm (hp.potential_eq ρ))

/-- The finite plane uses R x = x and α = 0. The cylinder uses
R x = Q (log x) and α = 1/2. -/
structure Formula (K : ℂ → Point → ℝ) (R : ℂ → ℂ) (α : ℝ) : Prop where
  transport : ∀ A : ℂ → Prop, (∀ᵐ w ∂volume, A w) → ∀ᵐ x ∂volume, A (R x)
  loc : ∀ ρ, LocallyIntegrable (fun x => limitPotential ρ K (R x))
  test : ∀ (ρ : FiniteMeasure (OnePoint ℂ)) (ψ : ℂ → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, limitPotential ρ K (R x) * lap ψ x) =
      2 * Real.pi * ((∫ z, ψ z ∂finitePart ρ) - α * mass ρ * ψ 0)

theorem plane_formula : Formula planeKernel id 0 := by
  refine ⟨fun _ h => h,plane_loc,?_⟩
  intro ρ ψ hψ hc
  simpa only [id_eq,zero_mul,sub_zero] using plane_laplacian ρ hψ hc

theorem Projection.formula (hp : Projection P Q) :
    Formula (projectedKernel P) (fun x => Q (log x)) (1/2) := by
  refine ⟨fun _ h => hp.ae h,hp.loc,?_⟩
  intro ρ ψ hψ hc
  rw [hp.laplacian ρ hψ hc,one_div,inv_mul_eq_div]

theorem sine_formula : Formula (projectedKernel unwind) (fun x => log x * I) (1/2) :=
  sin_projection.formula

theorem hyperbolic_formula : Formula (projectedKernel id) log (1/2) :=
  sinh_projection.formula

theorem Formula.unique (hf : Formula K R α) {c : ℝ} (hm : mass ρ = mass κ)
    (he : ∀ᵐ w ∂volume, limitPotential ρ K w = limitPotential κ K w + c) :
    ρ = κ := by
  refine sphere_ext ?_ hm
  apply smooth_ext
  intro ψ hψ hc
  have hh := pairing_congr (hf.transport _ he) (hf.loc κ) hψ hc
  rw [hf.test ρ ψ hψ hc,hf.test κ ψ hψ hc,hm] at hh
  have h' := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hh
  linarith only [h']

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.origin_loc
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.origin_pairing
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.corrected_pairing
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.laplacian
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.origin_free
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.loc
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.plane_formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sine_formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.hyperbolic_formula
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.unique
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
/-! Apply the tests to the actual finite Baxter solutions. The
normalization d L is the one from PotentialIdentity. In the cylinder
coordinate the correction at zero uses the full mass M/L. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 260000

open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Twisted
variable {K : ℂ → Point → ℝ} {R F : ℂ → ℂ} {α : ℝ} {L M d : ℕ} {μ ν : Measure Point}

def normalizedLog (L d : ℕ) (F : ℂ → ℂ) (w : ℂ) :=
  ((d:ℝ)*L)⁻¹ * Real.log ‖F w‖

theorem log_identification (h : PotentialIdentity L M d F K μ)
    (ha : ∀ w, AnalyticAt ℂ F w) (hn : F ≠ 0) :
    ∃ C : ℝ, ∀ᵐ w ∂volume, limitPotential (onSphere μ h.1) K w = normalizedLog L d F w + C := by
  obtain ⟨C,hC⟩ := h.2.2
  refine ⟨C,?_⟩
  filter_upwards [ae_shift_of_entire volume ha hn 0] with w hw
  exact (sphere_integral h.1 (K w)).trans (hC w (by rwa [add_zero] at hw))

theorem sphere_inj (hμ : IsFiniteMeasure μ) (hν : IsFiniteMeasure ν)
    (he : onSphere μ hμ = onSphere ν hν) : μ = ν := by
  have hh : μ.map coordinate = ν.map coordinate :=
    congrArg (fun m : FiniteMeasure (OnePoint ℂ) => (m : Measure (OnePoint ℂ))) he
  exact coordinate.measurableEmbedding.map_injective hh

theorem Formula.source_unique (hf : Formula K R α) (hμ : IsFiniteMeasure μ)
    (hν : IsFiniteMeasure ν) (hm : μ.real univ = ν.real univ) {c : ℝ}
    (he : ∀ᵐ w ∂volume, (∫ z, K w z ∂μ) = (∫ z, K w z ∂ν) + c) : μ = ν := by
  apply sphere_inj hμ hν
  refine hf.unique (c:=c) ((sphere_mass hμ).trans (hm.trans (sphere_mass hν).symm)) ?_
  filter_upwards [he] with w hw
  unfold limitPotential
  rw [sphere_integral hμ (K w),sphere_integral hν (K w),hw]

theorem Formula.log_unique (hf : Formula K R α)
    {L' M' d' : ℕ} {G : ℂ → ℂ} {c : ℝ}
    (h : PotentialIdentity L M d F K μ) (h' : PotentialIdentity L' M' d' G K ν)
    (ha : ∀ w, AnalyticAt ℂ F w) (hn : F ≠ 0) (ha' : ∀ w, AnalyticAt ℂ G w) (hn' : G ≠ 0)
    (hm : (M:ℝ)/L = (M':ℝ)/L')
    (he : ∀ᵐ w ∂volume, normalizedLog L d F w = normalizedLog L' d' G w + c) : μ = ν := by
  obtain ⟨a,ha₀⟩ := log_identification h ha hn
  obtain ⟨b,hb₀⟩ := log_identification h' ha' hn'
  have hm' : mass (onSphere μ h.1) = mass (onSphere ν h'.1) :=
    (sphere_mass h.1).trans (h.2.1.trans (hm.trans (h'.2.1.symm.trans (sphere_mass h'.1).symm)))
  refine sphere_inj h.1 h'.1 (hf.unique (c:=c+a-b) hm' ?_)
  filter_upwards [ha₀,hb₀,he] with w hw hw' hw''
  rw [hw,hw',hw'']
  ring

def RootTests (L M d : ℕ) (F R : ℂ → ℂ) (α : ℝ) (μ : Measure Point) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x, normalizedLog L d F (R x) * lap ψ x) = 2 * Real.pi *
      ((∫ z, extension ψ (coordinate z) ∂μ) - α * ((M:ℝ)/L) * ψ 0)

theorem Formula.roots (hf : Formula K R α) (h : PotentialIdentity L M d F K μ)
    (ha : ∀ w, AnalyticAt ℂ F w) (hn : F ≠ 0) : RootTests L M d F R α μ := by
  intro ψ hψ hc
  obtain ⟨C,hC⟩ := log_identification h ha hn
  let ρ := onSphere μ h.1
  have he : ∀ᵐ x ∂volume, normalizedLog L d F (R x) = limitPotential ρ K (R x) + -C := by
    filter_upwards [hf.transport _ hC] with x hx
    exact (add_neg_cancel_right (normalizedLog L d F (R x)) C).symm.trans
      (congrArg (fun t => t + -C) hx.symm)
  have hm : mass ρ = (M:ℝ)/L := (sphere_mass h.1).trans h.2.1
  have hs : (∫ z, extension ψ z ∂(ρ : Measure (OnePoint ℂ))) =
      ∫ z, extension ψ (coordinate z) ∂μ :=
    coordinate.measurableEmbedding.integral_map (extension ψ)
  rw [pairing_congr he (hf.loc ρ) hψ hc,hf.test ρ ψ hψ hc,hm,← extension_integral,hs]

variable {m : ℕ → ℕ} {D : Equations m} {q : ∀ n, Coeff n (m n)} {σ : Measures m}

theorem family_roots (hf : Formula K R α) (h : Family d K D q σ)
    (n : ℕ) (hn : 0 < n) (i : Sector n (m n)) :
    RootTests n (m n) d ((D n i).eval (q n i)) R α (σ n i) :=
  hf.roots (h.potential n hn i) (h.entire n i) (h.solution n i).1

theorem rational_roots (h : Family d planeKernel D q σ)
    (n : ℕ) (hn : 0 < n) (i : Sector n (m n)) :
    RootTests n (m n) d ((D n i).eval (q n i)) id 0 (σ n i) :=
  family_roots plane_formula h n hn i

theorem sine_open_roots (h : Family d (projectedKernel unwind) D q σ)
    (n : ℕ) (hn : 0 < n) (i : Sector n (m n)) :
    RootTests n (m n) d ((D n i).eval (q n i)) (fun x => log x * I) (1/2) (σ n i) :=
  family_roots sine_formula h n hn i

theorem sine_periodic_roots {t φ : ℝ} {τ : Ends.Values m}
    (h : SineLines t φ τ q) (hs : SineMeasures t φ τ q σ)
    (n : ℕ) (hn : 0 < n) (i : Sector n (m n)) :
    RootTests n (m n) 1 ((sine t φ τ n i).eval (q n i)) (fun x => log x * I) (1/2) (σ n i) :=
  sine_formula.roots (hs n hn i).2 (sine_entire t φ τ q n i) (h n i).2.2.1

theorem hyperbolic_roots {per : Bool} {k s : ℕ} {t b η : ℝ}
    (S : Selected per L M k s t b η) (i : Sector L M) :
    RootTests L M (passes per) (polynomial per L M t b η S.τ S.q i) log (1/2) (S.μ i) :=
  hyperbolic_formula.roots (S.potential i) (polynomial_entire per t b η S.τ S.q i)
    (S.joint i).2.1

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.log_identification
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sphere_inj
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.source_unique
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.log_unique
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.roots
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.family_roots
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.rational_roots
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sine_open_roots
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sine_periodic_roots
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.hyperbolic_roots
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
