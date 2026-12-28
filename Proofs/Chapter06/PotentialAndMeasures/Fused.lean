import AFYFactor
import AFYCombine
import AFYTailAll

/-! The hypotheses here concern the analytic continuation, the transfer
product and the phase on a single fixed regular interval per radius. They
make no assumptions on the empirical mass of the exceptional regions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ} {S : ι → Set ℝ} {y : ℝ → ℝ} {d : ℕ}

def FusedEstimates (d : ℕ) (F : Filter ι) (N : ι → ℕ) (S : ι → Set ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ (u v s σ : ℝ) (f : ℝ → ℝ) (Ψ : ι → ℂ → ℂ),
      u < v ∧ ContinuousOn f (Icc u v) ∧ (∀ x ∈ Icc u v, 0 < f x) ∧
      (σ = 1 ∨ σ = -1) ∧
      (∀ᶠ i in F, Pairs.Regular (Ψ i) u v s) ∧
      TendstoUniformlyOn (fun i (x : ℝ) => Har.DD (N i) (Ψ i) ((x:ℂ) - s * Complex.I))
        (fun x => -2 * σ * f x) F (Icc u v) ∧
      ∀ᶠ i in F, ∃ A B : Fin d → ℂ → ℂ,
        (∀ j, FusedFactor (N i) C R y u v (A j)) ∧ (∀ j, FusedFactor (N i) C R y u v (B j)) ∧
        (∀ x ∈ S i, 0 < |y x| → |y x| ≤ δ → ∃ φ ψ : ℂ → ℂ,
           Avail ψ x ∧ Tendsto φ (𝓝[≠] (x:ℂ)) (𝓝 (y x : ℂ)) ∧
           ψ =ᶠ[𝓝[≠] (x:ℂ)] fun z => (∏ j, A j (φ z)) / (∏ j, B j (φ z))) ∧
        ∀ x ∈ Icc u v, |y x| ≤ 2 * δ ∧
           Ψ i (x - s * Complex.I) = (∏ j, A j (y x)) / (∏ j, B j (y x))

theorem FusedEstimates.toEnd (h : FusedEstimates d F N S y) (hn : ∀ i, 0 < N i) :
    EndEstimate F N S y := by
  obtain ⟨C,R,hC,hR,h⟩ := h
  refine ⟨d*C,2*(d*(3*C+1)),R,by positivity,by positivity,hR,?_⟩
  filter_upwards [h] with δ hδ
  obtain ⟨u,v,s,σ,f,Ψ,huv,hf,hp,hσ,hreg,hd,hφ⟩ := hδ
  refine ⟨u,v,s,σ,f,Ψ,huv,hf,hp,hσ,hreg,hd,?_⟩
  filter_upwards [hφ] with i hi
  obtain ⟨A,B,ha,hb,hg,hval⟩ := hi
  obtain ⟨a₁,a₂,a₃⟩ := product_control ha (hn i) hC
  obtain ⟨b₁,b₂,b₃⟩ := product_control hb (hn i) hC
  refine ⟨_,_,a₁,b₁,a₂,b₂,hg,?_⟩
  intro x hx
  obtain ⟨hxy,hq⟩ := hval x hx
  refine ⟨hxy,hq,?_⟩
  rw [norm_mul, show -(2*(d*(3*C+1)) * (N i:ℝ)) =
    -(d*(3*C+1)*N i) + -(d*(3*C+1)*N i) by ring, Real.exp_add]
  exact mul_le_mul (a₃ x hx) (b₃ x hx) (Real.exp_pos _).le (norm_nonneg _)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ}
    {κ : Type} [Fintype κ] {coord : κ → ℝ → ℝ}

/-- d=3 for an ordinary row and d=1 for a terminal type. -/
def RowEstimates (d : ℕ) (R : Regime) (P : ∀ n, Measure (Ω n)) (e : Bdry)
    (A : ∀ n, Ω n → Set ℝ) {k : Type} (y : k → ℝ → ℝ) : Prop :=
  ∀ j, FusedEstimates d (Raw.likely P) (fun p => e.r * (p.1+2))
    (fun p => A p.1 p.2 ∩ R.centres e) (y j)

theorem RowEstimates.tight (h : RowEstimates d R P e A coord)
    (hc : CoversEnds R e coord) (hi : ∀ j, Function.Injective (coord j)) :
    EndpointTight R P e A := by
  have he : PositionEstimates R P e A coord := fun j =>
    (h j).toEnd fun _ => Nat.mul_pos e.r_pos (by omega)
  exact he.tight hc hi

theorem AvailableStatement.line_of_fused (h : AvailableStatement rational P e A T)
    (hf : RowEstimates d rational P e A rationalCoord) :
    AvailableLimits rational P e A T :=
  h.2 (hf.tight (coversEnds_rational e) rationalCoord_injective)

theorem AvailableStatement.circle_of_fused {Δ : ℝ} (h : AvailableStatement (trigonometric Δ) P e A T)
    (hf : RowEstimates d (trigonometric Δ) P e A circleCoord) :
    AvailableLimits (trigonometric Δ) P e A T :=
  h.2 (hf.tight (coversEnds_trigonometric Δ e) circleCoord_injective)

theorem AvailableStatement.plane_of_fused {α : ℝ} (h : AvailableStatement (hyperbolic α) P e A T)
    (hf : RowEstimates d (hyperbolic α) P e A hyperbolicCoord) :
    AvailableLimits (hyperbolic α) P e A T :=
  h.2 (hf.tight (coversEnds_hyperbolic α e) hyperbolicCoord_injective)

#print axioms FusedEstimates.toEnd
#print axioms RowEstimates.tight
#print axioms AvailableStatement.line_of_fused
#print axioms AvailableStatement.circle_of_fused
#print axioms AvailableStatement.plane_of_fused
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
