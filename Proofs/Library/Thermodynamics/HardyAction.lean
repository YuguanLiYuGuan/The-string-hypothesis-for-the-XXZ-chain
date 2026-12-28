import XXZ.PhaseFourHardyCover
import XXZ.PhaseFourHardyAct

/-! The multiplication operators of the actual matrix family preserve
equivariant sections and act at the centre by their physical matrices. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)


local notation "⟪" x ", " y "⟫" => inner ℂ x y


open Step33 Step37 Step37.FcWronskian Step61.Site.Station
open scoped Matrix.Norms.Operator
open Matrix Metric
variable {n d : ℕ} {R : ℝ} {a : T}
local notation "ρ" => Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)
local notation "F" => EuclideanSpace ℂ (Word n)
variable {M : ℂ → Index n → FcMat n} {V B : ℂ → FcMat n} {ζ : ℂ}
set_option maxHeartbeats 1400000

theorem equivariant (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) (j : Index n) (x : Loop F) :
    times (spin hR (hc.analyticM j)) (generator a (spin hR hc.analyticV) x) =
    generator a (spin hR hc.analyticV) (times (spin hR (hc.analyticM j)) x) := by
  apply gen_commute
  intro t
  rw [spin_eq,spin_eq,spin_eq,z_add,ha,←map_mul,←map_mul,hc.rotate _ (z_mem hR t)]

def operator (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) (j : Index n) :=
  onFixed _ (equivariant ha hR hc j)

theorem on_sections (hd : 0 < d) (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) (j : Index n) :
    (cover hd ha hR hc).sections.Action (operator ha hR hc j) (M 0 j) := by
  constructor
  · apply onFixed_adjoint
    apply form_adjoint
    intro t
    rw [spin_eq,spin_eq,spin_eq,z_neg,←map_star,←map_mul,←map_mul]
    exact congrArg ρ (hc.adjoint _ (z_mem hR t) j).symm
  · intro y hy
    exact pos_times hR (analytic_mat (hc.analyticM j)) (x:=y.val) hy
  · intro y
    apply Subtype.ext
    exact shift_mul _ _ y.val
  · intro y hy
    exact congrArg WithLp.ofLp (const_times hR (analytic_mat (hc.analyticM j)) (x:=y.val) hy)

theorem op_bound (ha : fourier 1 a = ζ) (hR : 0 < R)
    (hc : Step61.Site.Station.Circle d ζ R M V B) (j : Index n) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ t ∈ closedBall (0:ℂ) R, ‖ρ (M t j)‖ ≤ K) :
    ‖operator ha hR hc j‖ ≤ K :=
  (onFixed_le _).trans (times_norm _ hK (fun t => hu _ (z_mem hR t)))

end XXZ.Step65.Hardy
end
