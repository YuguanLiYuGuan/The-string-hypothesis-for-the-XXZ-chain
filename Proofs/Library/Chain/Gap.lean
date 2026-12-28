import Principal
import Compare
import Boundary
import Pressure

/-! Spectral gaps and boundary pairings. Subtract a multiple chosen at a
positive-mass atom so no representative is evaluated on a null set. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

open RealPart
variable {b Δ z : ℝ}

theorem peripheral_actual (ha : Access (realStep b Δ z)) {θ : ℝ}
    {x : H} {μ : ℂ} (hx : x ≠ 0) (he : tilt b Δ z θ x = μ • x)
    (hm : lambda b Δ z ≤ ‖μ‖) (ht : |θ| ≤ Real.pi) :
    μ = (lambda b Δ z : ℂ) ∧ θ = 0 ∧ x (base false) ≠ 0 := by
  obtain ⟨_,⟨_,hn,hp,hl⟩,_⟩ := principal_real b Δ z
  exact peripheral ha (lambda_pos _ _ _) hn hp hl hx he hm ht

theorem untwisted (ha : Access (realStep b Δ z))
    {x : H} {μ : ℂ} (hx : x ≠ 0) (he : oneStep b Δ z x = μ • x)
    (hm : lambda b Δ z ≤ ‖μ‖) :
    μ = (lambda b Δ z : ℂ) ∧ x (base false) ≠ 0 := by
  have h := peripheral_actual ha hx (θ := 0) ((congrArg (fun T : H →L[ℂ] H => T x)
    (tilt_zero b Δ z)).trans he) hm (by simp [Real.pi_pos.le])
  exact ⟨h.1,h.2.2⟩

theorem twist_gap_of_access (ha : Access (realStep b Δ z))
    {θ : ℝ} (hθ : 0 < |θ|) (ht : |θ| ≤ Real.pi) :
    spectralRadius ℂ (tilt b Δ z θ) < ENNReal.ofReal (lambda b Δ z) := by
  let : Nontrivial H := ⟨⟨rightEnd,0,rightEnd_ne⟩⟩
  apply gap_of_compact_square (compact_oneStep_sq _ _ _) (lambda_pos b Δ z)
  intro μ x hx he
  by_contra! hm
  exact (abs_pos.mp hθ) (peripheral_actual ha hx he hm ht).2.1

theorem atom_injective (ha : Access (realStep b Δ z))
    {u x : H} {μ : ℂ} (hu : oneStep b Δ z u = (lambda b Δ z : ℂ) • u)
    (hu0 : u ≠ 0) (hx : x ≠ 0) (he : oneStep b Δ z x = μ • x)
    (hm : lambda b Δ z ≤ ‖μ‖) :
    ∃ c : ℂ, c ≠ 0 ∧ x = c • u := by
  obtain ⟨rfl,hx'⟩ := untwisted ha hx he hm
  let c := x (base false) / u (base false)
  have ha' := (untwisted ha hu0 hu hm).2
  refine ⟨c,div_ne_zero hx' ha',sub_eq_zero.mp ?_⟩
  by_contra hne
  have hd : oneStep b Δ z (x - c • u) = (lambda b Δ z : ℂ) • (x - c • u) := by
    rw [map_sub, he,map_smul,hu,smul_sub,smul_comm c]
  apply (untwisted ha hne hd hm).2
  rw [at_atom (mass_base false) (Lp.coeFn_sub x (c • u)), Pi.sub_apply,
    at_atom (mass_base false) (Lp.coeFn_smul c u),Pi.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ ha').symm

def PerronData (b Δ z : ℝ) (u : H) (ψ : StrongDual ℂ H) : Prop :=
  oneStep b Δ z u = (lambda b Δ z : ℂ) • u ∧
  (∀ x, ψ (oneStep b Δ z x) = (lambda b Δ z : ℂ) * ψ x) ∧
  ψ u = 1 ∧
  (∀ μ : ℂ, ∀ x : H, x ≠ 0 → oneStep b Δ z x = μ • x → lambda b Δ z ≤ ‖μ‖ → ψ x ≠ 0) ∧
  leftEnd b z u ≠ 0 ∧ ψ rightEnd ≠ 0

theorem data_of_access (ha : Access (realStep b Δ z)) :
    ∃ u ψ, PerronData b Δ z u ψ := by
  obtain ⟨⟨u,hu,hu0,huT⟩,⟨φ,hn,hp,hl⟩,_⟩ := principal_real b Δ z
  have hr := lambda_pos b Δ z
  have hu' : oneStep b Δ z (I siteLaw u) = (lambda b Δ z : ℂ) • I siteLaw u :=
    (RealPart.eigenvector (r := lambda b Δ z) (f := u) (step_real b Δ z)
      ⟨Module.End.mem_eigenspace_iff.mpr huT, hu0⟩).apply_eq_smul
  have hc : extend φ (I siteLaw u) ≠ 0 := by
    rw [extend_I]
    exact Complex.ofReal_ne_zero.mpr
      (dual_pos ha hr hn hp hl hu hu0 (supports_real_eigen hr huT)).ne'
  let a := (extend φ (I siteLaw u))⁻¹
  let ψ := a • extend φ
  have hψ : ψ (I siteLaw u) = 1 := inv_mul_cancel₀ hc
  refine ⟨I siteLaw u,ψ,hu',?_,hψ,?_,leftEnd_ne b z hu (eigen_atoms ha hr hu hu0 huT false),?_⟩
  · intro x
    have h : extend φ (oneStep b Δ z x) = ↑(lambda b Δ z) * extend φ x :=
      DFunLike.congr_fun (dual_eigen (step_real b Δ z) hl) x
    change a * extend φ (oneStep b Δ z x) = ↑(lambda b Δ z) * (a * extend φ x)
    rw [h,mul_left_comm]
  · intro μ x hx he hm
    obtain ⟨c,hc',rfl⟩ := atom_injective ha hu' (I_ne_zero hu0) hx he hm
    rw [map_smul,hψ,smul_eq_mul,mul_one]
    exact hc'
  · exact mul_ne_zero (inv_ne_zero hc) (rightEnd_pair (φ := φ)
      (fun _ h h' s => dual_pos ha hr hn hp hl h h' s))

end XXZ.AnnalsGibbs.Original
