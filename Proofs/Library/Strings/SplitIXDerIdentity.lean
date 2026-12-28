import StringsIX.VertDivide
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! In thermal/04_inversion.tex the prime is taken in ζ, with scale
s = rL. For the spectral argument v = (ζ-Dη)/2 the corresponding
scale is 2rL. We keep all factors of two explicit. At a zero of A or
B the weighted derivatives below still have their holomorphic values.

We use deriv_fun_mul, deriv_fun_div and logDeriv_apply in mathlib4
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Lean 4.36, Apache-2.0). -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000

structure Factors (U : Set ℂ) (A B H P : ℂ → ℂ) : Prop where
  left : DifferentiableOn ℂ A U
  right : DifferentiableOn ℂ B U
  den : DifferentiableOn ℂ H U
  nz : ∀ z ∈ U, H z ≠ 0
  eq : ∀ z ∈ U, P z = A z * B z / H z

def scaled (s : ℝ) (F : ℂ → ℂ) (z : ℂ) := logDeriv F z / (s:ℂ)
def weightedA (s : ℝ) (A B H : ℂ → ℂ) (z : ℂ) := deriv A z * B z / H z / (s:ℂ)
def weightedB (s : ℝ) (A B H : ℂ → ℂ) (z : ℂ) := A z * deriv B z / H z / (s:ℂ)
def difference (s : ℝ) (A B H : ℂ → ℂ) (z : ℂ) :=
  (A z * deriv B z - deriv A z * B z) / H z / (2*(s:ℂ))

variable {U : Set ℂ} {A B H P : ℂ → ℂ} {z : ℂ}

theorem Factors.differentiable (h : Factors U A B H P) : DifferentiableOn ℂ P U :=
  ((h.left.mul h.right).div h.den h.nz).congr (fun z hz => h.eq z hz)

theorem Factors.nonzero (h : Factors U A B H P) (hz : z ∈ U) (hp : P z ≠ 0) :
    A z ≠ 0 ∧ B z ≠ 0 := by
  rw [h.eq z hz] at hp
  exact mul_ne_zero_iff.mp (div_ne_zero_iff.mp hp).1

theorem Factors.sum (h : Factors U A B H P) (hu : IsOpen U) (hz : z ∈ U) (s : ℝ) :
    weightedA s A B H z + weightedB s A B H z =
      deriv P z / (s:ℂ) + P z * scaled s H z := by
  have ha := h.left.differentiableAt (hu.mem_nhds hz)
  have hb := h.right.differentiableAt (hu.mem_nhds hz)
  have hd := h.den.differentiableAt (hu.mem_nhds hz)
  have he : P =ᶠ[𝓝 z] (fun x => A x * B x / H x) :=
    (hu.eventually_mem hz).mono fun x hx => h.eq x hx
  have hn := h.nz z hz
  rw [weightedA,weightedB,scaled,logDeriv_apply,he.deriv_eq,
    deriv_fun_div (show DifferentiableAt ℂ (fun x => A x * B x) z from ha.mul hb) hd hn,deriv_fun_mul ha hb,h.eq z hz]
  by_cases hs : (s:ℂ) = 0
  · simp [hs]
  field_simp
  ring

theorem difference_eq (s : ℝ) (A B H : ℂ → ℂ) (z : ℂ) :
    difference s A B H z = (weightedB s A B H z - weightedA s A B H z) / 2 := by
  unfold difference weightedB weightedA
  ring

theorem Factors.split (h : Factors U A B H P) (hu : IsOpen U) (hz : z ∈ U) (s : ℝ) :
    let S := (deriv P z / (s:ℂ) + P z * scaled s H z) / 2
    weightedB s A B H z = S + difference s A B H z ∧
    weightedA s A B H z = S - difference s A B H z := by
  dsimp only
  rw [← h.sum hu hz,difference_eq]
  constructor <;> ring

theorem Factors.cancel (h : Factors U A B H P) (hz : z ∈ U) (hp : P z ≠ 0) (s : ℝ) :
    weightedA s A B H z = P z * scaled s A z ∧
    weightedB s A B H z = P z * scaled s B z := by
  obtain ⟨ha,hb⟩ := h.nonzero hz hp
  simp only [weightedA,weightedB,scaled,logDeriv_apply,h.eq z hz,div_eq_mul_inv]
  constructor
  · rw [show A z * B z * (H z)⁻¹ * (deriv A z * (A z)⁻¹ * (s:ℂ)⁻¹) =
      A z * (A z)⁻¹ * (deriv A z * B z * (H z)⁻¹ * (s:ℂ)⁻¹) by ring,
      mul_inv_cancel₀ ha,one_mul]
  rw [show A z * B z * (H z)⁻¹ * (deriv B z * (B z)⁻¹ * (s:ℂ)⁻¹) =
      B z * (B z)⁻¹ * (A z * deriv B z * (H z)⁻¹ * (s:ℂ)⁻¹) by ring,
      mul_inv_cancel₀ hb,one_mul]

theorem Factors.imbalance (h : Factors U A B H P) (hz : z ∈ U) (hp : P z ≠ 0) (s : ℝ) :
    difference (2*s) A B H z = P z * Segment.Plane.Origin.imbalance s A B z := by
  obtain ⟨ha,hb⟩ := h.cancel hz hp (2*s)
  rw [difference_eq,ha,hb,scaled,scaled,Segment.Plane.Origin.imbalance]
  push_cast
  ring

#print axioms XXZ.StringsIX.SplitIX.Factors.differentiable
#print axioms XXZ.StringsIX.SplitIX.Factors.nonzero
#print axioms XXZ.StringsIX.SplitIX.Factors.sum
#print axioms XXZ.StringsIX.SplitIX.difference_eq
#print axioms XXZ.StringsIX.SplitIX.Factors.split
#print axioms XXZ.StringsIX.SplitIX.Factors.cancel
#print axioms XXZ.StringsIX.SplitIX.Factors.imbalance
end XXZ.StringsIX.SplitIX
end
