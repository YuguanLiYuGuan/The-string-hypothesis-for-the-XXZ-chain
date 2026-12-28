import XXZ.PhaseFourDetOrbitPlane
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Step 65 orbit §2. A direct calculation of the antiholomorphic
derivative of the scalar projection. Keep the weights Wᵢ separate
until estimating the resulting numerator. -/
noncomputable section
open Complex Polynomial Finset
open scoped Topology Real
namespace XXZ.Step65.Orbits.Annulus
variable {z : ℂ} {f g : ℂ → ℂ} {s : ℕ}

theorem area_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    area (f*g) z = f z*area g z + g z*area f z := by
  simp only [area,fderiv_mul hf hg,add_apply,smul_apply,smul_eq_mul]
  ring

theorem area_holomorphic (hf : DifferentiableAt ℂ f z) : area f z = 0 := by
  have hi : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    simp
  rw [area,(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change I * fderiv ℂ f z 1 - fderiv ℂ f z I = 0
  exact sub_eq_zero.mpr hi.symm

theorem area_sum {G : Fin s → ℂ → ℂ} (h : ∀ i, DifferentiableAt ℝ (G i) z) :
    area (fun t => ∑ i, G i t) z = ∑ i, area (G i) z := by
  simp only [area,fderiv_fun_sum (A:=G) (fun i _ => h i),sum_apply,
    Finset.smul_sum,sum_sub_distrib]

abbrev Rows (s : ℕ) := Fin s → ℂ[X]

def pairing (W : Fin s → ℂ → ℂ) (P : Rows s) (z : ℂ) :=
  ∑ i, W i z * (P i).eval z

def scalar (W : Fin s → ℂ → ℂ) (R G : Rows s) (z : ℂ) :=
  pairing W G z / pairing W R z

variable {W : Fin s → ℂ → ℂ} {R G : Rows s}

theorem pairing_smooth (h : ∀ i, ContDiff ℝ 1 (W i)) (P : Rows s) :
    ContDiff ℝ 1 (pairing W P) := by
  unfold pairing
  simp only [eval_eq_sum,Polynomial.sum]
  fun_prop

theorem scalar_smooth (h : ∀ i, ContDiff ℝ 1 (W i)) (hR : ∀ z, pairing W R z ≠ 0)
    (G : Rows s) : ContDiff ℝ 1 (scalar W R G) := by
  unfold scalar
  simp only [div_eq_mul_inv]
  exact (pairing_smooth h G).mul ((pairing_smooth h R).inv hR)

theorem area_pairing (h : ∀ i, ContDiff ℝ 1 (W i)) (P : Rows s) (z : ℂ) :
    area (pairing W P) z = ∑ i, area (W i) z * (P i).eval z := by
  let p (i : Fin s) := fun t => (P i).eval t
  have hp (i) : DifferentiableAt ℂ (p i) z := ((P i).hasDerivAt z).differentiableAt
  have hw (i) : DifferentiableAt ℝ (W i) z := (h i).differentiable one_ne_zero _
  apply (area_sum (G:=fun i => W i * p i)
    (fun i => (hw i).mul ((hp i).restrictScalars ℝ))).trans
  refine sum_congr rfl fun i _ => ?_
  rw [area_mul (hw i) ((hp i).restrictScalars ℝ),area_holomorphic (hp i),
    mul_zero,zero_add,mul_comm]

theorem pairing_mul (hR : pairing W R z ≠ 0) (G : Rows s) :
    pairing W R z * scalar W R G z = pairing W G z := by
  rw [scalar,mul_div_cancel₀ _ hR]

theorem area_scalar (h : ∀ i, ContDiff ℝ 1 (W i)) (hR : ∀ z, pairing W R z ≠ 0)
    (G : Rows s) (z : ℂ) :
    pairing W R z * area (scalar W R G) z =
      ∑ i, area (W i) z * ((G i).eval z - scalar W R G z * (R i).eval z) := by
  have he : pairing W R * scalar W R G = pairing W G :=
    funext fun t => pairing_mul (hR t) G
  have he' := area_mul ((pairing_smooth h R).differentiable one_ne_zero z)
    ((scalar_smooth h hR G).differentiable one_ne_zero z)
  rw [he,area_pairing h,area_pairing h] at he'
  rw [←sub_eq_iff_eq_add] at he'
  rw [←he',Finset.mul_sum,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem projection_residual (hR : pairing W R z ≠ 0) (G : Rows s) (j : Fin s) :
    pairing W R z * ((G j).eval z - scalar W R G z * (R j).eval z) =
      ∑ i, W i z * ((R i).eval z * (G j).eval z - (G i).eval z * (R j).eval z) := by
  rw [mul_sub,←mul_assoc,pairing_mul hR,pairing,pairing,
    Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem weighted_bound {V Q : Fin s → ℂ} {d : Fin s → ℝ} {A B T : ℝ}
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hw : ∀ i, A * ‖V i‖ ≤ T*d i) (hb : ∀ i, d i * ‖Q i‖ ≤ B) :
    A * ‖∑ i, V i * Q i‖ ≤ s*T*B := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hA).trans
  rw [Finset.mul_sum]
  apply le_trans (b:=∑ _ : Fin s, T*B)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul,←mul_assoc]
    apply (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) hT
  simp [mul_assoc]

theorem ratio_bound {D X : ℂ} {V Q : Fin s → ℂ} {d : Fin s → ℝ} {A B K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hD : D ≠ 0) (he : D*X = ∑ i, V i*Q i)
    (hw : ∀ i, A * ‖V i‖ ≤ K*‖D‖*d i) (hb : ∀ i, d i * ‖Q i‖ ≤ B) :
    A * ‖X‖ ≤ s*K*B := by
  have hh := weighted_bound hA (mul_nonneg hK (norm_nonneg _)) hw hb
  rw [←he,norm_mul,mul_left_comm] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hD)
  exact hh.trans (le_of_eq (by ring))

structure Estimate (W : Fin s → ℂ → ℂ) (R G : Rows s) (z : ℂ)
    (d : Fin s → ℝ) (U V K H δ : ℝ) : Prop where
  nonzero : pairing W R z ≠ 0
  upper : 0 < U
  nonneg : 0 ≤ K
  weights : ∀ i, 0 ≤ d i
  first : ∀ i, U * ‖W i z‖ ≤ K*‖pairing W R z‖*d i
  second : ∀ i, (U*(1+‖z‖)) * ‖area (W i) z‖ ≤ K*‖pairing W R z‖*d i
  size : ∀ i, d i * ‖(G i).eval z‖ ≤ H*V
  wedge : ∀ i j, (d i*d j) * ‖(R i).eval z * (G j).eval z - (G i).eval z * (R j).eval z‖ ≤
    δ*(U*V)

variable {d : Fin s → ℝ} {U V K H δ : ℝ}

theorem Estimate.value (h : Estimate W R G z d U V K H δ) :
    U * ‖scalar W R G z‖ ≤ s*K*(H*V) :=
  ratio_bound h.upper.le h.nonneg h.nonzero (V:=fun i => W i z) (Q:=fun i => (G i).eval z)
    (pairing_mul h.nonzero G) h.first h.size

theorem Estimate.residual (h : Estimate W R G z d U V K H δ) (j : Fin s) :
    d j * ‖(G j).eval z - scalar W R G z * (R j).eval z‖ ≤ s*K*δ*V := by
  apply le_of_mul_le_mul_left _ h.upper
  rw [←mul_assoc]
  apply le_trans (b:=s*K*(δ*(U*V)))
  · apply ratio_bound (mul_nonneg h.upper.le (h.weights j)) h.nonneg h.nonzero
      (projection_residual h.nonzero G j) (d:=fun i => d i*d j) _ (fun i => h.wedge i j)
    intro i
    rw [mul_assoc,mul_comm (d j),←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.first i) (h.weights j)
  exact le_of_eq (by ring)

theorem Estimate.derivative (h : Estimate W R G z d U V K H δ)
    (hw : ∀ i, ContDiff ℝ 1 (W i)) (hR : ∀ z, pairing W R z ≠ 0) :
    U * (1+‖z‖) * ‖area (scalar W R G) z‖ ≤ (s*K)^2*δ*V := by
  apply le_trans (ratio_bound (mul_nonneg h.upper.le (by positivity)) h.nonneg h.nonzero
    (area_scalar hw hR G z) h.second h.residual)
  exact le_of_eq (by ring)

end XXZ.Step65.Orbits.Annulus
