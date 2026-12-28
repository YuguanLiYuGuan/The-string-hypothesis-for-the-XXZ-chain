import XXZ.PhaseThreePrimitiveNormalizedEval
import XXZ.PhaseThreePrimitiveVacuum

/-! The physical transfer matrix on the positive spectral ray, with
q = exp(-η) and Y = exp(2u+3η). The normalization is that of
PhysicalTransferCoefficientOperators.eval_matrix. -/

noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 Step60.Fusion

variable {η u y : ℂ}

def ray (η u : ℂ) := exp (2*u+3*η)

theorem ray_eq (η u : ℂ) : (exp u)^2=(exp (-η))^3*ray η u := by
  rw [ray, ← exp_nat_mul u 2, ← exp_nat_mul (-η) 3, ← exp_add]
  congr 1
  push_cast
  ring

theorem ray_infinite (η : ℝ) :
    Set.Infinite (Set.range fun u : FcParameter => ray η u.val) := by
  apply ((Set.Ioi_infinite (0:ℝ)).image
    (show Set.InjOn (fun u : ℝ => ray η u) (Set.Ioi 0) from ?_)).mono
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  · intro a _ b _ he
    have hx := congrArg norm he
    simp [ray,norm_exp] at hx
    linarith

theorem ray_regular {η : ℝ} (hη : 0 < η) (u : FcParameter) :
    let q := exp (-(η:ℂ))
    1-q^2 ≠ 0 ∧ (exp u.val)^2-q^2 ≠ 0 ∧ ((exp u.val)^2)^2-q^2 ≠ 0 := by
  have nz (r : ℝ) (hr : 0 < r) : sinh r ≠ 0 := by
    rw [← ofReal_sinh,ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hr).ne'
  obtain ⟨h₀,_,h₂,h₃,_⟩ := vacuum_cleared η u.val
  have hn₂ : sinh ((u.val:ℂ)+η) ≠ 0 := by
    rw [← ofReal_add]
    exact nz _ (add_pos u.property hη)
  have hn₃ : sinh (2*(u.val:ℂ)+η) ≠ 0 := by
    simpa only [ofReal_add,ofReal_mul,ofReal_ofNat] using
      nz (2*u.val+η) (by have := u.property; positivity)
  dsimp only
  rw [← h₀, ← h₂, ← h₃]
  have hn := nz _ hη
  exact ⟨mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) hn,
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) (exp_ne_zero _)) hn₂,
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _))
      (pow_ne_zero _ (exp_ne_zero _))) hn₃⟩

private theorem transfer_scale_eq (L : ℕ) (η u y : ℂ) (h : (exp u)^2=(exp (-η))^3*y)
    (hd : sinh (u+η) ≠ 0) :
    let q := exp (-η)
    (q^(3*L))⁻¹ * ((1-q^4*y^2)*(q^3*y-q^2)^(2*L)) *
      (sinh η / sinh (u+η))^(2*L) = transferScalar L q y := by
  let q := exp (-η)
  let z := exp u
  have hn : q ≠ 0 := exp_ne_zero _
  obtain ⟨he,_,hg,_⟩ := vacuum_cleared η u
  have hb : (q^3*y-q^2) * (sinh η / sinh (u+η)) = z*(1-q^2) := by
    unfold q z
    rw [← h, ← hg, ← he]
    field_simp
  have hc : (q^3)⁻¹ * ((q^3*y-q^2) * (sinh η / sinh (u+η)))^2 = y*(1-q^2)^2 := by
    rw [hb, mul_pow]
    change z^2 = q^3*y at h
    rw [h, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hn)]
  change (q^(3*L))⁻¹ * ((1-q^4*y^2)*(q^3*y-q^2)^(2*L)) *
      (sinh η / sinh (u+η))^(2*L) = transferScalar L q y
  calc
    _ = (1-q^4*y^2) * ((q^3)⁻¹ * ((q^3*y-q^2) * (sinh η / sinh (u+η)))^2)^L := by
      simp only [pow_mul,mul_pow,inv_pow]
      ring
    _ = _ := by rw [hc, transferScalar, mul_pow, ← pow_mul]; ring

theorem S_physical (n : ℕ) (η u y : ℂ) (h : (exp u)^2=(exp (-η))^3*y)
    (hx : (exp u)^2-(exp (-η))^2 ≠ 0) (hη : sinh η ≠ 0) :
    S n (exp (-η)) y = transferScalar (2*n) (exp (-η)) y • T n η u := by
  obtain ⟨_,hb,ha,_⟩ := vacuum_cleared η u
  have hd : sinh (u+η) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at ha
    exact hx ha.symm
  have h' : (exp (-η))^3*y-(exp (-η))^2 ≠ 0 := by rwa [← h]
  have ht : exp (-η)*((exp (-η))^3*y-1)/((exp (-η))^3*y-(exp (-η))^2) =
      sinh u / sinh (u+η) := by
    rw [← h, ← hb, ← ha]
    field_simp [exp_ne_zero]
  have hc : (sinh η / sinh (u+η))^2 =
      1 - 2 * cosh η * (sinh u / sinh (u+η)) + (sinh u / sinh (u+η))^2 := by
    field_simp
    rw [sinh_add]
    linear_combination (sinh u)^2 * cosh_sq_sub_sinh_sq η -
      (sinh η)^2 * cosh_sq_sub_sinh_sq u
  have ha' : sinh η / sinh (u+η) * (sinh (u+η) / sinh η) = 1 := by field_simp
  have hb' : sinh η / sinh (u+η) * (sinh u / sinh η) = sinh u / sinh (u+η) := by
    field_simp
  have hz : exp (-η) + (exp (-η))⁻¹ = 2*cosh η := by
    rw [← Complex.exp_neg,neg_neg,two_cosh,add_comm]
  have he : (transferPoly n).map (tr_ev (2*cosh η) (sinh u / sinh (u+η))) =
      (sinh η / sinh (u+η))^(2*(2*n)) • T n η u := by
    rw [tr_transferPoly_ev _ _ _ hc, T, ← transfer_eq_inhomogeneous, ← transfer_scale,
      ha',hb',mul_one]
  rw [S_eval n (exp_ne_zero _) h', ht, hz, he, smul_smul, transfer_scale_eq _ _ _ _ h hd]

end XXZ.Step61.Fixed.Comparison
