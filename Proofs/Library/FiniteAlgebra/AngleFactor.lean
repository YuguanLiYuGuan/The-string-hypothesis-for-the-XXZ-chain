import XXZ.PhaseThreeAngleOrders
import XXZ.PhaseThreeAngleAverage
import XXZ.PhaseThreeNear
/-! Step 65 (5), right hand side. All conclusions in this file
concern the stated product itself. Identifying det G with a scalar
multiple of that product is a distinct matrix calculation. -/
noncomputable section
open Finset Polynomial
open scoped Real Classical
namespace XXZ.Step65.Angle
open Step64.Angles Arithmetic Step37

theorem extra_asymptotic {n : ℕ} (hn : 0<n) :
    |((extra n).natDegree:ℝ) - 6/π^2*n*(n.centralBinom:ℝ)*Real.log n| ≤
      22*n*(n.centralBinom:ℝ) := by
  have he : ((extra n).natDegree:ℝ) = 2 * ∑ s ∈ Icc 2 n, a n s := by
    rw [extra_degree,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hh := congrArg (fun k : ℤ => (k:ℝ)) (loss_U n s)
    push_cast at hh
    rw [Nat.cast_mul,hh,a]
    ring
  have ht := abs_le.mp (asymptotic hn)
  rw [he,abs_le]
  simp only [a,div_eq_mul_inv] at *
  constructor <;> linarith [ht.1,ht.2]

def endOrder (n : ℕ) := 4^n - n.centralBinom

def boundary (n : ℕ) : ℂ[X] :=
  (X-C (2:ℂ))^endOrder n * (X-C (-2:ℂ))^endOrder n

theorem boundary_eq (n : ℕ) : boundary n = (X^2-4)^endOrder n := by
  rw [boundary,←mul_pow]
  congr 1
  rw [map_neg,map_ofNat]
  ring

theorem boundary_monic (n : ℕ) : (boundary n).Monic :=
  ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)

theorem boundary_order (n : ℕ) (x : ℝ) :
    rootMultiplicity (x:ℂ) (boundary n) =
      (if x=2 then endOrder n else 0) + (if x= -2 then endOrder n else 0) := by
  have h := (boundary_monic n).ne_zero
  rw [boundary] at h ⊢
  rw [rootMultiplicity_mul h,pow_order _ _ (monic_X_sub_C _),
    pow_order _ _ (monic_X_sub_C _),rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C]
  have h1 : (x:ℂ)=2 ↔ x=2 := by norm_cast
  have h2 : (x:ℂ)= -2 ↔ x= -2 := by norm_cast
  simp [h1,h2,mul_ite]

def corrected (n : ℕ) : ℂ[X] := polyC (xxzPoly n)*boundary n*extra n

theorem poly_ne (n : ℕ) : polyC (xxzPoly n) ≠ 0 := by
  intro e
  exact Near.center_ne n 0 (by rw [e,eval_zero])

theorem corrected_degree (n : ℕ) :
    (corrected n).natDegree = M n + 2*endOrder n +
      ∑ s ∈ Icc 2 n, s.totient * loss n s := by
  rw [corrected,natDegree_mul (mul_ne_zero (poly_ne n) (boundary_monic n).ne_zero)
    (monic_extra n).ne_zero,natDegree_mul (poly_ne n) (boundary_monic n).ne_zero,
    extra_degree,natDegree_polyC,xxzPoly_degree,boundary,
    natDegree_mul ((monic_X_sub_C _).pow _).ne_zero ((monic_X_sub_C _).pow _).ne_zero,
    natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,
    mul_one,two_mul]

theorem corrected_order (n : ℕ) (x : ℝ) :
    rootMultiplicity (x:ℂ) (corrected n) =
      (if x=2 then endOrder n else 0) + (if x= -2 then endOrder n else 0) +
      rootMultiplicity (x:ℂ) (extra n) := by
  have h : ¬ IsRoot (polyC (xxzPoly n)) (x:ℂ) := Near.center_ne n x
  rw [corrected,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (poly_ne n)
      (boundary_monic n).ne_zero) (monic_extra n).ne_zero),
    rootMultiplicity_mul (mul_ne_zero (poly_ne n) (boundary_monic n).ne_zero),
    rootMultiplicity_eq_zero h,zero_add,boundary_order]

theorem corrected_interior {s r : ℕ} (n : ℕ) (hs : 2 ≤ s) (hr : r ∈ numerators s) :
    rootMultiplicity (node s r:ℂ) (corrected n) = if s≤n then loss n s else 0 := by
  have h := interior hs hr
  rw [corrected_order,extra_at hs hr,ite_eq_right h.2.ne,ite_eq_right h.1.ne',zero_add,zero_add]

theorem corrected_endpoint (n : ℕ) (x : ℝ) (h : x=2 ∨ x= -2) :
    rootMultiplicity (x:ℂ) (corrected n) = endOrder n := by
  have he : rootMultiplicity (x:ℂ) (extra n) = 0 := by
    rw [extra_order]
    refine sum_eq_zero fun s hs => ?_
    rw [order_outside (mem_Icc.mp hs).1 (show x≤ -2 ∨ 2≤x by rcases h with rfl|rfl <;> norm_num),
      mul_zero]
  rw [corrected_order,he]
  rcases h with rfl|rfl <;> norm_num

end XXZ.Step65.Angle

