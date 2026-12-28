import XXZ.PhaseThreeAnglePrimitive

/-! Multiplicities in the explicit correction polynomial in Step 65 (5).
No identification of the determinant with this polynomial is assumed. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace XXZ.Step65.Angle
open Step64.Angles

theorem prod_order {ι : Type*} (S : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i, (f i).Monic) (x : ℂ) :
    rootMultiplicity x (∏ i ∈ S, f i) = ∑ i ∈ S, rootMultiplicity x (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [prod_insert ha,sum_insert ha,rootMultiplicity_mul
      (mul_ne_zero (hf a).ne_zero (monic_prod_of_monic S f (fun i _ => hf i)).ne_zero),ih]

theorem pow_order (x : ℂ) (f : ℂ[X]) (hf : f.Monic) (k : ℕ) :
    rootMultiplicity x (f^k) = k * rootMultiplicity x f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (hf.pow k).ne_zero hf.ne_zero),
      ih,Nat.succ_mul]

theorem order (s : ℕ) (x : ℝ) :
    rootMultiplicity (x:ℂ) (psi s) =
      ∑ r ∈ numerators s, if x=node s r then 1 else 0 := by
  rw [psi,prod_order _ _ (fun _ => monic_X_sub_C _)]
  simp only [rootMultiplicity_X_sub_C,Complex.ofReal_inj]

theorem order_at {s r t : ℕ} (hs : 2 ≤ s) (hr : r ∈ numerators s) (ht : 2 ≤ t) :
    rootMultiplicity (node s r:ℂ) (psi t) = if s=t then 1 else 0 := by
  rw [order]
  split
  next h =>
    subst t
    rw [sum_eq_single_of_mem r hr (fun j hj h => ite_eq_right (fun he =>
      h (unique hs hr hs hj he).2.symm))]
    exact ite_eq_left rfl
  next h => exact sum_eq_zero fun j hj => ite_eq_right (fun he => h (unique hs hr ht hj he).1)

theorem order_outside {s : ℕ} (hs : 2 ≤ s) {x : ℝ} (hx : x ≤ -2 ∨ 2 ≤ x) :
    rootMultiplicity (x:ℂ) (psi s) = 0 := by
  rw [order]
  refine sum_eq_zero fun j hj => ?_
  have h := interior hs hj
  exact ite_eq_right (by rintro rfl; rcases hx with h'|h' <;> linarith [h.1,h.2])

/-- d_s in (5), twice the number of complete orbits, with multiplicity. -/
def loss (n s : ℕ) := 4 * ∑ j ∈ range (n/s+1), j*(2*n).choose (n-j*s)

theorem loss_U (n s : ℕ) : (loss n s:ℤ) = 2*U n s := by
  simp only [loss,U,N,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
  ring

def extra (n : ℕ) : ℂ[X] := ∏ s ∈ Icc 2 n, (psi s)^loss n s

theorem monic_extra (n : ℕ) : (extra n).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (monic i).pow _)

theorem extra_degree (n : ℕ) :
    (extra n).natDegree = ∑ s ∈ Icc 2 n, s.totient * loss n s := by
  rw [extra,natDegree_prod _ _ (fun i _ => ((monic i).pow _).ne_zero)]
  refine sum_congr rfl fun s _ => ?_
  rw [natDegree_pow,degree,mul_comm]

theorem extra_order (n : ℕ) (x : ℝ) :
    rootMultiplicity (x:ℂ) (extra n) =
      ∑ s ∈ Icc 2 n, loss n s * rootMultiplicity (x:ℂ) (psi s) := by
  rw [extra,prod_order _ _ (fun i => (monic i).pow _)]
  exact sum_congr rfl fun s _ => pow_order _ _ (monic s) _

theorem extra_at {n s r : ℕ} (hs : 2 ≤ s) (hr : r ∈ numerators s) :
    rootMultiplicity (node s r:ℂ) (extra n) = if s ≤ n then loss n s else 0 := by
  rw [extra_order]
  trans ∑ t ∈ Icc 2 n, if s=t then loss n t else 0
  · refine sum_congr rfl fun t ht => ?_
    rw [order_at hs hr (mem_Icc.mp ht).1,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq]
  simp [hs]

end XXZ.Step65.Angle

