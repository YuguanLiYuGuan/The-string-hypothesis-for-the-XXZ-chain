import XXZ.PhaseThreePrimitiveSeries

/-! Step 20, equations (4) and (5), with each b, U, T multiplied
by -Y^L/2, L = 2n. Their lowest Y exponents are then nonnegative.
All expansions used here are formal. -/

noncomputable section
open PowerSeries Finset
namespace XXZ.Step61.Fixed.Comparison.Fused
open RealizedSeries

variable {n : ℕ}

def shift (p : Line n) (a : ℤ) : ℂ⟦X⟧ := C (p.q^a) * X

def plus (p : Line n) (a : ℤ) : ℂ⟦X⟧ := 1 + shift p a
def minus (p : Line n) (a : ℤ) : ℂ⟦X⟧ := 1 - shift p a

def Sshift (p : Line n) (a : ℤ) : ℂ⟦X⟧ :=
  ∑ k ∈ range (2*(2*n)+2+1), C (p.charge k) * shift p a ^ k

def b (p : Line n) (a : ℤ) : ℂ⟦X⟧ :=
  C (p.q^(-a*(2*n:ℕ))) * minus p a ^ (2*(2*n)+1) * (plus p a)⁻¹

def binv (p : Line n) (a : ℤ) : ℂ⟦X⟧ :=
  C (p.q^(a*(2*n:ℕ))) * plus p a * ((minus p a)⁻¹) ^ (2*(2*n)+1)

def U (p : Line n) (a : ℤ) : ℂ⟦X⟧ :=
  C (p.q^(-a*(2*n:ℕ))) * Sshift p (a-2) * (plus p (a-1))⁻¹ * (plus p (a+1))⁻¹

def pair (p : Line n) (l : ℤ) : ℕ → ℂ⟦X⟧ × ℂ⟦X⟧
  | 0 => (b p l, 0)
  | k+1 =>
    let a := l + 2*(k:ℤ)
    let r := pair p l k
    (binv p a * (U p (a+1) * r.1 - b p (a+2) * r.2), r.1)

/-- The normalized value of T on the consecutive range l,l+2,...,l+2k. -/
def t (p : Line n) (l : ℤ) (k : ℕ) : ℂ⟦X⟧ := (pair p l k).1

theorem shift_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => shift p a) :=
  (C_mem (Realized.qpow a)).mul X_mem

theorem plus_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => plus p a) :=
  one.add (shift_mem n a)

theorem minus_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => minus p a) :=
  one.sub (shift_mem n a)

theorem plus_inv_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => (plus p a)⁻¹) :=
  (plus_mem n a).inv (by simp [plus,shift])

theorem minus_inv_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => (minus p a)⁻¹) :=
  (minus_mem n a).inv (by simp [minus,shift])

theorem Sshift_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => Sshift p a) :=
  RealizedSeries.sum _ (W := fun k p => C (p.charge k) * shift p a ^ k)
    (fun k _ => (C_mem (Realized.charge k)).mul ((shift_mem n a).pow k))

theorem b_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => b p a) :=
  ((C_mem (Realized.qpow _)).mul ((minus_mem n a).pow _)).mul (plus_inv_mem n a)

theorem binv_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => binv p a) :=
  ((C_mem (Realized.qpow _)).mul (plus_mem n a)).mul ((minus_inv_mem n a).pow _)

theorem U_mem (n : ℕ) (a : ℤ) :
    RealizedSeries (fun p : Line n => U p a) :=
  (((C_mem (Realized.qpow _)).mul (Sshift_mem n (a-2))).mul
    (plus_inv_mem n (a-1))).mul (plus_inv_mem n (a+1))

theorem t_mem (n : ℕ) (l : ℤ) (k : ℕ) :
    RealizedSeries (fun p : Line n => t p l k) := by
  suffices RealizedSeries (fun p : Line n => (pair p l k).1) ∧
      RealizedSeries (fun p : Line n => (pair p l k).2) from this.1
  induction k with
  | zero => exact ⟨b_mem n l,zero⟩
  | succ k ih =>
    let a := l + 2*(k:ℤ)
    exact ⟨(binv_mem n a).mul (((U_mem n (a+1)).mul ih.1).sub
      ((b_mem n (a+2)).mul ih.2)),ih.1⟩

theorem b_binv (p : Line n) (a : ℤ) : b p a * binv p a = 1 := by
  have hp := PowerSeries.inv_mul_cancel (plus p a) (by simp [plus,shift])
  have hm := PowerSeries.mul_inv_cancel (minus p a) (by simp [minus,shift])
  have hq : p.q^(-a*(2*n:ℕ)) * p.q^(a*(2*n:ℕ)) = 1 := by
    rw [neg_mul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ p.q_ne)]
  unfold b binv
  calc
    _ = C (p.q^(-a*(2*n:ℕ)) * p.q^(a*(2*n:ℕ))) * ((plus p a)⁻¹ * plus p a) *
        (minus p a * (minus p a)⁻¹) ^ (2*(2*n)+1) := by rw [map_mul,mul_pow]; ring
    _ = 1 := by rw [hp,hm,hq,map_one,one_pow,mul_one,mul_one]

theorem recurrence (p : Line n) (l : ℤ) (k : ℕ) :
    let a := l + 2*(k:ℤ)
    b p a * t p l (k+1) =
      U p (a+1) * t p l k - b p (a+2) * (pair p l k).2 := by
  dsimp only [t,pair]
  rw [← mul_assoc, b_binv, one_mul]

end XXZ.Step61.Fixed.Comparison.Fused
