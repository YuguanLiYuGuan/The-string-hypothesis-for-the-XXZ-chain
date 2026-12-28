import XXZ.PhaseThreePrimitiveReciprocal

/-! Step 20 (4)–(5) at a fixed spectral point and the corresponding
bounded-degree polynomial after clearing denominators. The scalar b and
U here, just like their series, include the factor -Y^L/2. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n : ℕ}

def bValue (p : Line n) (a : ℤ) (z : ℂ) :=
  p.q^(-a*(2*n:ℕ)) * (1-p.q^a*z)^(2*(2*n)+1) * (1+p.q^a*z)⁻¹

def invValue (p : Line n) (a : ℤ) (z : ℂ) :=
  p.q^(a*(2*n:ℕ)) * (1+p.q^a*z) * ((1-p.q^a*z)⁻¹)^(2*(2*n)+1)

def uValue (p : Line n) (a : ℤ) (z : ℂ) :=
  p.q^(-a*(2*n:ℕ)) * p.transfer (p.q^(a-2)*z) *
    (1+p.q^(a-1)*z)⁻¹ * (1+p.q^(a+1)*z)⁻¹

def pairValue (p : Line n) (l : ℤ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (bValue p l z,0)
  | k+1 =>
    let a := l+2*(k:ℤ)
    let r := pairValue p l z k
    (invValue p a z * (uValue p (a+1) z * r.1 - bValue p (a+2) z * r.2),r.1)

/-- Y^L times the normalized fused transfer -Z_j(Y)/2. -/
def value (p : Line n) (j : ℕ) (z : ℂ) :=
  (if Even j then 1+z else 1) * p.q^((j+1)*(2*n)) * (pairValue p (-(j:ℤ)) z j).1

private theorem shift_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => shift p a) (fun p z => p.q^a*z) :=
  (Clears.constant (fun p : Line n => p.q^a)).mul (Clears.X_mem n)

private theorem S_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => Sshift p a) (fun p z => p.transfer (p.q^a*z)) := by
  unfold Sshift Line.transfer
  simp_rw [mul_comm _ (Line.charge _ _)]
  exact Clears.sum _ (fun k p => PowerSeries.C (p.charge k) * (shift p a)^k)
    (fun k p z => p.charge k * (p.q^a*z)^k)
    (fun k => (Clears.constant (fun p : Line n => p.charge k)).mul ((shift_clears n a).pow k))

private theorem b_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => b p a) (fun p => bValue p a) :=
  ((Clears.constant (fun p : Line n => p.q^(-a*(2*n:ℕ)))).mul
    (((Clears.one n).sub (shift_clears n a)).pow (2*(2*n)+1))).mul (plus_clears n a)

private theorem binv_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => binv p a) (fun p => invValue p a) :=
  ((Clears.constant (fun p : Line n => p.q^(a*(2*n:ℕ)))).mul
    ((Clears.one n).add (shift_clears n a))).mul ((minus_clears n a).pow (2*(2*n)+1))

private theorem U_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => U p a) (fun p => uValue p a) :=
  (((Clears.constant (fun p : Line n => p.q^(-a*(2*n:ℕ)))).mul (S_clears n (a-2))).mul
    (plus_clears n (a-1))).mul (plus_clears n (a+1))

private theorem pair_clears (n : ℕ) (l : ℤ) (k : ℕ) :
    Clears (fun p : Line n => (pair p l k).1) (fun p z => (pairValue p l z k).1) ∧
    Clears (fun p : Line n => (pair p l k).2) (fun p z => (pairValue p l z k).2) := by
  induction k with
  | zero => exact ⟨b_clears n l,Clears.zero n⟩
  | succ k ih =>
    let a := l + 2*(k:ℤ)
    exact ⟨(binv_clears n a).mul (((U_clears n (a+1)).mul ih.1).sub
      ((b_clears n (a+2)).mul ih.2)),ih.1⟩

theorem uniform_polynomial (n j : ℕ) :
    ∃ (D : List Factor) (K : ℂ[X]) (d : ℕ) (P : Line n → ℂ[X]), K.coeff 0 = 1 ∧
      ∀ p, (P p).natDegree ≤ d ∧
        (P p : PowerSeries ℂ) = (K : PowerSeries ℂ) * expanded p j D ∧
        ∀ z, GoodPoint p z →
          (P p).eval z = K.eval z * ((clearPoly p D).eval z * value p j z) := by
  have he : Clears (fun _ : Line n => if Even j then 1 + PowerSeries.X else 1)
      (fun _ z => if Even j then 1+z else 1) := by
    by_cases h : Even j
    · simpa only [h,↓reduceIte] using (Clears.one n).add (Clears.X_mem n)
    · simpa only [h,↓reduceIte] using Clears.one n
  have hr := (he.mul (Clears.constant (fun p : Line n => p.q^((j+1)*(2*n))))).mul
    (pair_clears n (-(j:ℤ)) j).1
  obtain ⟨D,K,d,P,hK,hP⟩ := hr
  refine ⟨D,K,d,P,hK,fun p => ⟨(hP p).1,?_,?_⟩⟩
  · rw [(hP p).2.1,Polynomial.coe_mul,clearPoly_series]
    simp only [expanded,t,mul_assoc]
  · intro z hz
    rw [(hP p).2.2 z hz,eval_mul,mul_assoc]
    rfl

end XXZ.Step61.Fixed.Comparison.Fused
