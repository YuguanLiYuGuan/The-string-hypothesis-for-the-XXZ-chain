import XXZ.PhaseThreePrimitiveFused

/-! Step 26 §3, coefficients of W after multiplication by any finite
list of factors 1 ± q^a Y and 1 ± q^a / Y with a > 0. A single power
of Y per factor of the second type suffices for the formal expansion. -/

noncomputable section
open PowerSeries
namespace XXZ.Step61.Fixed.Comparison.Fused
open RealizedSeries

variable {n : ℕ}

/-- The magnitude of the shift is k+1. -/
structure Factor where
  k : ℕ
  negative : Bool
  inverse : Bool

def Factor.series (d : Factor) (p : Line n) : ℂ⟦X⟧ :=
  let a := C (p.q^(d.k+1))
  if d.inverse then
    if d.negative then X - a else X + a
  else
    if d.negative then 1 - a * X else 1 + a * X

def clearing (p : Line n) (D : List Factor) : ℂ⟦X⟧ := (D.map (fun d => d.series p)).prod

def offset (D : List Factor) := (D.filter (fun d => d.inverse)).length

def expanded (p : Line n) (j : ℕ) (D : List Factor) : ℂ⟦X⟧ :=
  clearing p D * (if Even j then 1 + X else 1) * C (p.q^((j+1)*(2*n))) *
    t p (-(j:ℤ)) j

/-- Coefficient of Y^k in the cleared value of -Z_j(Y)/2. -/
def W (p : Line n) (j : ℕ) (D : List Factor) (k : ℤ) : ℂ :=
  let r := k + ↑(2*n + offset D)
  if 0 ≤ r then coeff r.toNat (expanded p j D) else 0

/-- All exponents from -L through 3L, L = 2n. -/
def test (p : Line n) (j : ℕ) (D : List Factor) (i : Fin (4*(2*n)+1)) :=
  W p j D ((i:ℤ) - ↑(2*n))

theorem factor_mem (n : ℕ) (d : Factor) :
    RealizedSeries (fun p : Line n => d.series p) := by
  have h := C_mem ((Realized.q (n := n)).pow (d.k+1))
  by_cases hi : d.inverse
  · by_cases hn : d.negative
    · simpa [Factor.series,hi,hn] using X_mem.sub h
    · simpa [Factor.series,hi,hn] using X_mem.add h
  by_cases hn : d.negative
  · simpa [Factor.series,hi,hn] using one.sub (h.mul X_mem)
  · simpa [Factor.series,hi,hn] using one.add (h.mul X_mem)

theorem clearing_mem (n : ℕ) (D : List Factor) :
    RealizedSeries (fun p : Line n => clearing p D) := by
  induction D with
  | nil => exact one
  | cons d D ih =>
    simp only [clearing, List.map_cons,List.prod_cons]
    exact (factor_mem n d).mul ih

theorem expanded_mem (n j : ℕ) (D : List Factor) :
    RealizedSeries (fun p : Line n => expanded p j D) := by
  have h : RealizedSeries (fun _ : Line n => (if Even j then 1 + X else 1)) := by
    split
    · exact one.add X_mem
    · exact one
  exact (((clearing_mem n D).mul h).mul (C_mem (Realized.q.pow ((j+1)*(2*n))))).mul
    (t_mem n _ _)

theorem W_mem (n j : ℕ) (D : List Factor) (k : ℤ) :
    Realized (fun p : Line n => W p j D k) := by
  simp only [W]
  split
  · exact expanded_mem n j D _
  · exact Realized.zero

theorem test_mem (n j : ℕ) (D : List Factor) (i : Fin (4*(2*n)+1)) :
    Realized (fun p : Line n => test p j D i) := W_mem n j D _

/-- Coefficient of Y^k in Y^(-h) B(Y). -/
def shifted (B : Polynomial ℂ) (h : ℕ) (k : ℤ) : ℂ :=
  if 0 ≤ k + h then B.coeff (k+h).toNat else 0

end XXZ.Step61.Fixed.Comparison.Fused
