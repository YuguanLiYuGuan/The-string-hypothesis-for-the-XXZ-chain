import ProofTriangle
import AnnalsGibbs.OVIIIRatio

/-! Inner-end coefficients in thermal/02_spectrum.tex:354–364.
The input d has indices on the remaining m−1 spins, starting at u+η. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex
set_option maxHeartbeats 1300000
variable (e : Ends)

theorem inner_crossings (v : ℂ) (g : ℝ) {k m : ℕ} (h : k ≤ m) :
    e.cross v 0 (m-k) * e.b g (-e.u v k) + sinh (k*e.η) * e.b g (e.u v (m-k)) =
      e.cross v 0 m * e.b g (-v) ∧
    sinh ((m-k:ℕ)*e.η) * e.b g (-e.u v k) + e.cross v 0 k * e.b g (e.u v (m-k)) =
      e.cross v 0 m * e.b g v := by
  have x := e.b_switch g (2*v+(↑(m-k:ℕ))*e.η) v (k*e.η)
  have y := e.b_minus g (2*v+k*e.η) v ((↑(m-k:ℕ))*e.η)
  have hsum : (↑(m-k:ℕ) : ℂ) = (m:ℂ) - k := Nat.cast_sub h
  simp only [cross,u,Nat.cast_zero, zero_mul,add_zero]
  rw [show 2*v+(↑(m-k:ℕ))*e.η+k*e.η = 2*v+m*e.η by rw [hsum]; ring,
      show 2*v+(↑(m-k:ℕ))*e.η-v = v+↑(m-k:ℕ)*e.η by ring] at x
  rw [show 2*v+k*e.η+↑(m-k:ℕ)*e.η = 2*v+m*e.η by rw [hsum]; ring,
      show v-(2*v+k*e.η) = -(v+k*e.η) by ring] at y
  constructor
  · linear_combination -x
  · linear_combination -y

theorem two_components (v : ℂ) {m k : ℕ} (hk : 0 < k) (hm : k < m)
    (hb : e.b e.minus (e.u v (m-k)) ≠ 0) :
    let d := e.inner v 1 (m-1)
    let b := e.b e.minus
    let z := e.cross v 0 m * b v * b (-v) * d (k-1) / b (e.u v (m-k))
    b v * (e.cross v 0 (m-k)*d k + sinh (k*e.η)*d (k-1)) = z ∧
      b (-v) * (sinh ((m-k:ℕ)*e.η)*d k + e.cross v 0 k*d (k-1)) = z := by
  dsimp only
  have hd := e.in_succ v 1 (m-1) (k-1)
  rw [show k-1+1=k by omega,am,ap,show 1+(k-1)=k by omega,
    show 1+(m-1-1-(k-1))=m-k by omega] at hd
  have h := e.inner_crossings v e.minus hm.le
  rw [hd]
  constructor
  · field_simp
    linear_combination e.b e.minus v * e.inner v 1 (m-1) (k-1) * h.1
  · field_simp
    linear_combination e.b e.minus (-v) * e.inner v 1 (m-1) (k-1) * h.2

#print axioms inner_crossings
#print axioms two_components
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
