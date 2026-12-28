import XXZ.Paper93BHSDiagonal
import XXZ.Paper93BHSTrace

/-! Lemma 5.4 for the concrete zero weight operators. The only spectral
input is the characteristic polynomial evaluated at regular points, with
one factor per line in the given group. -/
noncomputable section
open Matrix Polynomial Finset Lagrange Filter
open scoped Topology Classical
namespace XXZ.Paper93B.HS
variable {Ω ρ κ : Type} [Fintype Ω] [Fintype ρ] [Fintype κ] [DecidableEq ρ]

def Characteristic (l : ρ → ℂ) (b : Ω → κ → ℂ) : Prop :=
  0 < Fintype.card κ →
    ∀ z : ℂ, z ≠ 0 → (nodal univ l).eval z ≠ 0 →
      (∀ w, (nodal univ (b w)).eval z ≠ 0) →
      ((spin (fun i => (z-l i)⁻¹)).T z⁻¹).charpoly =
        ∏ w, (X - C (let u := CT.polynomialChi (nodal univ l) (nodal univ (b w))
                     u z ^ 2 - deriv u z))

theorem groupData {l : ρ → ℂ} {b : Ω → κ → ℂ}
    (hn : Fintype.card ρ = 2*Fintype.card κ) (h : Characteristic l b) :
    GroupData l b := by
  intro hk
  refine ⟨Words ρ,ρ → Bool,inferInstance,inferInstance,inferInstance,?_⟩
  intro z hz hl hb
  exact ⟨spin (fun i => (z-l i)⁻¹),bounds _ hk hn,h hk z hz hl hb⟩

theorem traceBound_of_characteristic {l : ρ → ℂ} {b : Ω → κ → ℂ}
    (hn : Fintype.card ρ = 2*Fintype.card κ) (h : Characteristic l b) :
    CT.TraceBound l b 2 :=
  traceBound (groupData hn h)

/-- With the enumeration of the polynomial lines supplied, the spin estimates
and the analytic estimates now require only the characteristic polynomial. -/
theorem cauchy_of_characteristic {I L : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, Fintype (L r)]
    [∀ r, Nonempty (L r)] {N : ℕ → ℕ} {F Q : (r : ℕ) → L r → ℂ[X]}
    {φ : ℂ → ℂ} (d : ∀ r, CT.Groups (N r) (I r) (L r) (F r) (Q r))
    (hN : Tendsto N atTop atTop)
    (ht : ∀ r g, Characteristic ((d r).l g) ((d r).b g))
    (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ) :
    Tendsto (fun r => CT.mean (N r) φ (F r) (Q r)) atTop (𝓝 0) :=
  cauchy_of_matrices d hN (fun r g => groupData (by simp) (ht r g)) hc hd

end XXZ.Paper93B.HS
end
