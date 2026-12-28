import XXZ.Paper93BHSGaudin
import XXZ.Paper93BHSSchur
import XXZ.Paper93BCTLimit

/-! Lemma 5.4, from the matrix identities on each group to uniform sampling.
The assumptions on the matrices are used only for k > 0 away from the poles.
The characteristic polynomial counts repetitions. -/
noncomputable section
open Matrix Polynomial Finset MeasureTheory Lagrange Filter
open scoped Topology
namespace XXZ.Paper93B.HS
open Step61.Site.Fusion.Spin.Pass
variable {ι τ Ω ρ κ : Type} [Fintype ι] [Fintype τ] [Fintype Ω] [Fintype ρ] [Fintype κ]

/-- Use the Hilbert–Schmidt identities after multiplying by the dimension of W. -/
theorem Bounds.of_exact {A : Operators ι τ} {k : ℕ} (hk : 0 < k)
    {R : ℝ} (hr : 0 ≤ R) (s : ℂ)
    (hh : square A.H = (Fintype.card ι:ℝ)*((2*k*R - ‖s‖^2)/(4*(2*(k:ℝ)-1))))
    (hel : square A.EL = (Fintype.card ι:ℝ)*R/2)
    (her : square A.ER = (Fintype.card ι:ℝ)*R/2)
    (hfl : square A.FL = (Fintype.card ι:ℝ)*R/2)
    (hfr : square A.FR = (Fintype.card ι:ℝ)*R/2)
    (he : square A.E = (Fintype.card ι:ℝ)*k) :
    Bounds A k R :=
  ⟨h_le (Nat.cast_nonneg _) hk hr (sq_nonneg _) hh,hel.le,her.le,hfl.le,hfr.le,he.le⟩

theorem sum_abs [DecidableEq ι] {A : Operators ι τ} {k : ℕ} {R : ℝ}
    (b : Bounds A k R) (hk : 0 < k) (hr : 0 ≤ R)
    {c : ℂ} {Λ : Ω → ℂ}
    (hc : (A.T c).charpoly = ∏ a, (X - C (Λ a))) :
    (∑ a, ‖Λ a‖) ≤ (Fintype.card Ω:ℝ)*(2*(R+(k:ℝ)*‖c‖^2)) :=
  eigenvalue_bound b hk hr (schur _) hc

/-- The matrix input on one group, with the polynomial form of χ.
Only values off the finite set of poles are used. -/
def GroupData (l : ρ → ℂ) (b : Ω → κ → ℂ) : Prop :=
  0 < Fintype.card κ →
    ∃ (ι τ : Type) (_ : Fintype ι) (_ : Fintype τ) (_ : DecidableEq ι),
      ∀ z : ℂ, z ≠ 0 → (nodal univ l).eval z ≠ 0 →
        (∀ w, (nodal univ (b w)).eval z ≠ 0) →
        ∃ A : Operators ι τ, Bounds A (Fintype.card κ) (CT.squareSum l z) ∧
          (A.T z⁻¹).charpoly = ∏ w, (X - C
            (let u := CT.polynomialChi (nodal univ l) (nodal univ (b w))
             u z ^ 2 - deriv u z))

private theorem ae_nodal (l : ρ → ℂ) :
    ∀ᵐ z ∂(volume : Measure ℂ), (nodal univ l).eval z ≠ 0 := by
  have h : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ≠ l i :=
    ae_all_iff.mpr fun i => Measure.ae_ne _ _
  filter_upwards [h] with z hz
  exact eval_nodal_not_at_node fun i _ => hz i

theorem traceBound {l : ρ → ℂ} {b : Ω → κ → ℂ} (h : GroupData l b) :
    CT.TraceBound l b 2 := by
  intro hk
  obtain ⟨I,J,fi,fj,de,hm⟩ := h hk
  have hb : ∀ᵐ z ∂(volume : Measure ℂ), ∀ w, (nodal univ (b w)).eval z ≠ 0 :=
    ae_all_iff.mpr fun w => ae_nodal (b w)
  filter_upwards [ae_nodal l,hb,Measure.ae_ne (volume : Measure ℂ) 0] with z hl hp hz
  obtain ⟨A,ha,hc⟩ := hm z hz hl hp
  refine sum_abs (Λ:=fun w => CT.Lambda l (b w) z) ha hk (CT.squareSum_nonneg _ _) ?_
  rw [hc]
  refine prod_congr rfl fun w _ => ?_
  rw [CT.Lambda_eq l (b w) hl (hp w)]

/-- Lemma 5.4 conditional on group enumeration, characteristic polynomials and
the Hilbert–Schmidt bounds. The constant 2 is independent of n and the group. -/
theorem cauchy_of_matrices {I L : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, Fintype (L r)]
    [∀ r, Nonempty (L r)] {N : ℕ → ℕ} {F Q : (r : ℕ) → L r → ℂ[X]}
    {φ : ℂ → ℂ} (d : ∀ r, CT.Groups (N r) (I r) (L r) (F r) (Q r))
    (hN : Tendsto N atTop atTop) (ht : ∀ r g, GroupData ((d r).l g) ((d r).b g))
    (hc : HasCompactSupport φ) (hd : ContDiff ℝ 1 φ) :
    Tendsto (fun r => CT.mean (N r) φ (F r) (Q r)) atTop (𝓝 0) :=
  CT.cauchy d hN (by norm_num : (0:ℝ) ≤ 2) (fun r g => traceBound (ht r g)) hc hd

end XXZ.Paper93B.HS
end
