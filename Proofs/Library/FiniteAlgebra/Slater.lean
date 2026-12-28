import XXZ.PhaseThreeDouble
import XXZ.Step37Group

/-! Step 61 rank, §3. The row sign and the reversal of the columns
do not depend on the word v in the double-occupation block. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n b : ℕ}

theorem slater_reindex (hb : 2*b ≤ n) (p : Pairing n) (w : Word n)
    (x : Fin n → ℝ) (e : Equiv.Perm (Fin n))
    (he : ∀ i, node p (cmp_ord w (e i)) = x i) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v : Fin b.centralBinom,
      slaterMatrix p (Input.W n b hb v) w = c * Double.alt (Double.d hb v) x := by
  let f := Equiv.refl (Fin n)
  let t : Equiv.Perm (Fin n) := Fin.revPerm
  have hL : 0 < ∏ a ∈ w.val, lead p a := prod_pos fun a _ => pair_lead_pos p a
  refine ⟨(∏ a ∈ w.val, lead p a) * (grp_eps f e * grp_eps f t),
    mul_ne_zero hL.ne' (mul_ne_zero (grp_eps_ne_zero _ _) (grp_eps_ne_zero _ _)),?_⟩
  intro v
  let A := (alt_nodeMatrix p w).submatrix id (ord (Input.W n b hb v))
  have hD : Double.alt (Double.d hb v) x = (A.submatrix e t).det := by
    unfold Double.alt
    congr 1
    ext i j
    change (Polynomial.Chebyshev.S ℝ ((Input.site hb v j.rev).val : ℤ)).eval (x i) =
      (Polynomial.Chebyshev.S ℝ ((ord (Input.W n b hb v) j.rev).val : ℤ)).eval
        (node p (cmp_ord w (e i)))
    rw [Input.site_eq_ord,he]
  rw [hD,grp_det_submatrix f,alt_slater_eq_nodeMatrix]
  change _ * A.det = _
  have h0 := grp_eps_mul_self f e
  have h1 := grp_eps_mul_self f t
  simp only [mul_assoc]
  congr 1
  calc
    A.det = grp_eps f e * grp_eps f e * (grp_eps f t * grp_eps f t) * A.det := by
      rw [h0,h1,one_mul,one_mul]
    _ = _ := by ring
end XXZ.Step61.Fixed

