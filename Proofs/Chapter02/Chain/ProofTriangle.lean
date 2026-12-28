import AnnalsGibbs.FuseVIINormalize
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! thermal/02_spectrum.tex:332–335 and 365–374, commit 745498f1.
The second index is zero-based here, k in range l denotes paper k+1.
Use Mathlib Finset.prod_sigma' and prod_bij' on the triangular product.
The two equalities after clearing denominators include all specializations. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset
set_option maxHeartbeats 1100000

def triangle (c : ℕ → ℂ) (m : ℕ) :=
  ∏ l ∈ range m, ∏ k ∈ range l, c (l+k+1)
def zigzag (c : ℕ → ℂ) (m : ℕ) :=
  ∏ l ∈ range m, ∏ k ∈ range l, -(c (l+k)*c (l+k+2))
def paired (c : ℕ → ℂ) (m : ℕ) :=
  ∏ l ∈ range m, ∏ k ∈ range l, -(c (l+k+1))^2

theorem triangle_reflect (m : ℕ) (a b : ℕ → ℂ)
    (h : ∀ i < 2*m, b i = -a (2*m-i)) :
    triangle a m * triangle b m = paired a m := by
  have hh : triangle b m = triangle (fun i => -a i) m := by
    unfold triangle
    rw [prod_sigma',prod_sigma']
    let S : Finset (Σ _ : ℕ, ℕ) := (range m).sigma (fun l => range l)
    let R : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨m-1-x.2,m-1-x.1⟩
    have good : ∀ x ∈ S, R x ∈ S := by
      rintro ⟨l,k⟩ h'
      simp only [S,R,mem_sigma,mem_range] at *
      omega
    have twice : ∀ x ∈ S, R (R x) = x := by
      rintro ⟨l,k⟩ h'
      simp only [S,mem_sigma,mem_range] at h'
      change (⟨m-1-(m-1-l),m-1-(m-1-k)⟩ : Σ _ : ℕ, ℕ) = ⟨l,k⟩
      rw [show m-1-(m-1-l) = l by omega,show m-1-(m-1-k) = k by omega]
    apply prod_bij' (fun x _ => R x) (fun x _ => R x) good good twice twice
    rintro ⟨l,k⟩ h'
    simp only [S,R,mem_sigma,mem_range] at *
    rw [h _ (by omega),show 2*m-(l+k+1) = m-1-k+(m-1-l)+1 by omega]
  rw [hh]
  simp only [triangle,paired,← prod_mul_distrib, mul_neg, sq]

theorem paired_rows (m : ℕ) (c : ℕ → ℂ) :
    paired c m * (∏ l ∈ range m, c l * c (l+l+1)) =
    zigzag c m * (∏ l ∈ range m, c (l+1) * c (l+l)) := by
  unfold paired zigzag
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  simpa only [← mul_assoc] using telescope c l l

theorem paired_telescopes (m : ℕ) (c : ℕ → ℂ) :
    paired c m * c 0 * (∏ l ∈ range m, c (l+l+1)) =
    zigzag c m * c m * (∏ l ∈ range m, c (l+l)) := by
  induction m with
  | zero => simp [paired,zigzag]
  | succ m ih =>
    unfold paired zigzag at ih ⊢
    rw [prod_range_succ,prod_range_succ,prod_range_succ,prod_range_succ]
    refine Eq.trans ?_ (Eq.trans (congrArg (fun x => x *
      ((∏ k ∈ range m, -(c (m+k+1))^2) * c (m+m+1))) ih) ?_)
    · ac_rfl
    · have h := telescope c m m
      linear_combination (∏ l ∈ range m, ∏ k ∈ range l, -(c (l+k)*c (l+k+2))) *
        (∏ l ∈ range m, c (l+l)) * h

theorem paired_rows_positive (n : ℕ) (c : ℕ → ℂ) :
    paired c (n+1) * (∏ l ∈ range n, c (l+1) * c (l+1+(l+1)+1)) =
    zigzag c (n+1) * (∏ l ∈ range n, c (l+2) * c (l+1+(l+1))) := by
  unfold paired zigzag
  rw [prod_range_succ',prod_range_succ' ( fun l => ∏ k ∈ range l, -(c (l+k)*c (l+k+2)))]
  simp only [range_zero,prod_empty,mul_one]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro l _
  simpa only [← mul_assoc] using telescope c (l+1) (l+1)

variable (e : Ends)
theorem reflection_product (v : ℂ) (m : ℕ) :
    triangle (e.cross v 0) m * triangle (e.cross (-v - m*e.η) 0) m =
      ∏ l ∈ range m, e.highest v 0 l := by
  apply triangle_reflect
  intro i hi
  simp only [cross,u,Nat.cast_zero,zero_mul,add_zero,Nat.cast_sub hi.le,
    Nat.cast_mul,Nat.cast_ofNat,← sinh_neg]
  congr 1
  ring

theorem Z_product (v : ℂ) (m : ℕ) :
    zigzag (e.cross v 0) m = ∏ l ∈ range m, e.zeta v 0 l := by
  rfl

theorem row_normalization (v : ℂ) (m : ℕ) :
    triangle (e.cross v 0) m * triangle (e.cross (-v - m*e.η) 0) m *
      (∏ l ∈ range m, e.cross v 0 l * e.cross v 0 (l+l+1)) =
    (∏ l ∈ range m, e.zeta v 0 l) *
      (∏ l ∈ range m, e.cross v 0 (l+1) * e.cross v 0 (l+l)) := by
  rw [reflection_product]
  exact paired_rows _ _

theorem endpoint_normalization (v : ℂ) (m : ℕ) :
    triangle (e.cross v 0) m * triangle (e.cross (-v - m*e.η) 0) m *
      e.cross v 0 0 * (∏ l ∈ range m, e.cross v 0 (l+l+1)) =
    (∏ l ∈ range m, e.zeta v 0 l) *
      e.cross v 0 m * (∏ l ∈ range m, e.cross v 0 (l+l)) := by
  rw [reflection_product]
  exact paired_telescopes _ _

#print axioms triangle_reflect
#print axioms reflection_product
#print axioms Z_product
#print axioms row_normalization
#print axioms endpoint_normalization
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
