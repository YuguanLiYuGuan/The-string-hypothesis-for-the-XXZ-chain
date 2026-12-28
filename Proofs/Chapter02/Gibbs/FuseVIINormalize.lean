import AnnalsGibbs.FuseVIIReflection

/-! Scalar normalization of the symmetric fused product. Each row of
the triangular product of boundary factors telescopes separately. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset
set_option maxHeartbeats 550000
variable (e : Ends) {v : ℂ}

def cross (v : ℂ) (i m : ℕ) := sinh (2*e.u v i + m*e.η)

def highest (v : ℂ) (i m : ℕ) :=
  ∏ k ∈ range m, -(e.cross v i (m+k+1))^2

theorem telescope (c : ℕ → ℂ) (m k : ℕ) :
    (∏ l ∈ range k, -(c (m+l+1))^2) * c m * c (m+k+1) =
    (∏ l ∈ range k, -(c (m+l) * c (m+l+2))) * c (m+1) * c (m+k) := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [prod_range_succ,prod_range_succ,← Nat.add_assoc]
    linear_combination -(c (m+k+1)*c (m+k+2)) * ih

theorem cross_even (v : ℂ) (i m : ℕ) :
    e.cross v i (m+m) = sinh (2*e.u v (i+m)) := by
  unfold cross u
  push_cast
  congr 1
  ring

theorem cross_odd (v : ℂ) (i m : ℕ) :
    e.cross v i (m+m+1) = sinh (2*e.u v (i+m)+e.η) := by
  unfold cross u
  push_cast
  congr 1
  ring

theorem highest_eq (hv : v.re ≠ 0) (i m : ℕ) :
    e.zeta v i m * (sinh (2*e.u v (i+m)) / sinh (2*e.u v (i+m)+e.η)) *
      e.cross v i (m+1) = e.highest v i m * e.cross v i m := by
  have h := telescope (e.cross v i) m m
  rw [e.cross_even,e.cross_odd] at h
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_eq_iff (e.pivot_ne hv (i+m))]
  rw [mul_right_comm]
  exact h.symm

def endsProduct (v : ℂ) (i m : ℕ) :=
  e.b e.minus (e.u v (i+m)) * e.b e.plus (e.u v (i+m+1))

def boundaryFactor (v : ℂ) (i m : ℕ) :=
  e.r v i * (∏ l ∈ range m, e.endsProduct v i l) /
    ∏ l ∈ range (m+1), e.B (-e.u v (i+l))

def symmetricScale (L : ℕ) (v : ℂ) (i m : ℕ) :=
  ∏ k ∈ range m, e.highest v i k * e.endsProduct v i k * sinh (e.u v (i+k)) ^ (2*L)

theorem factor_eq (v : ℂ) (i m : ℕ) :
    e.prefactor v i m = e.boundaryFactor v i m * e.cross v i m := by
  unfold prefactor boundaryFactor endsProduct cross
  rw [div_mul_eq_mul_div,mul_right_comm]

theorem factor_succ (v : ℂ) (i m : ℕ) :
    e.boundaryFactor v i (m+1) =
    e.boundaryFactor v i m * e.endsProduct v i m / e.B (-e.u v (i+m+1)) := by
  unfold boundaryFactor
  rw [prod_range_succ,prod_range_succ _ (m+1),← Nat.add_assoc]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem scale_step (hv : v.re ≠ 0) (L i m : ℕ) :
    e.scale L v i (m+1) * e.prefactor v i (m+1) =
    e.scale L v i m * e.prefactor v i m *
      (e.highest v i m * e.endsProduct v i m * sinh (e.u v (i+m)) ^ (2*L)) := by
  have hb := e.reflected_ne hv (i+m+1)
  rw [e.scale_succ,e.factor_eq,e.factor_succ,e.factor_eq,lower]
  calc
    _ = e.scale L v i m * e.boundaryFactor v i m * e.endsProduct v i m *
        sinh (e.u v (i+m)) ^ (2*L) *
        (e.zeta v i m * (sinh (2*e.u v (i+m)) / sinh (2*e.u v (i+m)+e.η)) *
          e.cross v i (m+1)) := by
      field_simp
    _ = _ := by rw [e.highest_eq hv]; ring

theorem scale_identity (hv : v.re ≠ 0) (L i m : ℕ) :
    e.scale L v i m * e.prefactor v i m = e.coeff v i * e.symmetricScale L v i m := by
  induction m with
  | zero => simp [scale,prefactor,coeff,symmetricScale]
  | succ m ih =>
    rw [e.scale_step hv,ih,symmetricScale,symmetricScale,prod_range_succ,mul_assoc]

def diagonalTrace (L : ℕ) (v : ℂ) (i m : ℕ) :=
  transfer L e.η (e.u v i) (M:=m)
    (fun k l => e.outer v i m k.val * e.inner v i m l.val)

theorem fused_eq (L : ℕ) (v : ℂ) (i m : ℕ) :
    e.fused L v i m = e.prefactor v i m • e.diagonalTrace L v i m := by
  simp only [fused,diagonalTrace,transfer,weight,smul_sum,smul_smul,mul_assoc]

/-- The first equality is the required restriction of the symmetric
product to the L matrices and the two diagonal boundaries. The second
equality is the reflection algebra recursion in these conventions. -/
def SymmetricFusion (L D : ℕ) (v : ℂ) : Prop :=
  ∃ T : ℕ → ℕ → Product.Physical L,
    (∀ i ≤ 1, ∀ m, i+m ≤ D →
      (sinh (e.u v i) ^ (2*L)) • T i m =
        e.symmetricScale L v i m • e.diagonalTrace L v i m) ∧
    ∀ i ≤ 1, ∀ m, i+m+2 ≤ D →
      T i (m+2) = e.zeta v i (m+1) •
        (e.basic L (e.u v (i+m+1)) * T i (m+1) -
          (e.quantum L v (i+m) * e.zeta v i m) • T i m)

theorem of_symmetric {L D : ℕ} (hv : v.re ≠ 0) (h : e.SymmetricFusion L D v) :
    e.Hierarchy L D v := by
  obtain ⟨T,hT,hs⟩ := h
  apply e.hierarchy hv
  refine ⟨T,?_,hs⟩
  intro i hi m hm
  rw [edge,← smul_smul,hT i hi m hm,e.fused_eq,smul_smul,smul_smul,e.scale_identity hv]

#print axioms telescope
#print axioms highest_eq
#print axioms scale_identity
#print axioms of_symmetric
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
