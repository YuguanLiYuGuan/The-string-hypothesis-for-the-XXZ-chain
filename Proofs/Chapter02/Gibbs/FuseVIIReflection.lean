import AnnalsGibbs.FuseVIIResult

/-! The specialized reflection algebra recursion is an explicit
hypothesis. Its transfer matrices must agree with the displayed
weighted products after scalar normalization. The cancellation of
these scalar factors and the quantum determinant is verified here. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset
set_option maxHeartbeats 380000
variable (e : Ends) {v : ℂ}

def zeta (v : ℂ) (i m : ℕ) :=
  ∏ k ∈ range m, -(sinh (2*e.u v i + (m+k:ℕ)*e.η) *
    sinh (2*e.u v i + (m+k+2:ℕ)*e.η))

def scale (L : ℕ) (v : ℂ) (i m : ℕ) :=
  ∏ k ∈ range m, e.zeta v i k * e.lower L v (i+k)

def quantum (L : ℕ) (v : ℂ) (j : ℕ) :=
  -(sinh (2*e.u v j) * sinh (2*e.u v (j+2))) *
    e.B (-e.u v (j+1)) * e.B (e.u v (j+1)) *
    sinh (e.u v j) ^ (2*L) * sinh (e.u v (j+2)) ^ (2*L) /
    (-(sinh (2*e.u v j+e.η) * sinh (2*e.u v (j+1)+e.η)))

theorem determinant (L : ℕ) (v : ℂ) (j : ℕ) :
    e.quantum L v j = e.lower L v j * e.upper L v (j+1) := by
  simp only [quantum,lower,upper,div_eq_mul_inv,inv_neg,mul_inv]
  ring

theorem zeta_ne (hv : v.re ≠ 0) (i m : ℕ) : e.zeta v i m ≠ 0 := by
  have h (n : ℕ) : sinh (2*e.u v i + n*e.η) ≠ 0 :=
    Step61.Site.Fusion.sinh_off (by simp [e.u_re,hv,η])
  exact prod_ne_zero_iff.mpr fun k _ => neg_ne_zero.mpr (mul_ne_zero (h _) (h _))

theorem scale_ne (hv : v.re ≠ 0) (L i m : ℕ) : e.scale L v i m ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => mul_ne_zero (e.zeta_ne hv i k) (e.lower_ne hv L (i+k))

theorem scale_succ (L : ℕ) (v : ℂ) (i m : ℕ) :
    e.scale L v i (m+1) = e.scale L v i m * (e.zeta v i m * e.lower L v (i+m)) :=
  prod_range_succ _ _

def Reflection (L D : ℕ) (v : ℂ) : Prop :=
  ∃ T : ℕ → ℕ → Product.Physical L,
    (∀ i ≤ 1, ∀ m, i+m ≤ D → e.edge L v i • T i m = e.scale L v i m • e.fused L v i m) ∧
    ∀ i ≤ 1, ∀ m, i+m+2 ≤ D →
      T i (m+2) = e.zeta v i (m+1) •
        (e.basic L (e.u v (i+m+1)) * T i (m+1) -
          (e.quantum L v (i+m) * e.zeta v i m) • T i m)

theorem hierarchy {L D : ℕ} (hv : v.re ≠ 0) (h : e.Reflection L D v) :
    e.Hierarchy L D v := by
  obtain ⟨T,he,hs⟩ := h
  intro i hi m hm
  have ht := congrArg (fun A => e.edge L v i • A) (hs i hi m hm)
  rw [he i hi (m+2) hm,smul_comm (e.edge L v i),smul_sub,← mul_smul_comm,
    smul_comm (e.edge L v i),he i hi (m+1) (by omega),he i hi m (by omega),mul_smul_comm,
    e.scale_succ L v i (m+1),e.determinant,← Nat.add_assoc] at ht
  unfold Step
  apply smul_right_injective _ (mul_ne_zero (e.scale_ne hv L i (m+1)) (e.zeta_ne hv i (m+1)))
  dsimp only
  rw [smul_smul,mul_assoc,ht]
  simp only [smul_sub,smul_smul,e.scale_succ]
  ac_rfl

#print axioms determinant
#print axioms hierarchy
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
