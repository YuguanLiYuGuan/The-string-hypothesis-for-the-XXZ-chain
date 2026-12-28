import AnnalsGibbs.OVIIIJoin

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

theorem two_pow (v : ℂ) (i L k : ℕ) :
    e.twoBulks v i (List.finRange L) k = sinh (e.u v (i+k)) ^ (2*L) := by
  have h : S e.η (e.u v i) k = sinh (e.u v (i+k)) := by
    simp only [S,u,Nat.cast_add,add_mul,add_assoc]
  simp [twoBulks,bulk,h,two_mul,pow_add]

theorem xval (v : ℂ) (i m : ℕ) :
    Spin.cross m e.η (e.u v i) =
      e.cross v i m * sinh (2*e.u v (i+m)+e.η) := by
  unfold Spin.cross
  rw [two_mul,← e.cross_odd]
  rfl

theorem nonzeroX (hv : v.re ≠ 0) (i m : ℕ) : Spin.cross m e.η (e.u v i) ≠ 0 :=
  mul_ne_zero (e.nz hv i m).2.2.2.2 (e.nz hv i (2*m+1)).2.2.2.2

theorem coeff_big (hv : v.re ≠ 0) (i m L : ℕ) :
    Spin.cross m e.η (e.u v i) * (e.lower L v (i+m) * e.prefactor v i (m+1)) =
      e.prefactor v i m * e.endsProduct v i m * e.big v i m (List.finRange L) := by
  rw [e.xval,lower,e.factor_eq,e.factor_succ,e.factor_eq,big,two_pow]
  have he : e.bb v i (2*m) = sinh (2*e.u v (i+m)) := by
    rw [two_mul];exact e.cross_even v i _
  rw [he]
  unfold bb Zhou.b cross
  field_simp [e.pivot_ne hv,e.reflected_ne hv]

theorem coeff_small (hv : v.re ≠ 0) (i m L : ℕ) :
    Spin.cross (m+1) e.η (e.u v i) * (e.upper L v (i+m+1) * e.prefactor v i m) =
      e.prefactor v i (m+1) * e.endsProduct v i (m+1) * e.small v i m (List.finRange L) := by
  rw [e.xval,upper,e.factor_eq,e.factor_eq,e.factor_succ,small,lowL,lowR,two_pow]
  have he : e.bb v i (2*(m+2)) = sinh (2*e.u v (i+(m+2))) := by
    rw [two_mul];exact e.cross_even v i _
  rw [he]
  have hx (k : ℕ) : e.endsProduct v i k = e.ap v i k * e.cp v i (k+1) := rfl
  have hn : e.B (-e.u v (i+m+1)) = e.cm v i (m+1) * e.am v i (m+1) := rfl
  have hp : e.B (e.u v (i+m+1)) = e.cp v i (m+1) * e.ap v i (m+1) := rfl
  rw [hx,hx,hn,hp,← Nat.add_assoc i m 1,← Nat.add_assoc i (m+1) 1,← Nat.add_assoc i m 1]
  unfold bb Zhou.b cross
  field_simp [(e.nz hv i m).1,(e.nz hv i (m+2)).2.2.1,(e.nz hv i (m+1)).2.1,
    (e.nz hv i (m+1)).2.2.2.1,e.pivot_ne hv]

#print axioms two_pow
#print axioms xval
#print axioms nonzeroX
#print axioms coeff_big
#print axioms coeff_small

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
