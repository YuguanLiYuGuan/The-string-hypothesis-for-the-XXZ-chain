import XXZ.PhaseThreeChartCorrection

/-! Step 61 (15), the correction polynomial U, with the factor 1+y
kept inside W. -/
noncomputable section
open Polynomial Complex Finset Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d : ℕ}

theorem b_monic (hm : 0 < m) : (orbitB m).IsMonicOfDegree (m-1) := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨hz,hd⟩ := orbitZ_monic hm
  apply (isMonicOfDegree_iff _ _).mpr
  constructor
  · have h := natDegree_derivative_le (orbitZ m)
    rw [orbit_derivative,natDegree_C_mul hn,hd] at h
    exact h
  · have h := congrArg (fun f : ℂ[X] => f.coeff (m-1)) (orbit_derivative m)
    have he : (↑(m-1):ℂ)+1 = m := by
      rw [←Nat.cast_one (R:=ℂ),←Nat.cast_add,Nat.sub_add_cancel hm]
    have ht := hz.coeff_natDegree
    rw [hd] at ht
    rw [coeff_derivative,Nat.sub_add_cancel hm,he,ht,one_mul,coeff_C_mul] at h
    apply mul_left_cancel₀ hn
    rw [mul_one]
    exact h.symm

theorem correction (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ U : ℂ[X], U.degree < m ∧
      orbitZ m - C ((orbitZ m).eval (-1)) = (1+X) * orbitB m + W (angle d m) U 1 := by
  have hm' : 0 < m := by omega
  have hη : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular hm' hd 1 (by omega) hm
  have h₁ : (orbitZ m - C ((orbitZ m).eval (-1))).IsMonicOfDegree m := by
    exact IsMonicOfDegree.sub ⟨(orbitZ_monic hm').2,(orbitZ_monic hm').1⟩
      (by rw [natDegree_C];exact hm')
  have h₂ : ((1+X)*orbitB m).IsMonicOfDegree m := by
    have he : IsMonicOfDegree (1+X : ℂ[X]) 1 :=
      ⟨by rw [add_comm,←C_1,natDegree_X_add_C],by rw [add_comm,←C_1];exact monic_X_add_C _⟩
    convert he.mul (b_monic hm') using 1;omega
  have hu := h₁.natDegree_sub_lt hm'.ne' h₂
  obtain ⟨u,he,h⟩ := difference_image hm' hd hη
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hu)) (by simp)
  exact ⟨u,he,by rw [h];ring⟩

end XXZ.Step61.Chart

