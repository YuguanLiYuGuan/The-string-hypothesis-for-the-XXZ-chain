import XXZ.PhaseFourHardyProject

/-! Equivariant sections are obtained by a finite cyclic average. -/
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H
local notation "⟪" x ", " y "⟫" => inner ℂ x y
variable {J M S : H →L[ℂ] H}



variable {U : H →L[ℂ] H} {d : ℕ}

def invariants (U : H →L[ℂ] H) : Submodule ℂ H := (U - 1).ker

omit [CompleteSpace H] in
theorem fixed_iff (x : H) : x ∈ invariants U ↔ U x = x := by
  change U x - x = 0 ↔ _
  exact sub_eq_zero

instance (U : H →L[ℂ] H) : CompleteSpace (invariants U) :=
  (U-1).isClosed_ker.completeSpace_coe

def avg (U : H →L[ℂ] H) (d : ℕ) : Op :=
  (d:ℂ)⁻¹ • ∑ k ∈ Finset.range d, U^k

omit [CompleteSpace H] in
theorem avg_fixed (hp : U^d = 1) (x : H) : avg U d x ∈ invariants U := by
  have he : U * ∑ k ∈ Finset.range d, U^k = ∑ k ∈ Finset.range d, U^k := by
    rw [Finset.mul_sum]
    simp_rw [←pow_succ']
    have h := Finset.sum_range_succ' (fun k => U^k) d
    rw [Finset.sum_range_succ,hp,pow_zero] at h
    exact (add_right_cancel h).symm
  rw [fixed_iff,avg,smul_apply,map_smul]
  exact congrArg ((d:ℂ)⁻¹ • ·) (DFunLike.congr_fun he x)

omit [CompleteSpace H] in
theorem avg_eq (hd : 0 < d) {x : H} (hx : x ∈ invariants U) : avg U d x = x := by
  have he (j : ℕ) : (U^j) x = x := by
    induction j with
    | zero => rw [pow_zero];rfl
    | succ j ih =>
      rw [pow_succ']
      exact (congrArg U ih).trans ((fixed_iff _).mp hx)
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [avg,smul_apply,sum_apply,he,Finset.sum_const,
    Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]

theorem avg_symm (d : ℕ) (h : J * U = star U * J) :
    J * avg U d = star (avg U d) * J := by
  have hh (j : ℕ) : J * U^j = star (U^j)*J := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,←mul_assoc,ih,mul_assoc,h,←mul_assoc,star_mul,
        show star (U^j)*star U=star U*star (U^j) by rw [star_pow,←pow_succ,←pow_succ']]
  rw [avg,mul_smul_comm,star_smul,star_inv₀,star_natCast,smul_mul_assoc,
    Finset.mul_sum,star_sum,Finset.sum_mul]
  simp_rw [hh]

theorem adj_pair (h : J * M = star M * J) (x y : H) :
    ⟪x,J (M y)⟫ = ⟪M x,J y⟫ := by
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (inner ℂ x) (DFunLike.congr_fun h y)

end XXZ.Step65.Hardy
end
