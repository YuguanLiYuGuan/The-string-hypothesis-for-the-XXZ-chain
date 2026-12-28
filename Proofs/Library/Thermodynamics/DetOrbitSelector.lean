import XXZ.PhaseFourDetOrbitDistance

/-! Step 65 orbit §2 (5). Select a preimage y of z satisfying
|y|≥1/2. The sum of a full fibre, counted with multiplicities, is
−m/2 by summing the two geometric series. -/
noncomputable section
open Complex Polynomial Finset
open scoped Real
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d : ℕ} {v w : ℂ}

theorem orbit_sum (hm : 2 ≤ m) (hd : d.Coprime m) (v : ℂ) :
    ∑ i ∈ range m, s (v+(i:ℂ)*angle d m) = -(m:ℂ)/2 := by
  have hp : IsPrimitiveRoot (exp (2*angle d m)) m := by
    rw [angle,←mul_assoc,←mul_assoc]
    exact isPrimitiveRoot_exp_of_coprime d m (by omega) hd
  have he (i : ℕ) : s (v+(i:ℂ)*angle d m) =
      (exp (2*v)*exp (2*angle d m)^i + (exp (2*v))⁻¹*(exp (2*angle d m))⁻¹^i - 2)/4 := by
    rw [←x_exp,x,show 2*(v+(i:ℂ)*angle d m) = 2*v+i*(2*angle d m) by ring,
      exp_add,exp_nat_mul,mul_inv,inv_pow]
  simp only [he,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    hp.geom_sum_eq_zero hm,hp.inv.geom_sum_eq_zero hm,Finset.sum_const,card_range,nsmul_eq_mul]
  ring

theorem orbit_large (hm : 2 ≤ m) (hd : d.Coprime m) (v : ℂ) :
    ∃ i : ℕ, 1/2 ≤ ‖s (v+(i:ℂ)*angle d m)‖ := by
  by_contra! he
  have ht : ‖∑ i ∈ range m, s (v+(i:ℂ)*angle d m)‖ < ∑ _ ∈ range m, (1/2:ℝ) :=
    (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
      (fun i _ => he i))
  rw [orbit_sum hm hd,norm_div,norm_neg,Complex.norm_natCast,Complex.norm_ofNat,
    Finset.sum_const,card_range,nsmul_eq_mul] at ht
  linarith

theorem select_point (hm : 2 ≤ m) (hd : d.Coprime m) (z : ℂ) :
    ∃ v : ℂ, (orbitEll m d).eval (s v) = z ∧ 1/2 ≤ ‖s v‖ := by
  have hm' : 0 < m := by omega
  have h : (orbitEll m d).natDegree ≠ 0 := by
    rw [orbitEll,natDegree_C_mul (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)),natDegree_sub_C,(orbitZ_monic hm').2]
    exact hm'.ne'
  obtain ⟨u,hu⟩ := IsAlgClosed.eval_surjective h z
  change (orbitEll m d).eval u = z at hu
  obtain ⟨w,hw,rfl⟩ := x_preimage u
  obtain ⟨v,rfl⟩ := as_exp hw
  rw [x_exp] at hu
  obtain ⟨i,hi⟩ := orbit_large hm hd v
  refine ⟨_,?_,hi⟩
  rw [←hu,orbitEll,eval_mul,eval_mul,eval_sub,eval_sub,orbitZ_shift (angle_eq hm' d)]
  simp only [eval_C]

end XXZ.Step65.Orbits.Annulus
