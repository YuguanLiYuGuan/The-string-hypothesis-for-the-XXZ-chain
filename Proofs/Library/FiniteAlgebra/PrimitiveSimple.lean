import XXZ.PhaseThreePrimitiveLimit
import XXZ.PhaseThreeRadiusAnchor

/-! The physical polynomials separate every choice of a simultaneous
basis. Use the distinct polynomials at that same positive real
parameter supplied by Arithmetic.Exterior.anchor, with the coordinate
calculation of PhaseThreeRadiusAnchor.on_basis. -/

noncomputable section
open Matrix Polynomial
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37
variable {n : ℕ}

theorem Frame.baxter_injective (p : Frame n) :
    Function.Injective (fun a => FcWronskian.A n (p.line a).w) := by
  intro a b hab
  have hη : 0 < p.η := by rw [← p.eta_eq a]; exact (p.line a).pos
  obtain ⟨P,hP,hphys⟩ := Arithmetic.Exterior.anchor n hη
  let R (i : Word n) := FcWronskian.A n (p.line i).w
  have hb (y : ℂ) (j : Word n) :
      Arithmetic.Exterior.value n p.η y *ᵥ p.basis j = (R j).eval y • p.basis j := by
    rw [Arithmetic.Exterior.value_real n hη]
    have h := (p.line j).eigen_A y
    rw [p.q_eq,p.v_eq] at h
    exact h
  have hp (i) : ∃ j, R j = P i := by
    obtain ⟨v,τ,hv,_,_,_,_,he⟩ := hphys i
    have hn : p.basis.repr v ≠ 0 :=
      (map_ne_zero_iff p.basis.repr p.basis.repr.injective).mpr hv
    obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp hn
    change p.basis.repr v j ≠ 0 at hj
    refine ⟨j,Polynomial.funext fun y => ?_⟩
    have ht : ∑ k, p.basis.repr v k • (R k).eval y • p.basis k = (P i).eval y • v := by
      simp_rw [← hb,← mulVec_smul]
      rw [← mulVec_sum,p.basis.sum_repr,he]
    have hs := congrArg (p.basis.coord j) ht
    simp [map_sum,map_smul,Module.Basis.coord_apply,Finsupp.single_apply,smul_eq_mul] at hs
    apply mul_right_cancel₀ hj
    rw [mul_comm]
    exact hs
  choose f hf using hp
  have hi : Function.Injective f := fun i j e => hP ((hf i).symm.trans ((congrArg R e).trans (hf j)))
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hi a
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hi b
  exact congrArg f (hP ((hf i).symm.trans (hab.trans (hf j))))

end XXZ.Step61.Fixed.Comparison
