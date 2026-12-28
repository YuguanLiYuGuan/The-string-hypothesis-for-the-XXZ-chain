import XXZ.PhaseThreeDirect
import XXZ.PhaseThreeSingles
import XXZ.PhaseThreeOddPower
import XXZ.PhaseThreeFiltered
import XXZ.Step36SlaterData
import XXZ.FcRank

/-! Direct (unsaturated) specialization at zero. Use the singly occupied
modes, with their signs, as the interpolation nodes. -/
noncomputable section
open Matrix Finset Polynomial
namespace XXZ.Step60.Direct
open Step33 Step34 Step36 Step37 Step61.Fixed
variable {n : ℕ}

theorem eigen_iff (p : Pairing n) (w w' : Word n) :
    freeEigen p w = freeEigen p w' ↔ singles p w = singles p w' := by
  constructor
  · intro he
    obtain ⟨t,_,_,ht⟩ := sep_exists_separating_pos p
    apply (ht w w').mp
    rw [prod_mu_singles, prod_mu_singles]
    have h := congrArg (Polynomial.eval (t : ℝ)) he
    simp only [freeEigen_eval] at h
    exact mul_left_cancel₀ (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (V1_zero_zero_nonneg _ _))) h
  · intro hs
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    simp only [Set.mem_ofPred_eq,freeEigen_eval,hs]

theorem rank_free {K : Type} [Field K] (φ : ℝ →+* K) (p : Pairing n) :
    2 * Module.finrank K (Algebra.adjoin K (Set.range fun j =>
      (opCoeff n 0 j).map φ)) = 3^n + 1 := by
  let d : Word n → ↥(groups p) := fun w => ⟨singles p w,mem_image_of_mem _ (mem_univ _)⟩
  have hd : Function.Surjective d := by
    rintro ⟨s,hs⟩
    obtain ⟨w,_,rfl⟩ := mem_image.mp hs
    exact ⟨w,rfl⟩
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice hd
  let f : ℕ → ↥(groups p) → K := fun j i => φ ((freeEigen p (r i)).coeff j)
  have hV : ((slaterMatrix p).transpose.map φ) * ((slaterMatrix p).map φ) = 1 := by
    rw [← Matrix.map_mul,slater_orthogonal,Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hf (j : ℕ) : (opCoeff n 0 j).map φ * (slaterMatrix p).map φ =
      (slaterMatrix p).map φ * diagonal (fun w => f j (d w)) := by
    rw [← Matrix.map_mul,opCoeff_slater,Matrix.map_mul]
    congr 1
    ext i l
    have h := (eigen_iff p (r (d i)) i).mpr (congrArg Subtype.val (hr (d i)))
    simp [Matrix.map_apply,diagonal_apply,f,h,apply_ite φ]
  have hs (a b : ↥(groups p)) (hab : a ≠ b) : ∃ j, f j a ≠ f j b := by
    by_contra! he
    have h : freeEigen p (r a) = freeEigen p (r b) :=
      by ext i; exact φ.injective (he i)
    have h' : d (r a) = d (r b) := Subtype.ext ((eigen_iff _ _ _).mp h)
    exact hab (by rwa [hr,hr] at h')
  rw [diagonal_rank _ _ hV _ _ hd f hf hs,Fintype.card_coe]
  exact group_total p

theorem rank_free_real (n : ℕ) :
    2 * Module.finrank ℝ (directAt n 0) = 3^n + 1 := by
  exact rank_free (RingHom.id ℝ) (adjacentPairing n)

theorem rank_free_complex (n : ℕ) :
    2 * Module.finrank ℂ (fcAlgebra n 0) = 3^n + 1 := by
  have h (j : ℕ) : (opCoeff n 0 j).map Complex.ofRealHom =
      (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) 0) := by
    ext i l
    simp only [opCoeff,Matrix.map_apply,coe_eval₂RingHom,eval₂_at_zero]
    simp
  have hh := rank_free Complex.ofRealHom (adjacentPairing n)
  let A : ℕ → Matrix (Word n) (Word n) ℂ :=
    fun j => (opCoeff n 0 j).map Complex.ofRealHom
  have H : A = fun j => (transferCoeff n j).map (eval₂RingHom (algebraMap ℚ ℂ) 0) := funext h
  change 2 * Module.finrank ℂ (Algebra.adjoin ℂ (Set.range A)) = _ at hh
  rw [H] at hh
  exact hh

end XXZ.Step60.Direct

