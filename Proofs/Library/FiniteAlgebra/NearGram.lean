import XXZ.PhaseThreeNear
import XXZ.PhaseThreeFreeTest

/-! The short words used for the upper degree estimate in step 14
also give an integral polynomial divisible by the primitive trace
polynomial. The trace form argument is the one in Step37Gram. -/

noncomputable section
open Polynomial
namespace XXZ.Arithmetic.Near
open Step33 Step37 Step37.Reduce Step60.Free

abbrev WordIndex (n : ℕ) := Fin (orderBasis n).1

theorem index_card (n : ℕ) : Fintype.card (WordIndex n) = (2*n).choose n := by
  simpa only [Word,sector_card] using rb_card n (fullRank_all n)

def integralCoeff (n j : ℕ) : Matrix (Word n) (Word n) ℤ[X] :=
  (transferOver n ℤ).map (fun p => p.coeff j)

theorem integralCoeff_map (n j : ℕ) :
    (integralCoeff n j).map (mapRingHom (Int.castRingHom ℚ)) = transferCoeff n j := by
  ext s t : 1
  have h := congrArg (fun p : ℚ[X][X] => p.coeff j)
    (transferOver_map (Int.castRingHom ℚ) s t)
  simpa only [coeff_map,coe_mapRingHom] using! h

def integralGram {n : ℕ} (l : WordIndex n → List ℕ) : ℤ[X] :=
  traceGram fun k => ((l k).map (integralCoeff n)).prod

theorem integralGram_map {n : ℕ} (l : WordIndex n → List ℕ) :
    (integralGram l).map (Int.castRingHom ℚ) =
      traceGram fun k => ((l k).map (transferCoeff n)).prod := by
  let φ := mapRingHom (Int.castRingHom ℚ)
  have h (w : List ℕ) : (w.map (integralCoeff n)).prod.map φ =
      (w.map (transferCoeff n)).prod := by
    induction w with
    | nil => simp
    | cons j w ih =>
      rw [List.map_cons,List.prod_cons,Matrix.map_mul,ih,List.map_cons,List.prod_cons]
      rw [show (integralCoeff n j).map φ = _ from integralCoeff_map n j]
  change φ (traceGram _) = _
  rw [← grm_traceGram_map]
  simp_rw [h]

theorem xxzPoly_dvd_gram {n : ℕ} (l : WordIndex n → List ℕ) :
    xxzPoly n ∣ integralGram l := by
  obtain ⟨c,hc,hp,_,he,_⟩ := paperPoly_spec n (coeffCommute_all n)
  unfold xxzPoly
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp,he,C_mul_dvd hc,integralGram_map]
  let B : WordIndex n → order n := fun k => ⟨_,Upper.product_mem n (l k)⟩
  exact grm_traceGram_dvd_family (jointAlgebra n) (orderBasis n).2 B

theorem exists_short_gram (n : ℕ) (hn : 2 ≤ n) :
    ∃ l : WordIndex n → List ℕ, (∀ i, (l i).length ≤ 2*n) ∧ integralGram l ≠ 0 := by
  have hη : 0 < (1:ℝ) := by norm_num
  obtain ⟨T,hT,he⟩ := exists_inversion (2*n) n hη
  have hm : Matches n 1 T := he
  have hdim := specialized_rank_of_physical hη (paired_physical n hη)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh] at hdim
  have hs := hm.short hη (by omega) hT
  have hc : (orderBasis n).1 = (2*n).choose n := by
    simpa only [WordIndex,Fintype.card_fin] using index_card n
  let φ := eval₂RingHom (algebraMap ℚ ℂ) (2 * Complex.cosh ((1:ℝ):ℂ))
  let A := fun j => (transferCoeff n j).map φ
  obtain ⟨l,hl,_,hi⟩ := Upper.choose_words A (2*n) (2*n) (orderBasis n).1
    (hc.le.trans (hdim.trans (Submodule.finrank_mono hs)))
  let B : WordIndex n → order n := fun k => ⟨_, Upper.product_mem n (l k)⟩
  have hli : LinearIndependent ℂ (fun i => (B i).val.map φ) := by
    simpa only [B,Upper.product_eval] using! hi
  have hd := Upper.transition_ne (orderBasis n).2 B φ hli
  refine ⟨l,hl,?_⟩
  intro hz
  have h := integralGram_map l
  rw [hz,Polynomial.map_zero] at h
  change 0 = traceGram (fun i => (B i).val) at h
  rw [grm_traceGram_family (jointAlgebra n) (orderBasis n).2 B] at h
  exact mul_ne_zero (pow_ne_zero _ hd) (grm_tracePoly_ne_zero n (coeffCommute_all n)) h.symm

end XXZ.Arithmetic.Near
