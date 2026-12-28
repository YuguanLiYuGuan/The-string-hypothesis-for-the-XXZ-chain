import XXZ.PhaseFourIntData
/-! §7.5. Subtract the highest homogeneous part of the finite difference.
This avoids the factor two per row in the centered-difference estimate.
The spin representation and the integral reduction are those of
PhaseFourIntJ and PhaseFourIntReduce. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Paper93B.Integrality
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Step65 Step65.Integral Step65.Det
variable {n : ℕ}

def topPart (z : ℂ) (w : Index n → ℂ) : ℂ[X] :=
  let q := reduce z n 0 (w ∘ Sum.inl)
  let t := reduce z n 0 (w ∘ Sum.inr)
  product z q + (1+X)*divided t q

theorem pair_sum (z : ℂ) (w v : Index n → ℂ) :
    site n z (w+v) + site n z (w-v) = 2*(site n z w + topPart z v) := by
  have ea (t : ℂ) := affine_reduce z 1 t (w ∘ Sum.inl) (v ∘ Sum.inl)
  have eb (t : ℂ) := affine_reduce z 0 t (w ∘ Sum.inr) (v ∘ Sum.inr)
  have qa := ea 1
  have qb := ea (-1)
  have ta := eb 1
  have tb := eb (-1)
  simp only [one_smul,neg_one_smul,←sub_eq_add_neg,map_one,map_neg] at qa qb ta tb
  change reduce z n 1 ((w+v) ∘ Sum.inl) = _ at qa
  change reduce z n 1 ((w-v) ∘ Sum.inl) = _ at qb
  change reduce z n 0 ((w+v) ∘ Sum.inr) = _ at ta
  change reduce z n 0 ((w-v) ∘ Sum.inr) = _ at tb
  simp only [site,topPart,qa,qb,ta,tb,product,divided]
  ring

def scaled' (z : ℂ) (w : Index n → ℂ) := (2:ℂ)⁻¹ • scaled z w

theorem entries (z : ℂ) (w : Index n → ℂ) (i j : Index n) :
    scaled' z w i j =
    4^(degOut i)*(site n z (w + dir j)).coeff (finSumFinEquiv i).val -
    4^(degOut i)*(site n z w).coeff (finSumFinEquiv i).val -
    4^(degOut i)*(topPart z (dir j)).coeff (finSumFinEquiv i).val := by
  have e := congrArg (fun p : ℂ[X] => p.coeff (finSumFinEquiv i).val)
    (pair_sum z w (dir j))
  simp only [two_mul,coeff_add] at e
  simp only [scaled', Matrix.smul_apply, smul_eq_mul, coeff_scaled,mapCoeff]
  rw [show (site n z (w-dir j)).coeff (finSumFinEquiv i).val = _ from
    eq_sub_of_add_eq' e]
  ring

theorem det_scaled' (z : ℂ) (w : Index n → ℂ) :
    (scaled' z w).det = 4^(n^2) * (J z w).det := by
  rw [scaled',Matrix.det_smul,det_scaled,scale]
  simp only [Index,Fintype.card_sum,Fintype.card_fin,inv_pow]
  field_simp

theorem top_scaled (z : ℂ) (w : Index n → ℂ) :
    let q := reduce (cosh z) n 0 (w ∘ Sum.inl)
    let t := reduce (cosh z) n 0 (w ∘ Sum.inr)
    Integral.Y (2*n) (topPart (cosh z) w) =
      itp.aProd z * (Y₁ n q.1)^2 + itp.aSum z * Y₁ n q.1 * Integral.Y n q.2 + (Integral.Y n q.2)^2 +
        (C 4 + X) * (Y₁ n t.1 * Integral.Y n q.2 - Integral.Y n t.2 * Y₁ n q.1) := by
  dsimp only
  apply Polynomial.funext
  intro y
  rw [Yeval,topPart]
  simp only [product,divided,argProd,argSum,itp.aProd,itp.aSum,eval_add,eval_sub,eval_mul,
    eval_C,eval_pow,eval_X,eval_one,Y₁eval,Yeval,mul_comm 2 n,pow_mul]
  ring

theorem top_integral {w : Line n → Index n → ℂ}
    (hw : ∀ i, represented (fun p => 4^(degIn i)*w p i)) :
    itp (fun p => Integral.Y (2*n) (topPart (cosh p.η) (w p))) := by
  have ⟨qa,qb⟩ := itp.reduce_pair represented.zero
    (u:=fun p => w p ∘ Sum.inl) (fun i => hw (.inl i))
  have ⟨ta,tb⟩ := itp.reduce_pair represented.zero
    (u:=fun p => w p ∘ Sum.inr) (fun i => hw (.inr i))
  have h : itp (n:=n) (fun _ => C 4 + X) := by simpa using (itp.num (n:=n) 4).add itp.x
  simp_rw [top_scaled]
  exact (((itp.aprod.mul qa.sq).add ((itp.asum.mul qa).mul qb)).add qb.sq).add
    (h.mul ((ta.mul qb).sub (tb.mul qa)))

theorem top_output {w : Line n → Index n → ℂ}
    (hw : ∀ i, represented (fun p => 4^(degIn i)*w p i)) (i : ℕ) (hi : i ≤ 2*n) :
    represented (fun p => 4^(2*n-i)*(topPart (cosh p.η) (w p)).coeff i) := by
  simpa only [Ycoeff,pow_sub₀ 4 (by norm_num : (4:ℂ) ≠ 0) hi]
    using top_integral hw i


theorem exact_entries (i j : Index n) :
    represented (n:=n) (fun p => scaled' (cosh p.η) p.w i j) := by
  have hi : (finSumFinEquiv i).val ≤ 2*n := by have h := (finSumFinEquiv i).isLt; omega
  have hp := output (w:=fun p => p.w + dir j) (fun k => by
    simp only [Pi.add_apply,mul_add]
    exact (input_integral k).add (dir_integral k j)) _ hi
  simp_rw [entries]
  exact (hp.sub (output input_integral _ hi)).sub
    (top_output (w:=fun _ => dir j) (fun k => dir_integral k j) _ hi)

theorem exact_jacobian (n : ℕ) : represented (n:=n) (fun p => ((4:ℂ)^(n^2)) * jdet p) := by
  simpa only [jdet,det_scaled'] using
    (represented.det (M:=fun p : Line n => scaled' (cosh p.η) p.w) exact_entries)

theorem exact_jacobian_spin (n : ℕ) :
    ∃ N : ℂ → FcMat n, RealAction jdet N ∧
      (∀ i j, Ray.frac (fun z => N z i j)) ∧
      frac (fun z => ((4:ℂ)^(n^2)) ^ Fintype.card (Word n) * (N z).det) := by
  obtain ⟨A,hA,hf⟩ := exact_jacobian n
  refine ⟨fun z => (((4:ℂ)^(n^2)))⁻¹ • A z,⟨?_,?_⟩,?_,?_⟩
  · exact fun i j z => (MeromorphicAt.const _ _).mul (hA.1 i j z)
  · intro p
    rw [smul_mulVec,hA.2 p,←mul_smul,inv_mul_cancel_left₀ (by norm_num)]
  · intro i j
    apply (Ray.frac.const _).mul
    obtain ⟨a,b,_,he⟩ := hf i j
    refine ⟨a.map (Int.castRingHom ℂ),b.map (Int.castRingHom ℂ),fun t ht => ?_⟩
    rw [eval_map,eval_map]
    exact he t ht
  convert frac.det (A:=A) hf using 1
  funext z
  rw [←Matrix.det_smul,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]


end XXZ.Paper93B.Integrality
end
