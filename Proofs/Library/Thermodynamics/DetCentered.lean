import XXZ.PhaseFourDetMatrices

/-! A centered difference computes the exact coefficient Jacobian,
since the site map has degree at most two on each input line.
This makes continuation of matrix entries possible with the same
algebraic operations as for the original site polynomial. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Det
open Step37 Step37.FcWronskian
variable {n : ℕ}

theorem affine_reduce (z a t : ℂ) (u v : Fin n → ℂ) :
    reduce z n a (u+t • v) =
      ((reduce z n a u).1 + C t * (reduce z n 0 v).1,
       (reduce z n a u).2 + C t * (reduce z n 0 v).2) := by
  induction n with
  | zero => simp [reduce]
  | succ n ih =>
    rw [reduce,show (fun i : Fin n => (u+t • v) i.succ) =
      (fun i => u i.succ) + t • (fun i => v i.succ) from rfl,ih,reduce,reduce]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem quadratic_site (z : ℂ) (x v : Index n → ℂ) :
    ∃ a b c : ℂ[X], ∀ t : ℂ,
      site n z (x+t • v) = a + C t * b + C (t^2) * c := by
  let q := reduce z n 1 (x ∘ Sum.inl)
  let p := reduce z n 0 (v ∘ Sum.inl)
  let r := reduce z n 0 (x ∘ Sum.inr)
  let s := reduce z n 0 (v ∘ Sum.inr)
  let cross := argProd z * (2*q.1*p.1) +
    argSum z * (q.1*p.2+p.1*q.2) + 2*q.2*p.2
  refine ⟨product z q + (1+X)*divided r q,
    cross + (1+X)*(divided r p + divided s q),product z p+(1+X)*divided s p,?_⟩
  intro t
  have hq : reduce z n 1 ((x+t • v) ∘ Sum.inl) =
      (q.1+C t*p.1,q.2+C t*p.2) := affine_reduce z 1 t (x ∘ Sum.inl) (v ∘ Sum.inl)
  have hr : reduce z n 0 ((x+t • v) ∘ Sum.inr) =
      (r.1+C t*s.1,r.2+C t*s.2) := affine_reduce z 0 t (x ∘ Sum.inr) (v ∘ Sum.inr)
  simp only [site,hq,hr,product,divided,cross,map_pow]
  ring

theorem centered_map (z : ℂ) (x v : Index n → ℂ) (i : Index n) :
    fderiv ℂ (mapCoeff n z) x v i =
      (mapCoeff n z (x+v) i - mapCoeff n z (x-v) i) * (1/2) := by
  obtain ⟨a,b,c,h⟩ := quadratic_site z x v
  let k := (finSumFinEquiv i).val
  have e (t : ℂ) : mapCoeff n z (x+t • v) i =
      a.coeff k + t * b.coeff k + t^2 * c.coeff k := by
    rw [mapCoeff,h,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  have hd : HasDerivAt (fun t : ℂ => mapCoeff n z (x+t • v))
      (fderiv ℂ (mapCoeff n z) x v) 0 := by
    simpa only [zero_smul,add_zero] using!
      (differentiable_mapCoeff n z (x+(0:ℂ) • v)).hasFDerivAt.comp_hasDerivAt
        (f:=fun t : ℂ => x+t • v) 0 (along x v)
  have hb := hasDerivAt_pi.mp hd i
  have hk : fderiv ℂ (mapCoeff n z) x v i = b.coeff k := by
    apply hb.unique
    simp_rw [e]
    simpa using! ((((hasDerivAt_id' (0:ℂ)).mul_const (b.coeff k)).const_add (a.coeff k)).add
      (((hasDerivAt_id' (0:ℂ)).pow 2).mul_const (c.coeff k)))
  have e1 := e 1
  have e2 := e (-1)
  rw [one_smul] at e1
  rw [neg_one_smul,←sub_eq_add_neg] at e2
  rw [hk,e1,e2]
  ring

theorem centered_J (z : ℂ) (x : Index n → ℂ) (i j : Fin (n+n)) :
    J z x i j = ((site n z (x+direction j)).coeff i.val -
      (site n z (x-direction j)).coeff i.val) * (1/2) := by
  have h := centered_map z x (direction j) (finSumFinEquiv.symm i)
  rw [fderiv_mapCoeff] at h
  conv_lhs at h => rw [direction, Matrix.mulVec_single_one]
  simp only [mapCoeff,Equiv.apply_symm_apply] at h
  exact h

end XXZ.Step65.Det
