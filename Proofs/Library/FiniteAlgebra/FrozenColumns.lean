import XXZ.PhaseThreeFrozenSign

/-! From frozen fusion polynomials to complete reciprocal layers. Local
Lean 4.19 port of FusionPhysicalFrozenEndpointZeros.at_root and polynomial,
FusionPhysicalFrozenHoleMultiplicity.positive and FusionPhysicalFrozenAllColumns
through physical. The old marked-line assumption is replaced by tests on
the actual transfer values read in PhaseThreeFrozenSign. -/
noncomputable section
open Polynomial Filter Finset Topology
namespace XXZ.FusionPhysicalFrozenEndpointZeros
open FusionPhysicalAnnulus (U)
private theorem at_root {H F M : ℂ[X]} {d : ℕ} (hd : 0<d) {K z : ℂ}
    (nz : z≠0) (unit : M.eval z≠0) (row : H*F=M*(1-C K*X^d))
    (hr : H.eval z=0) : K*z^d=1 ∧ F.eval z≠0 := by
  let B : ℂ[X] := 1-C K*X^d
  have et := congrArg (Polynomial.eval z) row
  simp only [eval_mul,eval_sub,eval_one,eval_C,eval_pow,eval_X,hr,zero_mul] at et
  have atB := (mul_eq_zero.mp et.symm).resolve_left unit
  have value := (sub_eq_zero.mp atB).symm
  have zB : B.eval z=0 := by simp [B,value]
  have nk : K≠0 := fun h=>zero_ne_one (by simpa only [h,zero_mul] using value)
  have deriv : B.derivative.eval z≠0 := by
    simp only [B,derivative_sub,derivative_one,derivative_mul,derivative_C,derivative_X_pow,
      zero_mul,zero_add,zero_sub,eval_neg,eval_mul,eval_C,eval_pow,eval_X,neg_ne_zero]
    exact mul_ne_zero nk (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ nz))
  refine ⟨value,fun fr=>?_⟩
  change H*F=M*B at row
  have slope:=congrArg (fun T : ℂ[X]=>T.derivative.eval z) row
  simp only [derivative_mul,eval_add,eval_mul,fr,hr,zB,zero_mul,mul_zero,add_zero,zero_add] at slope
  exact mul_ne_zero unit deriv slope.symm

/-- The constant phase and endpoint capacity follow directly from a
polynomial identity after the frozen numerator and denominator have been
normalized. There is no hypothesis on the modulus of any leading root. -/
theorem polynomial {H F : ℂ[X]} {m j d : ℕ} {scale K : ℂ}
    (unit : scale≠0) (hd : 0<d)
    (row : H*F=X^m*C scale*U j*(1-C K*X^d))
    (plus : H.eval 1=0) (minus : Odd j→H.eval (-1)=0) :
    K=1 ∧ F.eval 1≠0 ∧ (Odd j→Even d ∧ F.eval (-1)≠0) := by
  have pos : ((X:ℂ[X])^m*C scale*U j).eval 1≠0 := by
    unfold U
    split <;> simp [unit]
  obtain ⟨k,f⟩:=at_root hd one_ne_zero pos row plus
  simp only [one_pow,mul_one] at k
  refine ⟨k,f,fun odd=>?_⟩
  have neg : ((X:ℂ[X])^m*C scale*U j).eval (-1)≠0 := by
    simp [U,Nat.not_even_iff_odd.mpr odd,unit]
  obtain ⟨sign,f'⟩:=at_root hd (by norm_num) neg row (minus odd)
  refine ⟨?_,f'⟩
  by_cases h : Even d
  · exact h
  · have od:=Nat.not_even_iff_odd.mp h
    norm_num [k,od.neg_one_pow] at sign

end XXZ.FusionPhysicalFrozenEndpointZeros

namespace XXZ.FusionPhysicalFrozenAllColumns
open FusionPhysicalFrozenRows (Germ)
open FusionPhysicalFrozenHoleCounts (level)
open FusionPhysicalFrozenGrid (mid scale gridSize)
open FusionPhysicalFrozenDescent (columns Fixed)
open FusionPhysicalFrozenColumnRoots (marks poly inverses)
open FusionPhysicalFrozenRowFormula (numerator denominator)

open FusionPhysicalFrozenGrid (above rowSize)
private theorem positive {I:Type*} [Fintype I] {f:I→ℤ} {j:ℕ}
    (act:∃i,(j:ℤ)-1≤f i):0<gridSize f j := by
  classical
  obtain ⟨i,h⟩:=act
  rcases h.eq_or_lt with h|h
  · have le:=Finset.single_le_sum (f:=fun i=>if f i=(j:ℤ)-1 then 1 else 0)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    simp only [if_pos h.symm] at le
    unfold gridSize FusionPhysicalFrozenGrid.rowSize
    omega
  · have le:=Finset.single_le_sum (f:=fun i=>if (j:ℤ)-1<f i then 1 else 0)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    simp only [if_pos h] at le
    unfold gridSize FusionPhysicalFrozenGrid.above
    omega


variable {I:Type*} [Fintype I] {f:I→ℤ} {b:I→ℂ} {n:ℕ}

structure Data (n:ℕ) (f:I→ℤ) (b:I→ℂ) : Prop where
  nz : ∀ i, b i ≠ 0
  prod : ∏ i, -b i = 1
  rows : ∀ (j:ℕ), 0<j → (∃i, (j:ℤ)-1 ≤ f i) → Observed n f b j
  nest : ∀ {e:ℤ}, 0≤e → level f b (e+2) ∣ level f b e

private theorem remove_origin {P Q H:ℂ[X]} {m:ℕ} (np:P.eval 0≠0)
    (eq:H*P=X^m*Q):P∣Q:=by
  have cp:IsCoprime P (X:ℂ[X]):=by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases zero:z=0
    · subst z;exact Or.inl (by simpa only [coe_aeval_eq_eval] using np)
    · exact Or.inr (by simpa using zero)
  exact (cp.pow_right (n:=m)).dvd_of_dvd_mul_left ⟨H,eq.symm.trans (mul_comm H P)⟩


private theorem original {j:ℕ} (d : Data n f b)
    (jp:0<j) (act:∃i,(j:ℤ)-1≤f i) : denominator f b j ∣ numerator f b j:=by
  have nz:=d.nz
  obtain ⟨H,m,eq,_,_⟩:=read_poly nz d.prod jp (d.rows _ jp act)
  apply remove_origin _ eq
  have nonzero (c:I→ℂ) (nc:∀i,c i≠0) (e:ℤ):(level f c e).eval 0≠0:=by
    rw [FusionPhysicalFrozenColumnRoots.of_marks]
    apply FusionPhysicalFrozenColumnRoots.constant_ne
    intro z hz
    obtain ⟨i,_,rfl⟩:=FusionPhysicalFrozenColumnRoots.member hz
    exact nc i
  exact (show (denominator f b j).eval 0≠0 by
    rw [denominator,eval_mul];exact mul_ne_zero (nonzero b nz _) (nonzero _ (fun i=>inv_ne_zero (nz i)) _))


private theorem nested {j:ℕ} (d : Data n f b) (jp:0<j) :
    level f b ((j:ℤ)+1) ∣ level f b ((j:ℤ)-1) := by
  simpa only [show (j:ℤ)-1+2=(j:ℤ)+1 by ring] using d.nest (e:=(j:ℤ)-1) (by omega)

theorem fixed (d : Data n f b) (e:ℕ):Fixed f b e:=by
  have nz:=d.nz
  classical
  let m:=∑i,(f i).toNat
  have top (i:I):(f i)≤(m:ℤ):=by
    have s:(f i).toNat ≤ m:=single_le_sum (f:=fun k=>(f k).toNat) (fun _ _=>Nat.zero_le _) (mem_univ i)
    omega
  have empty {a:ℕ} (miss:¬∃i,(a:ℤ)≤f i):Fixed f b a:=by
    have em:univ.filter (fun i:I=>f i=(a:ℤ))=∅:=by ext i;have z:f i≠(a:ℤ):=fun eq=>miss ⟨i,eq.ge⟩;simp [z]
    simp [Fixed,marks,inverses,em]
  have walk (k:ℕ):∀a:ℕ,m < a+k→Fixed f b a:=by
    induction k with
    | zero=>intro a h; exact empty (fun ⟨i,v⟩=>by have t:=top i;omega)
    | succ k ih=>
      intro a h
      by_cases hit:∃i,(a:ℤ)≤f i
      · have upper:Fixed f b (((a+1:ℕ):ℤ)+1):=by
          simpa only [Nat.cast_add,Nat.cast_one,show (a:ℤ)+1+1=(a:ℤ)+2 by ring,Nat.cast_ofNat] using ih (a+2) (by omega)
        have act:∃i,((a+1:ℕ):ℤ)-1≤f i:=by simpa using hit
        simpa using (FusionPhysicalFrozenDescent.descend nz (nested d (Nat.succ_pos a)) upper
          (original d (Nat.succ_pos a) act)).1
      · exact empty hit
  exact walk (m+1) e (by omega)

structure Row (f:I→ℤ) (b:I→ℂ) (j:ℕ):Prop where
  factor : level f b ((j:ℤ)-1)=level f b ((j:ℤ)+1)*poly (columns f b j)
  grid : poly (columns f b j)∣FusionPhysicalAnnulus.U j*(1-X^(gridSize f j))
  constant_eq_one : (mid f b ((j:ℤ)-1)*mid f b ((j:ℤ)+1))⁻¹=1
  positive_endpoint : (poly (columns f b j)).eval 1≠0
  odd_endpoint : Odd j→Even (gridSize f j) ∧ (poly (columns f b j)).eval (-1)≠0


theorem physical {j:ℕ} (dat : Data n f b) (jp:0<j)
    (act:∃i,(j:ℤ)-1≤f i):Row f b j:=by
  have nz:=dat.nz
  classical
  let a:ℤ:=(j:ℤ)-1
  let c:ℤ:=(j:ℤ)+1
  let U:=FusionPhysicalAnnulus.U j
  let F:=poly (columns f b j)
  let B:=level f b c
  let K:=(mid f b a*mid f b c)⁻¹
  let S:=scale f b j
  let d:=gridSize f j
  have ns:S≠0:=FusionPhysicalFrozenRowFormula.scale_ne _ _ nz _
  have fc {z:ℤ} (h:0≤z):Fixed f b z:=(Int.toNat_of_nonneg h) ▸ (fixed dat z.toNat)
  have symmetry {z:ℤ} (h:0≤z):level f (fun i=>(b i)⁻¹) z=level f b z:=by
    rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.of_marks,
      FusionPhysicalFrozenColumnRoots.inverse_marks,←fc h]
  have nest:=nested dat jp
  have fact:level f b a=B*F:=by
    change level f b a=level f b c*poly (marks f b a-marks f b c)
    have le:marks f b c ≤ marks f b a:=by
      rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.of_marks] at nest
      simpa only [FusionPhysicalFrozenColumnRoots.roots] using
        (Polynomial.roots.le_of_dvd (FusionPhysicalFrozenColumnRoots.monic _).ne_zero nest)
    rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.of_marks,←FusionPhysicalFrozenColumnRoots.add,add_tsub_cancel_of_le le]
  obtain ⟨H,m,id,plus,minus⟩:=read_poly nz dat.prod jp (dat.rows _ jp act)
  have row:H*F=X^m*C S*U*(1-C K*X^d):=by
    change H*(level f b a*level f (fun i=>(b i)⁻¹) a)=X^m*(C S*U*
      (level f (fun i=>(b i)⁻¹) c*level f (fun i=>(b i)⁻¹) a-X^d*C K*level f b c*level f b a)) at id
    rw [symmetry (z:=a) (by dsimp [a];omega),symmetry (z:=c) (by dsimp [c];omega),fact] at id
    change H*(B*F*(B*F))=X^m*(C S*U*(B*(B*F)-X^d*C K*B*(B*F))) at id
    have nb:B≠0:=by dsimp only [B];rw [FusionPhysicalFrozenColumnRoots.of_marks];exact (FusionPhysicalFrozenColumnRoots.monic _).ne_zero
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nb) (FusionPhysicalFrozenColumnRoots.monic _).ne_zero : B^2*F≠0)
    linear_combination id
  obtain ⟨one,ok,odd⟩:=FusionPhysicalFrozenEndpointZeros.polynomial ns (positive act) row plus minus
  have dv:poly (columns f b j)∣U*FusionPhysicalFrozenHoleCounts.binomial f b j:=
    (FusionPhysicalFrozenDescent.descend nz nest (fc (by dsimp [c];omega) : Fixed f b c) (original dat jp act)).2
  change poly (columns f b j)∣U*(1-X^d*C K) at dv
  rw [one,C_1,mul_one] at dv
  exact ⟨fact,dv,one,ok,odd⟩


end XXZ.FusionPhysicalFrozenAllColumns
