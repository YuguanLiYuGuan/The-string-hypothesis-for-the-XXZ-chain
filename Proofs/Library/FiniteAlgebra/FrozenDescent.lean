import XXZ.PhaseThreeFrozenMarks

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionScalarReciprocalDivisor (through rigidity), FusionPhysicalFrozenDescent. Only the local algebraic declarations are used. -/
noncomputable section
open Polynomial
namespace XXZ.FusionScalarReciprocalDivisor

/- Two monic polynomials of the same degree dividing one another up to
a common factor of degree at most one coincide. -/
theorem equal {P Q U : ℂ[X]} (mp : P.Monic) (mq : Q.Monic) (degree : P.natDegree=Q.natDegree)
    (unit : U≠0) (low : U.natDegree≤1) (pd : P∣U*Q) (qd : Q∣U*P) : P=Q := by
  by_contra ne
  have diff := sub_ne_zero.mpr ne
  let T:=U*(P-Q)
  have tn : T≠0 := mul_ne_zero unit diff
  have pt : P∣T := by rw [show T=U*P-U*Q by dsimp [T];ring];exact dvd_sub (dvd_mul_left _ _) pd
  have qt : Q∣T := by rw [show T=U*P-U*Q by dsimp [T];ring];exact dvd_sub qd (dvd_mul_left _ _)
  have lt:=degree_sub_lt ((degree_eq_natDegree mp.ne_zero).trans (by rw [degree,degree_eq_natDegree mq.ne_zero]))
    mp.ne_zero (mp.leadingCoeff.trans mq.leadingCoeff.symm)
  rw [degree_eq_natDegree diff,degree_eq_natDegree mp.ne_zero] at lt
  have limit : T.natDegree≤P.natDegree := by
    rw [show T.natDegree=U.natDegree+(P-Q).natDegree from natDegree_mul unit diff]
    have : (P-Q).natDegree<P.natDegree := by exact_mod_cast lt
    omega
  have a:=eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mp pt limit
  have b:=eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mq qt (degree ▸ limit)
  exact ne (mul_left_cancel₀ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr tn)) (a.symm.trans b))

/- The full product, with its multiplicities, is required in the input.
The conclusion includes the exceptional zero of the linear prefactor. -/
theorem rigidity {P Q U : ℂ[X]} (mp : P.Monic) (mq : Q.Monic) (degree : P.natDegree=Q.natDegree)
    (origin : Q.eval 0≠0) (unit : U≠0) (low : U.natDegree≤1) {K : ℂ} (nk : K≠0) {d : ℕ}
    (row : P*Q∣U*(Q-C K*X^d*P)) : P=Q ∧ P∣U*(1-C K*X^d) := by
  let H : ℂ[X] := C K*X^d
  have all : P*Q∣U*Q-H*(U*P) := by convert row using 1 <;> dsimp [H] <;> ring
  have psub := (dvd_mul_right P Q).trans all
  have qsub := (dvd_mul_left Q P).trans all
  have pd : P∣U*Q := (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) H)).mp psub
  have cop : IsCoprime Q H := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases eq:z=0
    · left;simpa [eq] using origin
    · right;simpa [H] using mul_ne_zero nk (pow_ne_zero d eq)
  have qd := cop.dvd_of_dvd_mul_left ((dvd_sub_right (dvd_mul_left Q U)).mp qsub)
  have ident:=equal mp mq degree unit low pd qd
  refine ⟨ident,?_⟩
  subst Q
  have cleared : P*P∣P*(U*(1-C K*X^d)) := by convert row using 1 <;> ring
  exact (mul_dvd_mul_iff_left mp.ne_zero).mp cleared

end XXZ.FusionScalarReciprocalDivisor

namespace XXZ.FusionPhysicalFrozenDescent
open FusionPhysicalFrozenColumnRoots (marks poly inverses)
open FusionPhysicalFrozenHoleCounts (level binomial)
open FusionPhysicalFrozenRowFormula (numerator denominator)
open FusionPhysicalFrozenGrid (mid scale gridSize)
variable {I:Type*} [Fintype I]

def columns (f:I→ℤ) (b:I→ℂ) (j:ℕ):Multiset ℂ:=
  marks f b ((j:ℤ)-1)-marks f b ((j:ℤ)+1)

def Fixed (f:I→ℤ) (b:I→ℂ) (e:ℤ):Prop:=
  marks f b e=inverses (marks f b e)

private theorem cancel {H P Q U F T:ℂ[X]} {c:ℂ} (nh:H≠0) (nc:c≠0)
    (eq:C c*U*(H* (H*Q)-F*H*(H*P))=((H*P)*(H*Q))*T) : P*Q∣U*(Q-F*P):=by
  refine ⟨C c⁻¹*T,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr nc) (pow_ne_zero 2 nh) : C c*H^2≠0)
  calc
    C c*H^2*(U*(Q-F*P))=C c*U*(H*(H*Q)-F*H*(H*P)):=by ring
    _=((H*P)*(H*Q))*T:=eq
    _=(C c*C c⁻¹)*((H*P)*(H*Q))*T:=by rw [←C_mul,mul_inv_cancel₀ nc,C_1,one_mul]
    _=C c*H^2*(P*Q*(C c⁻¹*T)):=by ring

/- Remove the known upper layer with multiplicity. A linear bare factor
suffices to force the remaining column polynomial to equal its reciprocal. -/
theorem descend {f:I→ℤ} {b:I→ℂ} (nz:∀i,b i≠0) {j:ℕ}
    (nested:level f b ((j:ℤ)+1)∣level f b ((j:ℤ)-1))
    (upper:Fixed f b ((j:ℤ)+1)) (raw:denominator f b j∣numerator f b j) :
    Fixed f b ((j:ℤ)-1) ∧
    poly (columns f b j)∣FusionPhysicalAnnulus.U j*binomial f b j := by
  let a:ℤ:=(j:ℤ)-1
  let h:ℤ:=(j:ℤ)+1
  let m:=marks f b a
  let t:=marks f b h
  let c:=columns f b j
  have le:t ≤ m:=by
    rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.of_marks] at nested
    simpa only [FusionPhysicalFrozenColumnRoots.roots] using
      (Polynomial.roots.le_of_dvd (FusionPhysicalFrozenColumnRoots.monic _).ne_zero nested)
  have split:m=t+c:=(add_tsub_cancel_of_le le).symm
  have same:t=inverses t:=upper
  have orig:level f b a=poly t*poly c:=by rw [FusionPhysicalFrozenColumnRoots.of_marks];change poly m=_;rw [split,FusionPhysicalFrozenColumnRoots.add]
  have top:level f b h=poly t:=FusionPhysicalFrozenColumnRoots.of_marks ..
  have upper':level f (fun i=>(b i)⁻¹) h=poly t:=by rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.inverse_marks];exact congrArg poly same.symm
  have reflected:level f (fun i=>(b i)⁻¹) a=poly t*poly (inverses c):=by
    rw [FusionPhysicalFrozenColumnRoots.of_marks,FusionPhysicalFrozenColumnRoots.inverse_marks]
    change poly (inverses m)=_
    rw [split,FusionPhysicalFrozenColumnRoots.invert_add,←same,FusionPhysicalFrozenColumnRoots.add]
  let k:=(mid f b a*mid f b h)⁻¹
  have nk:k≠0:=inv_ne_zero (mul_ne_zero (FusionPhysicalFrozenRowFormula.nonzero f b nz _).2.2
    (FusionPhysicalFrozenRowFormula.nonzero f b nz _).2.2)
  have cp:poly c*poly (inverses c)∣FusionPhysicalAnnulus.U j*(poly (inverses c)-C k*X^(gridSize f j)*poly c):=by
    obtain ⟨T,eq⟩:=raw
    change C (scale f b j)*FusionPhysicalAnnulus.U j*
      (level f (fun i=>(b i)⁻¹) h*level f (fun i=>(b i)⁻¹) a -
        X^(gridSize f j)*C k*level f b h*level f b a)=level f b a*level f (fun i=>(b i)⁻¹) a*T at eq
    rw [orig,top,upper',reflected,mul_comm (X^(gridSize f j)) (C k)] at eq
    exact cancel (FusionPhysicalFrozenColumnRoots.monic t).ne_zero (FusionPhysicalFrozenRowFormula.scale_ne _ _ nz _) eq
  have unit:(FusionPhysicalAnnulus.U j)≠0:=by
    unfold FusionPhysicalAnnulus.U;split
    · exact (monic_X_add_C (1:ℂ)).ne_zero
    · exact one_ne_zero
  have low:(FusionPhysicalAnnulus.U j).natDegree≤1:=by
    unfold FusionPhysicalAnnulus.U;split
    · compute_degree
    · simp
  have nc:∀w∈inverses c,w≠0:=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=Multiset.mem_map.mp hw
    have hm:z∈m:=by rw [split];exact Multiset.mem_add.mpr (Or.inr hz)
    obtain ⟨i,_,rfl⟩:=FusionPhysicalFrozenColumnRoots.member hm
    exact inv_ne_zero (nz i)
  have dim:(poly c).natDegree=(poly (inverses c)).natDegree:=by simp [FusionPhysicalFrozenColumnRoots.degree,inverses]
  obtain ⟨p,div⟩:=FusionScalarReciprocalDivisor.rigidity (FusionPhysicalFrozenColumnRoots.monic _)
    (FusionPhysicalFrozenColumnRoots.monic _) dim (FusionPhysicalFrozenColumnRoots.constant_ne nc) unit low nk cp
  have ident:c=inverses c:=by simpa only [FusionPhysicalFrozenColumnRoots.roots] using congrArg Polynomial.roots p
  constructor
  · change m=inverses m
    rw [split,FusionPhysicalFrozenColumnRoots.invert_add,←same,←ident]
  · simpa only [binomial,mul_comm (X^(gridSize f j))] using div

end XXZ.FusionPhysicalFrozenDescent
