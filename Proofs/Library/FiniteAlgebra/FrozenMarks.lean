import XXZ.PhaseThreeFrozenGrid

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalFrozenRowFormula, FusionPhysicalFrozenColumnRoots (before physical). Only the local algebraic declarations are used. -/
noncomputable section
open Polynomial Finset Filter
namespace XXZ.FusionPhysicalFrozenRowFormula
open FusionPhysicalFrozenGrid (P reciprocalP left right mid above rowSize gridSize scale)
open FusionPhysicalFrozenAnnulus (limitValue)
open FusionPhysicalFrozenRows (value)
open FusionPhysicalFrozenHoleCounts (level)
open FusionPhysicalFrozenGrid (splitHigh splitMid splitLayer invP)
open FusionPhysicalFrozenHoleCounts (ev)
variable {I:Type*} [Fintype I]

theorem eval_inverse (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):
    (level f (fun i=>(b i)⁻¹) e).eval y=reciprocalP f b e y:=by
  rw [ev];rfl

def denominator (f:I→ℤ) (b:I→ℂ) (j:ℕ):ℂ[X]:=
  level f b ((j:ℤ)-1)*level f (fun i=>(b i)⁻¹) ((j:ℤ)-1)

def numerator (f:I→ℤ) (b:I→ℂ) (j:ℕ):ℂ[X]:=
  let a:ℤ:=(j:ℤ)-1
  let h:ℤ:=(j:ℤ)+1
  let ib:=fun i=>(b i)⁻¹
  C (scale f b j)*FusionPhysicalAnnulus.U j*
   (level f ib h*level f ib a -
    X^(gridSize f j)*C ((mid f b a*mid f b h)⁻¹)*level f b h*level f b a)

theorem nonzero (f:I→ℤ) (b:I→ℂ) (nz:∀i,b i≠0) (e:ℤ):
    left f b e≠0 ∧ right f b e≠0 ∧ mid f b e≠0:=by
  unfold left right mid
  refine ⟨?_,?_,?_⟩ <;> apply prod_ne_zero_iff.mpr <;> intro i _ <;> split <;> simp [nz]

theorem scale_ne (f:I→ℤ) (b:I→ℂ) (nz:∀i,b i≠0) (j:ℕ):scale f b j≠0:=by
  unfold scale
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nonzero f b nz _).1 (nonzero f b nz _).1)
    (nonzero f b nz _).2.1) (nonzero f b nz _).2.1)

private theorem calc_row (x y m n a b c d l r p s p' s' u:ℂ)
    (nx:x≠0) (ny:y≠0) (hm:m≠0) (hn:n≠0) (na:a≠0) (nb:b≠0) (nc:c≠0) (nd:d≠0)
    (nl:l≠0) (nr:r≠0) (np:p≠0) (ns:s≠0) (np':p'≠0) (ns':s'≠0) :
    (-2:ℂ)⁻¹*(x/c)*(y/d)*(s*s')*u*
      ((-2)/(a*x*p*(b*y*s))-(-2)/(a*x⁻¹*(l*p'/m)*(b*y⁻¹*(r*s'/n)))) =
      (a*b*c*d)⁻¹*u*(s'*p'-(x*y)^2*m*n*(l*r)⁻¹*s*p)/(p*p'):=by
  let B:=(a*b*c*d)⁻¹*u
  let H:=(x*y)^2*m*n*(l*r)⁻¹
  let A:=B*s'/p
  let E:=B*H*s/p'
  calc
    _ = (x*x⁻¹)*(y*y⁻¹)*(s*s⁻¹)*A-(s'*s'⁻¹)*E:=by
      dsimp only [A,E,B,H]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ = (p'*p'⁻¹)*A-(p*p⁻¹)*E:=by
      rw [mul_inv_cancel₀ nx,mul_inv_cancel₀ ny,mul_inv_cancel₀ ns,mul_inv_cancel₀ ns',mul_inv_cancel₀ np',mul_inv_cancel₀ np]
      ring
    _ = _:=by dsimp only [A,E,B,H];simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring

/- The rational function for an arbitrary frozen physical fusion row.
Reciprocity within a layer is a conclusion to be sought and is not needed here. -/
theorem formula {f:I→ℤ} {b:I→ℂ} (nz:∀i,b i≠0) (L:ℕ) {j:ℕ} (jp:0<j) :
    ∀ᶠ y:ℂ in cofinite,limitValue L j f b y=(numerator f b j).eval y/(denominator f b j).eval y:=by
  classical
  have reg (c:I→ℂ) (e:ℤ) {y:ℂ} (h:∀i,y≠c i):P f c e y≠0:=by
    apply prod_ne_zero_iff.mpr
    intro i _;split <;> simp [sub_ne_zero.mpr (h i)]
  filter_upwards [eventually_cofinite_ne (0:ℂ),Filter.eventually_all.mpr (fun i=>eventually_cofinite_ne (b i)),
    Filter.eventually_all.mpr (fun i=>eventually_cofinite_ne ((b i)⁻¹))] with y ny off inv
  have j':(j:ℤ)≠0:=by omega
  have negOne:((-1):ℂ)^(2*L+1) = -1:=by rw [pow_add,pow_mul];norm_num
  have ex:y^(gridSize f j)=(y^(above f ((j:ℤ)-1))*y^(above f ((j:ℤ)+1)))^2*
      y^(rowSize f ((j:ℤ)-1))*y^(rowSize f ((j:ℤ)+1)):=by
    unfold gridSize
    rw [Nat.mul_comm 2,pow_add,pow_add,pow_mul,pow_add]
  simp only [numerator,denominator,eval_mul,eval_sub,eval_C,eval_pow,eval_X,ev,ex,
    limitValue,splitHigh,splitMid f b nz,value,FusionPhysicalFrozenRows.edge,j',ite_false,
    zero_sub,negOne,zero_add,one_mul,splitLayer,invP f b nz _ ny,inv_pow,scale]
  simp only [show (2:ℂ)*(-1)= -2 by norm_num]
  exact calc_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pow_ne_zero _ ny) (pow_ne_zero _ ny)
    (pow_ne_zero _ ny) (pow_ne_zero _ ny) (nonzero f b nz _).1 (nonzero f b nz _).1
    (nonzero f b nz _).2.1 (nonzero f b nz _).2.1 (nonzero f b nz _).2.2 (nonzero f b nz _).2.2
    (reg b _ off) (reg b _ off) (reg _ _ inv) (reg _ _ inv)

end XXZ.FusionPhysicalFrozenRowFormula

namespace XXZ.FusionPhysicalFrozenColumnRoots
open FusionPhysicalFrozenRows (Germ)
open FusionPhysicalFrozenHoleCounts (level)
open FusionPhysicalFrozenRowFormula (numerator denominator)
variable {I:Type*} [Fintype I]

def marks (f:I→ℤ) (b:I→ℂ) (e:ℤ):Multiset ℂ:=(univ.filter (fun i=>f i=e)).val.map b
def poly (m:Multiset ℂ):ℂ[X]:=(m.map (fun z=>X-C z)).prod
def inverses (m:Multiset ℂ):Multiset ℂ:=m.map (fun z=>z⁻¹)

theorem monic (m:Multiset ℂ):(poly m).Monic:=monic_multiset_prod_of_monic _ _ (fun z _=>monic_X_sub_C z)
theorem roots (m:Multiset ℂ):(poly m).roots=m:=roots_multiset_prod_X_sub_C _
theorem degree (m:Multiset ℂ):(poly m).natDegree=m.card:=natDegree_multiset_prod_X_sub_C_eq_card _
theorem add (m s:Multiset ℂ):poly (m+s)=poly m*poly s:=by simp [poly]
theorem invert_add (m s:Multiset ℂ):inverses (m+s)=inverses m+inverses s:=by simp [inverses]
theorem inverse_marks (f:I→ℤ) (b:I→ℂ) (e:ℤ):marks f (fun i=>(b i)⁻¹) e=inverses (marks f b e):=by
  simp [marks,inverses,Function.comp_def]
theorem of_marks (f:I→ℤ) (b:I→ℂ) (e:ℤ):level f b e=poly (marks f b e):=by
  classical
  simp only [level,marks,poly,Multiset.map_map,Function.comp_def,←Finset.prod_eq_multiset_prod,Finset.prod_filter]
theorem member {f:I→ℤ} {b:I→ℂ} {e:ℤ} {w:ℂ} (hw:w∈marks f b e):∃i,f i=e ∧ b i=w:=by
  classical
  obtain ⟨i,mem,eq⟩:=Multiset.mem_map.mp hw
  exact ⟨i,(mem_filter.mp mem).2,eq⟩
theorem constant_ne {m:Multiset ℂ} (nz:∀w∈m,w≠0):(poly m).eval 0≠0:=by
  intro h
  have mem:= (mem_roots (monic m).ne_zero).mpr h
  rw [roots] at mem
  exact nz 0 mem rfl

/- A necessary polynomial divisibility for the original spin chain, at
every active positive fusion row. No reciprocal pairing of leading
coefficients within the same layer or unit modulus is presupposed. -/
end XXZ.FusionPhysicalFrozenColumnRoots
