import XXZ.PhaseThreePrimitiveGerm

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalAnnulus U, FusionPhysicalFrozenAnnulus limitValue, FrozenGrid, FrozenHoleCounts through binomial. Only the local algebraic declarations are used. -/
noncomputable section
open Polynomial Filter Finset
namespace XXZ.FusionPhysicalAnnulus

def U (j:ℕ) : ℂ[X] := if Even j then X+1 else 1

end XXZ.FusionPhysicalAnnulus
namespace XXZ.FusionPhysicalFrozenAnnulus
open FusionPhysicalAnnulus (U)
open FusionPhysicalFrozenRows (value)
def atom (c y:ℂ):ℂ:=(y-c)*(1-c*y)/(-c)
def ends (e f:ℤ) (c y:ℂ):ℂ:=if f=e then atom c y else 1
def initial (e f:ℤ) (c y:ℂ):ℂ:=if e<f then y/(-c) else 1
def limitValue {I:Type*} [Fintype I] (L j:ℕ) (f:I→ℤ) (b:I→ℂ) (y:ℂ):ℂ:=
  (-2:ℂ)⁻¹*(∏i,initial ((j:ℤ)-1) (f i) (b i) y)*(∏i,initial ((j:ℤ)+1) (f i) (b i) y)*
    (∏i,ends ((j:ℤ)+1) (f i) (b i) y)*(U j).eval y*
    (value L f b j y-value L f b j y⁻¹)

end XXZ.FusionPhysicalFrozenAnnulus

namespace XXZ.FusionPhysicalFrozenGrid
open FusionPhysicalFrozenRows (layer value)
open FusionPhysicalFrozenAnnulus (limitValue)
open FusionPhysicalFrozenAnnulus (initial ends atom)

variable {I:Type*} [Fintype I]
def P (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):ℂ:=∏i,if f i=e then y-b i else 1
def reciprocalP (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):ℂ:=∏i,if f i=e then y-(b i)⁻¹ else 1
def left (f:I→ℤ) (b:I→ℂ) (e:ℤ):ℂ:=∏i,if f i<e then -b i else 1
def right (f:I→ℤ) (b:I→ℂ) (e:ℤ):ℂ:=∏i,if e<f i then -b i else 1
def mid (f:I→ℤ) (b:I→ℂ) (e:ℤ):ℂ:=∏i,if f i=e then -b i else 1
def above (f:I→ℤ) (e:ℤ):ℕ:=∑i,if e<f i then 1 else 0
def rowSize (f:I→ℤ) (e:ℤ):ℕ:=∑i,if f i=e then 1 else 0

omit [Fintype I] in
private theorem powers (s:Finset I) (k:I→ℕ) (z:ℂ):z^(∑i∈s,k i)=∏i∈s,z^(k i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s ns ih=>rw [sum_insert ns,prod_insert ns,pow_add,ih]

theorem splitLayer (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):
    layer f b e y=left f b e*y^(above f e)*P f b e y := by
  rw [layer,left,above,P,powers,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases lt_trichotomy (f i) e with lo|eq|hi
  · simp [FusionPhysicalFrozenRows.factor,lo,not_lt_of_gt lo,ne_of_lt lo]
  · simp [FusionPhysicalFrozenRows.factor,eq]
  · simp [FusionPhysicalFrozenRows.factor,hi,not_lt_of_gt hi,ne_of_gt hi]

theorem splitHigh (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):
    (∏i,initial e (f i) (b i) y)=y^(above f e)/right f b e := by
  rw [above,right,powers,←prod_div_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h:e<f i <;> simp [initial,h]

theorem splitMid (f:I→ℤ) (b:I→ℂ) (nz:∀i,b i≠0) (e:ℤ) (y:ℂ):
    (∏i,ends e (f i) (b i) y)=P f b e y*reciprocalP f b e y := by
  rw [P,reciprocalP,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h:f i=e
  · simp only [ends,atom,h,if_pos]
    field_simp [nz i];ring
  · simp [ends,h]

theorem invP (f:I→ℤ) (b:I→ℂ) (nz:∀i,b i≠0) (e:ℤ) {y:ℂ} (ny:y≠0):
    P f b e y⁻¹=mid f b e*reciprocalP f b e y/y^(rowSize f e) := by
  rw [P,mid,reciprocalP,rowSize,powers,←prod_mul_distrib,←prod_div_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h:f i=e
  · simp only [h,if_pos,pow_one];field_simp [ny,nz i];ring
  · simp [h]

def gridSize (f:I→ℤ) (j:ℕ):ℕ:=
  2*(above f ((j:ℤ)-1)+above f ((j:ℤ)+1))+rowSize f ((j:ℤ)-1)+rowSize f ((j:ℤ)+1)
def scale (f:I→ℤ) (b:I→ℂ) (j:ℕ):ℂ:=
  (left f b ((j:ℤ)-1)*left f b ((j:ℤ)+1)*right f b ((j:ℤ)-1)*right f b ((j:ℤ)+1))⁻¹

private theorem algebra (x y m n a b c d l r p s u:ℂ)
    (nx:x≠0) (ny:y≠0) (ns:s≠0):
    (-2:ℂ)⁻¹*(x/c)*(y/d)*(s*s)*u*
    ((-2)/(a*x*p*(b*y*s))-(-2)/(a*x⁻¹*(l*p/m)*(b*y⁻¹*(r*s/n)))) =
    (a*b*c*d)⁻¹*u*(1-(x*y)^2*m*n/(l*r))*(s/p) := by
  have expand:
      (-2:ℂ)⁻¹*(x/c)*(y/d)*(s*s)*u*
        ((-2)/(a*x*p*(b*y*s))-(-2)/(a*x⁻¹*(l*p/m)*(b*y⁻¹*(r*s/n)))) =
      (x*x⁻¹)*(y*y⁻¹)*(s*s⁻¹)*(a*b*c*d)⁻¹*u*(s/p)-
      (s*s⁻¹)*(a*b*c*d)⁻¹*u*((x*y)^2*m*n/(l*r))*(s/p) := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [expand,mul_inv_cancel₀ nx,mul_inv_cancel₀ ny,mul_inv_cancel₀ ns]
  ring

/-- A reciprocal frozen layer at each end of the row gives a single binomial.
The product of constant terms is kept explicit, so either sign is allowed. -/
theorem grid {f:I→ℤ} {b:I→ℂ} (nz:∀i,b i≠0) {L j:ℕ} (jp:0<j) {y:ℂ} (ny:y≠0)
    (rm:reciprocalP f b ((j:ℤ)-1) y=P f b ((j:ℤ)-1) y)
    (rp:reciprocalP f b ((j:ℤ)+1) y=P f b ((j:ℤ)+1) y)
    (nr:P f b ((j:ℤ)+1) y≠0):
    limitValue L j f b y=scale f b j*(FusionPhysicalAnnulus.U j).eval y*
      (1-y^(gridSize f j)/(mid f b ((j:ℤ)-1)*mid f b ((j:ℤ)+1)))*
        (P f b ((j:ℤ)+1) y/P f b ((j:ℤ)-1) y) := by
  have j':(j:ℤ)≠0:=by omega
  have negOne:((-1):ℂ)^(2*L+1) = -1:=by rw [pow_add,pow_mul];norm_num
  have ex:y^(gridSize f j)=(y^(above f ((j:ℤ)-1))*y^(above f ((j:ℤ)+1)))^2*
      y^(rowSize f ((j:ℤ)-1))*y^(rowSize f ((j:ℤ)+1)):=by
    unfold gridSize
    rw [Nat.mul_comm 2,pow_add,pow_add,pow_mul,pow_add]
  rw [ex]
  simp only [limitValue,splitHigh,splitMid f b nz,rm,rp,value,FusionPhysicalFrozenRows.edge,j',ite_false,
    zero_sub,negOne,zero_add,one_mul,splitLayer,invP f b nz _ ny,inv_pow,scale]
  convert algebra _ _ _ _ _ _ _ _ _ _ _ _ _ (pow_ne_zero _ ny) (pow_ne_zero _ ny)
    nr using 1; ring

end XXZ.FusionPhysicalFrozenGrid

namespace XXZ.FusionPhysicalFrozenHoleCounts
open FusionPhysicalFrozenGrid (gridSize mid P)

def level {I:Type*} [Fintype I] (f:I→ℤ) (b:I→ℂ) (e:ℤ):ℂ[X]:=
  ∏i,if f i=e then X-C (b i) else 1

theorem ev {I:Type*} [Fintype I] (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):
    (level f b e).eval y=P f b e y:=by
  simp only [level,P,eval_prod]
  apply prod_congr rfl
  intro i _
  split <;> simp_all

def binomial {I:Type*} [Fintype I] (f:I→ℤ) (b:I→ℂ) (j:ℕ):ℂ[X]:=
  1-X^(gridSize f j)*C ((mid f b ((j:ℤ)-1)*mid f b ((j:ℤ)+1))⁻¹)

end XXZ.FusionPhysicalFrozenHoleCounts
