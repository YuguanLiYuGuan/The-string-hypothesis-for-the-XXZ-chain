import XXZ.PhaseThreePrimitiveLimit

/-! Adapted from the Lean 4.19 project's FusionPhysicalFrozenRows.lean
and FusionWidePhysical.lean lines 10–15 and 144–182. Only the scalar
shift and reciprocal identities are needed from the latter file. -/

noncomputable section
open Polynomial Finset
namespace XXZ.FusionWidePhysical

/-- Positive and negative integer shifts of the physical row with the same A. -/
def V (L : ℕ) (q : ℂ) (A : ℂ[X]) (e : ℤ) (Y : ℂ) :=
  2*(q^e*Y-1)^(2*L+1)/((q^e*Y+1)*A.eval (q^(e-1)*Y)*A.eval (q^(e+1)*Y))

def W (L : ℕ) (q : ℂ) (A : ℂ[X]) (j : ℕ) (Y : ℂ) :=
  ∑ i∈range (j+1), V L q A (2*(i:ℤ)-j) Y

def basic (L : ℕ) (q : ℂ) (A : ℂ[X]) (x : ℂ) :=
   2*(x-1)^(2*L+1)/((x+1)*A.eval (q⁻¹*x)*A.eval (q*x))

theorem shifted (L : ℕ) {q : ℂ} (nq : q≠0) (A : ℂ[X]) (e : ℤ) (Y : ℂ) :
    V L q A e Y=basic L q A (q^e*Y) := by
  unfold V basic
  simp only [zpow_sub₀ nq,zpow_add₀ nq,zpow_one,div_eq_mul_inv]
  ac_rfl

theorem reflected (L : ℕ) {q x : ℂ} (nq : q≠0) (nx : x≠0) (A : ℂ[X])
    (recip : ∀ z : ℂ, z≠0 → A.eval z=z^L*A.eval z⁻¹) :
    basic L q A x⁻¹ = -basic L q A x := by
  have N := pow_ne_zero (2*L+1) nx
  have num : x^(2*L+1)*(2*(x⁻¹-1)^(2*L+1)) = -(2*(x-1)^(2*L+1)) := by
    rw [mul_left_comm,←mul_pow,show x*(x⁻¹-1)=-(x-1) by field_simp; ring]
    rw [Odd.neg_pow (by exact ⟨L,by omega⟩ : Odd (2*L+1))]
    ring
  have pq := recip (q*x) (mul_ne_zero nq nx)
  have iq := recip (q⁻¹*x) (mul_ne_zero (inv_ne_zero nq) nx)
  simp only [mul_inv_rev,inv_inv] at pq iq
  have pow : (q*x)^L*(q⁻¹*x)^L = x^L*x^L := by
    rw [←mul_pow,←mul_pow];congr 1;field_simp
  have den : x^(2*L+1)*((x⁻¹+1)*A.eval (q⁻¹*x⁻¹)*A.eval (q*x⁻¹)) =
      (x+1)*A.eval (q⁻¹*x)*A.eval (q*x) := by
    conv_rhs => rw [iq,pq]
    rw [mul_comm (x⁻¹) q,mul_comm (x⁻¹) q⁻¹,show x^(2*L+1)=x^L*x^L*x by rw [pow_succ,two_mul,pow_add],←pow]
    have hx : x*(x⁻¹+1)=x+1 := by field_simp;ring
    linear_combination (q*x)^L*(q⁻¹*x)^L*A.eval (q⁻¹*x⁻¹)*A.eval (q*x⁻¹)*hx
  unfold basic
  calc
    _ = _ := (mul_div_mul_left _ _ N).symm
    _ = _ := by rw [num,den,neg_div]

theorem flip (L : ℕ) {q Y : ℂ} (nq : q≠0) (ny : Y≠0) (A : ℂ[X])
    (recip : ∀ z : ℂ, z≠0 → A.eval z=z^L*A.eval z⁻¹) (j : ℤ) :
    V L q A (-j) Y = -V L q A j Y⁻¹ := by
  simp only [shifted L nq]
  have hn := reflected L nq (mul_ne_zero (zpow_ne_zero j nq) (inv_ne_zero ny)) A recip
  simpa only [mul_inv_rev,inv_inv,zpow_neg,mul_comm Y] using hn

end XXZ.FusionWidePhysical

open Polynomial Filter Finset Complex
open scoped Topology
namespace XXZ.FusionPhysicalFrozenRows

variable {I S:Type*} [Fintype I]

def order (f:I→ℤ) (e:ℤ):ℤ:=∑i,min e (f i)
def factor (e f:ℤ) (b y:ℂ):ℂ:=if f<e then -b else if e<f then y else y-b
def layer (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):ℂ:=∏i,factor e (f i) (b i) y

/-- Only the finite-chain root germ enters this computation. The variable
on a test circle can move while q tends to zero. Multiple roots are allowed. -/
structure Germ (l:Filter S) (q:S→ℂ) (A:S→ℂ[X]) (f:I→ℤ) (b:I→ℂ) where
  roots : S→I→ℂ
  representation : ∀ᶠ t in l,∀z:ℂ,(A t).eval z=∏i,(z-(q t)^(f i)*roots t i)
  leading : ∀i,Tendsto (fun t=>roots t i) l (𝓝 (b i))

theorem positive_pow {l:Filter S} {q:S→ℂ} (lim:Tendsto q l (𝓝 0)) {e:ℤ} (pos:0<e):
    Tendsto (fun t=>(q t)^e) l (𝓝 0) := by
  have eq:e=(((e-1).toNat+1:ℕ):ℤ):=by omega
  rw [eq]
  simpa only [zpow_natCast,zero_pow (Nat.succ_ne_zero _)] using lim.pow ((e-1).toNat+1)

private def term (q:ℂ) (e f:ℤ) (b y:ℂ):ℂ:=q^(e-min e f)*y-q^(f-min e f)*b

private theorem term_limit {l:Filter S} {q b y:S→ℂ} {c w:ℂ} (lim:Tendsto q l (𝓝 0))
    (lb:Tendsto b l (𝓝 c)) (ly:Tendsto y l (𝓝 w)) (e f:ℤ):
    Tendsto (fun t=>term (q t) e f (b t) (y t)) l (𝓝 (factor e f c w)) := by
  rcases lt_trichotomy f e with h|rfl|h
  · simpa [term,factor,min_eq_right h.le,h] using ((positive_pow lim (sub_pos.mpr h)).mul ly).sub lb
  · simpa [term,factor] using ly.sub lb
  · simpa [term,factor,min_eq_left h.le,h,not_lt_of_gt h] using ly.sub ((positive_pow lim (sub_pos.mpr h)).mul lb)

omit [Fintype I] in
private theorem zprod (q:ℂ) (nq:q≠0) (v:I→ℤ) (s:Finset I):q^(∑i∈s,v i)=∏i∈s,q^(v i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s h ih=>rw [sum_insert h,prod_insert h,zpow_add₀ nq,ih]

/-- The physical normalization at zero forces the total exponent to vanish. -/
theorem balanced {l:Filter S} [NeBot l] {q:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ} (g:Germ l q A f b)
    (nq:∀ᶠ t in l,q t≠0) (lim:Tendsto q l (𝓝 0)) (unit:∀ᶠ t in l,(A t).eval 0=1)
    (nz:∀i,b i≠0):∑i,f i=0 := by
  have id:∀ᶠ t in l,(q t)^(∑i,f i)*(∏i,-g.roots t i)=1:=by
    filter_upwards [nq,unit,g.representation] with t nt org rep
    rw [zprod _ nt,←Finset.prod_mul_distrib,←org,rep]
    apply Finset.prod_congr rfl
    intro i _
    ring
  have coeff:=tendsto_finsetProd univ (fun i _=>(g.leading i).neg)
  have non:∏i,-b i≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>neg_ne_zero.mpr (nz i))
  rcases lt_trichotomy (∑i,f i) 0 with neg|zero|pos
  · have power:=positive_pow lim (neg_pos.mpr neg)
    have eq:∀ᶠ t in l,(q t)^(-(∑i,f i))=∏i,-g.roots t i:=by
      filter_upwards [nq,id] with t nt ht
      rw [zpow_neg]
      have ne:=zpow_ne_zero (∑i,f i) nt
      apply mul_left_cancel₀ ne
      rwa [mul_inv_cancel₀ ne,eq_comm]
    exact False.elim (non (tendsto_nhds_unique (power.congr' eq) coeff).symm)
  · exact zero
  · have v:=(positive_pow lim pos).mul coeff
    rw [zero_mul] at v
    have impossible:(0:ℂ)=1:=tendsto_nhds_unique (v.congr' id) tendsto_const_nhds
    exact False.elim (zero_ne_one impossible)

theorem eval {l:Filter S} {q:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ} (g:Germ l q A f b)
    (nq:∀ᶠ t in l,q t≠0) (lim:Tendsto q l (𝓝 0)) (e:ℤ) {y:S→ℂ} {w:ℂ} (ly:Tendsto y l (𝓝 w)):
    Tendsto (fun t=>(A t).eval ((q t)^e*y t)/(q t)^(order f e)) l (𝓝 (layer f b e w)) := by
  classical
  apply (tendsto_finsetProd univ (fun i _=>term_limit lim (g.leading i) ly e (f i))).congr'
  filter_upwards [nq,g.representation] with t nz rep
  apply (eq_div_iff (zpow_ne_zero _ nz)).mpr
  rw [rep,order,zprod _ nz,mul_comm,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [term,mul_sub,←mul_assoc,←zpow_add₀ nz]
  rw [show min e (f i)+(e-min e (f i))=e by omega,
      show min e (f i)+(f i-min e (f i))=f i by omega]

def weight (f:I→ℤ) (e:ℤ):ℤ:=order f (e-1)+order f (e+1)
def edge (e:ℤ) (y:ℂ):ℂ:=if e=0 then y else 0
def value (L:ℕ) (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):ℂ:=
  2*(edge e y-1)^(2*L+1)/((edge e y+1)*layer f b (e-1) y*layer f b (e+1) y)
def RegularAt (f:I→ℤ) (b:I→ℂ) (e:ℤ) (y:ℂ):Prop:=
  edge e y+1≠0 ∧ layer f b (e-1) y≠0 ∧ layer f b (e+1) y≠0

theorem row {l:Filter S} {q:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ} (g:Germ l q A f b)
    (nq:∀ᶠ t in l,q t≠0) (lim:Tendsto q l (𝓝 0)) (L:ℕ) {e:ℤ} (ep:0≤e)
    {y:S→ℂ} {w:ℂ} (ly:Tendsto y l (𝓝 w)) (reg:RegularAt f b e w) :
    Tendsto (fun t=>(q t)^(weight f e)*FusionWidePhysical.V L (q t) (A t) e (y t))
      l (𝓝 (value L f b e w)) := by
  have xy:Tendsto (fun t=>(q t)^e*y t) l (𝓝 (edge e w)):=by
    rcases eq_or_lt_of_le ep with h|h
    · simp [←h,edge,ly]
    · simpa [edge,h.ne'] using (positive_pow lim h).mul ly
  have left:=eval g nq lim (e-1) ly
  have right:=eval g nq lim (e+1) ly
  have numerator:=((xy.sub_const 1).pow (2*L+1)).const_mul (2:ℂ)
  have den:=((xy.add_const 1).mul left).mul right
  apply (numerator.div den (mul_ne_zero (mul_ne_zero reg.1 reg.2.1) reg.2.2)).congr'
  filter_upwards [nq] with t nz
  dsimp [FusionWidePhysical.V,weight]
  rw [zpow_add₀ nz (order f (e-1)) (order f (e+1))]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem weight_lt (f:I→ℤ) {e j:ℤ} (lt:e<j) (active:∃i,j-1≤f i):
    weight f e<weight f j := by
  obtain ⟨i,hi⟩:=active
  have le (a b:ℤ) (h:a≤b):order f a≤order f b:=
    Finset.sum_le_sum (fun k _=>min_le_min_right _ h)
  have strict:order f (e-1)<order f (j-1):=by
    apply Finset.sum_lt_sum (fun k _=>min_le_min_right _ (by omega))
    exact ⟨i,mem_univ _,by rw [min_eq_left hi,min_eq_left (by omega : e-1≤f i)];omega⟩
  exact add_lt_add_of_lt_of_le strict (le _ _ (by omega))

theorem interior {l:Filter S} {q:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ} (g:Germ l q A f b)
    (nq:∀ᶠ t in l,q t≠0) (lim:Tendsto q l (𝓝 0)) (L:ℕ) {e j:ℤ} (ep:0≤e) (lt:e<j)
    (active:∃i,j-1≤f i) {y:S→ℂ} {w:ℂ} (ly:Tendsto y l (𝓝 w)) (reg:RegularAt f b e w) :
    Tendsto (fun t=>(q t)^(weight f j)*FusionWidePhysical.V L (q t) (A t) e (y t)) l (𝓝 0) := by
  have p:=positive_pow lim (sub_pos.mpr (weight_lt f lt active))
  have v:=row g nq lim L ep ly reg
  have result:=p.mul v
  rw [zero_mul] at result
  apply result.congr'
  filter_upwards [nq] with t nz
  rw [←mul_assoc,←zpow_add₀ nz,sub_add_cancel]

private theorem negative {l:Filter S} {q:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} (L:ℕ) {j e:ℤ}
    (nq:∀ᶠ t in l,q t≠0) (rec:∀ᶠ t in l,∀z:ℂ,z≠0 → (A t).eval z=z^L*(A t).eval z⁻¹)
    {y:S→ℂ} {w z:ℂ} (ly:Tendsto y l (𝓝 w)) (nw:w≠0)
    (h:Tendsto (fun t=>(q t)^(weight f j)*FusionWidePhysical.V L (q t) (A t) e (y t)⁻¹) l (𝓝 z)):
    Tendsto (fun t=>(q t)^(weight f j)*FusionWidePhysical.V L (q t) (A t) (-e) (y t)) l (𝓝 (-z)) := by
  apply h.neg.congr'
  filter_upwards [nq,rec,ly.eventually_ne nw] with t n r ny
  simp only [FusionWidePhysical.flip L n ny _ r,mul_neg]

/-- At any active positive height only the two ends of the actual finite
sum survive. All evaluations are away from the finite set of zeros of the
frozen layer polynomials. Circle centres themselves need not be regular. -/
theorem fused {l:Filter S} {q:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ} (g:Germ l q A f b)
    (nq:∀ᶠ t in l,q t≠0) (lim:Tendsto q l (𝓝 0)) (L:ℕ)
    (rec:∀ᶠ t in l,∀z:ℂ,z≠0 → (A t).eval z=z^L*(A t).eval z⁻¹)
    {j:ℕ} (jp:0<j) (active:∃i,(j:ℤ)-1≤f i) {y:S→ℂ} {w:ℂ} (ly:Tendsto y l (𝓝 w)) (nw:w≠0)
    (reg:∀e:ℤ,0≤e → e≤j → RegularAt f b e w ∧ RegularAt f b e w⁻¹):
    Tendsto (fun t=>(q t)^(weight f j)*FusionWidePhysical.W L (q t) (A t) j (y t)) l
      (𝓝 (value L f b j w-value L f b j w⁻¹)) := by
  classical
  let v (i:ℕ):ℂ:=(if i=0 then -value L f b j w⁻¹ else 0)+(if i=j then value L f b j w else 0)
  have je:0≤(j:ℤ):=by positivity
  have negj:=negative (f:=f) (j:=(j:ℤ)) L nq rec ly nw (row g nq lim L je (ly.inv₀ nw) (reg j je le_rfl).2)
  have each (i:ℕ) (hi:i∈range (j+1)):
      Tendsto (fun t=>(q t)^(weight f j)*FusionWidePhysical.V L (q t) (A t) (2*(i:ℤ)-j) (y t)) l (𝓝 (v i)) := by
    have ij:i≤j:=Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases z:i=0
    · subst i
      simpa [v,jp.ne,jp.ne'] using negj
    by_cases eq:i=j
    · subst i
      simpa [v,jp.ne',show 2*(j:ℤ)-j=j by omega] using row g nq lim L je ly (reg j je le_rfl).1
    let e:=2*(i:ℤ)-j
    have el:e<(j:ℤ):=by dsimp [e];omega
    have er:(-e)<(j:ℤ):=by dsimp [e];omega
    rcases le_or_gt 0 e with ep|en
    · simpa [v,z,eq,e] using interior g nq lim L ep el active ly (reg _ ep el.le).1
    · have pos:0≤ -e:=by omega
      have vanish:=interior g nq lim L pos er active (ly.inv₀ nw) (reg _ pos er.le).2
      have inv:=negative (f:=f) (j:=(j:ℤ)) L nq rec ly nw vanish
      simpa [v,z,eq,e] using inv
  have right:∑i∈range (j+1),v i=value L f b j w-value L f b j w⁻¹:=by
    simp [v,sum_add_distrib,sub_eq_add_neg,add_comm]
  have all:=tendsto_finsetSum (range (j+1)) each
  simpa only [FusionWidePhysical.W,Finset.mul_sum,right] using all

end XXZ.FusionPhysicalFrozenRows
