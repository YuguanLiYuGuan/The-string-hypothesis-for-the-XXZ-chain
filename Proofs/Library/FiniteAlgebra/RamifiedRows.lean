import XXZ.PhaseThreeRamifiedCommon

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalRamifiedRows. Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Polynomial Filter Complex Finset Topology
namespace XXZ.FusionPhysicalRamifiedRows
open FusionPhysicalFrozenRows (Germ layer order)
open FusionPhysicalTerminalTelescope (Good nonzero_layer)
open FusionPhysicalFrozenRows (positive_pow)

variable {I S:Type*} [Fintype I] {l:Filter S} {u:S→ℂ} {A:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ}

def row (L:ℕ) (u:ℂ) (A:ℂ[X]) (D s:ℤ) (y:ℂ):ℂ:=
  FusionWidePhysical.basic L (u^D) A (u^s*y)

def weight (f:I→ℤ) (D s:ℤ):ℤ:=order f (s-D)+order f (s+D)

def value (f:I→ℤ) (b:I→ℂ) (D s:ℤ) (y:ℂ):ℂ:=(-2)/(layer f b (s-D) y*layer f b (s+D) y)

private theorem positive (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0) (lim:Tendsto u l (𝓝 0))
    (L:ℕ) (D:ℤ) {s:ℤ} (pos:0<s) {y:ℂ} (lo:layer f b (s-D) y≠0) (hi:layer f b (s+D) y≠0):
    Tendsto (fun t=>(u t)^(weight f D s)*row L (u t) (A t) D s y) l (𝓝 (value f b D s y)):=by
  have xy:Tendsto (fun t=>(u t)^s*y) l (𝓝 0):=by simpa using (positive_pow lim pos).mul_const y
  have lower:=FusionPhysicalFrozenRows.eval g nu lim (s-D) (tendsto_const_nhds (x:=y))
  have upper:=FusionPhysicalFrozenRows.eval g nu lim (s+D) (tendsto_const_nhds (x:=y))
  have top:=((xy.sub_const 1).pow (2*L+1)).const_mul (2:ℂ)
  have bot:=((xy.add_const 1).mul lower).mul upper
  have one:((-1):ℂ)^(2*L+1)= -1:=by rw [pow_add,pow_mul];norm_num
  have out:=top.div bot (by simpa using mul_ne_zero lo hi)
  simp only [zero_sub,one,zero_add,one_mul,show (2:ℂ)* -1= -2 by norm_num] at out
  apply out.congr'
  filter_upwards [nu] with t nt
  dsimp only [Pi.div_apply]
  simp only [row,FusionWidePhysical.basic,weight,zpow_add₀ nt (order f (s-D)) (order f (s+D)),
    zpow_add₀ nt s D,zpow_sub₀ nt s D]
  rw [show (u t^D)⁻¹*(u t^s*y)=u t^s/(u t^D)*y by ring,
    show u t^D*(u t^s*y)=u t^s*u t^D*y by ring]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem strict {D s h:ℤ} (lt:h<s) (active:∃i,s-D≤f i):weight f D h<weight f D s:=by
  obtain ⟨i,hi⟩:=active
  apply add_lt_add_of_lt_of_le
  · apply sum_lt_sum (fun k _=>min_le_min_right _ (by omega:h-D ≤ s-D))
    exact ⟨i,mem_univ _,by rw [min_eq_left (by omega:h-D≤f i),min_eq_left hi];omega⟩
  · apply sum_le_sum
    intro k _
    exact min_le_min_right _ (by omega)

private theorem smaller (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0) (lim:Tendsto u l (𝓝 0))
    (L:ℕ) (D:ℤ) {s h:ℤ} (ph:0<h) (lt:h<s) (act:∃i,s-D≤f i) {y:ℂ}
    (lo:layer f b (h-D) y≠0) (hi:layer f b (h+D) y≠0) :
    Tendsto (fun t=>(u t)^(weight f D s)*row L (u t) (A t) D h y) l (𝓝 0):=by
  have small:=positive_pow lim (sub_pos.mpr (strict lt act))
  have v:=positive g nu lim L D ph lo hi
  apply (show Tendsto _ _ (𝓝 (0:ℂ)) from by simpa using small.mul v).congr'
  filter_upwards [nu] with t nt
  rw [←mul_assoc,←zpow_add₀ nt,sub_add_cancel]

theorem flip (L:ℕ) {u y:ℂ} (n:u≠0) (ny:y≠0) (A:ℂ[X])
    (rec:∀z:ℂ,z≠0→A.eval z=z^L*A.eval z⁻¹) (D h:ℤ):row L u A D (-h) y= -row L u A D h y⁻¹:=by
  have v:=FusionWidePhysical.reflected L (zpow_ne_zero D n)
    (mul_ne_zero (zpow_ne_zero h n) (inv_ne_zero ny)) A rec
  simpa only [row,zpow_neg,mul_inv_rev,inv_inv,mul_comm y] using v

/-- In a row sum containing a unique largest absolute shift, only that
end survives. No ordering or separation of the leading coefficients is needed. -/
theorem dominant (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0) (lim:Tendsto u l (𝓝 0))
    (L:ℕ) (D:ℤ) (rec:∀ᶠ t in l,∀z:ℂ,z≠0→(A t).eval z=z^L*(A t).eval z⁻¹)
    (nz:∀i,b i≠0) (J:Finset ℤ) {s:ℤ} (pos:0<s) (mem:s∈J)
    (unique:∀h∈J,h≠s→h≠0 ∧ |h|<s) (active:∃i,s-D≤f i) {y:ℂ} (good:Good b y):
    Tendsto (fun t=>(u t)^(weight f D s)*∑h∈J,row L (u t) (A t) D h y) l (𝓝 (value f b D s y)):=by
  have reg (e:ℤ):layer f b e y≠0:=nonzero_layer nz good.1 good.2.2.1 e
  have inv (e:ℤ):layer f b e y⁻¹≠0:=nonzero_layer nz (inv_ne_zero good.1) good.2.2.2 e
  have terms (h:ℤ) (hm:h∈J):Tendsto (fun t=>(u t)^(weight f D s)*row L (u t) (A t) D h y) l
      (𝓝 (if h=s then value f b D s y else 0)):=by
    by_cases hs:h=s
    · subst h;simpa using positive g nu lim L D pos (reg _) (reg _)
    rw [if_neg hs]
    obtain ⟨nh,lt⟩:=unique h hm hs
    rcases lt_or_gt_of_ne nh with neg|plus
    · have v:=smaller g nu lim L D (neg_pos.mpr neg) (by simpa [abs_of_neg neg] using lt) active (inv _) (inv _)
      apply (show Tendsto _ _ (𝓝 (0:ℂ)) from by simpa using v.neg).congr'
      filter_upwards [nu,rec] with t nt rp
      have ref:=flip L nt good.1 (A t) rp D (-h)
      rw [neg_neg] at ref
      rw [ref,mul_neg]
    · exact smaller g nu lim L D plus (by simpa [abs_of_pos plus] using lt) active (reg _) (reg _)
  simpa only [Finset.mul_sum,Finset.sum_ite_eq',if_pos mem] using tendsto_finsetSum J terms

/-- Reflection of the actual polynomial forces a reflected valuation and
reciprocal leading coefficient, including for fractional valuations in q. -/
theorem opposite [NeBot l] (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0) (lim:Tendsto u l (𝓝 0))
    (L:ℕ) (rec:∀ᶠ t in l,∀z:ℂ,z≠0→(A t).eval z=z^L*(A t).eval z⁻¹)
    (nz:∀i,b i≠0) (i:I):∃k,f k= -f i ∧ b k=(b i)⁻¹:=by
  have inv:=(g.leading i).inv₀ (nz i)
  have v:=FusionPhysicalFrozenRows.eval g nu lim (-f i) inv
  have zero:∀ᶠ t in l,(A t).eval ((u t)^(-f i)*(g.roots t i)⁻¹)=0:=by
    filter_upwards [nu,rec,g.representation,(g.leading i).eventually_ne (nz i)] with t nt rp rep non
    let z:=(u t)^(f i)*g.roots t i
    have zn:z≠0:=mul_ne_zero (zpow_ne_zero _ nt) non
    have zr:(A t).eval z=0:=by
      rw [rep];apply Finset.prod_eq_zero (mem_univ i);simp [z]
    have dual:=rp z⁻¹ (inv_ne_zero zn)
    rw [inv_inv,zr,mul_zero] at dual
    simpa [z,zpow_neg,mul_comm] using dual
  have limitZero:layer f b (-f i) (b i)⁻¹=0:=by
    apply tendsto_nhds_unique v
    apply tendsto_const_nhds.congr'
    filter_upwards [zero] with t zt
    change 0=(A t).eval ((u t)^(-f i)*(g.roots t i)⁻¹)/(u t)^(order f (-f i))
    rw [zt,zero_div]
  obtain ⟨k,_,van⟩:=Finset.prod_eq_zero_iff.mp limitZero
  unfold FusionPhysicalFrozenRows.factor at van
  split_ifs at van with a d
  · exact False.elim (nz k (neg_eq_zero.mp van))
  · exact False.elim ((inv_ne_zero (nz i)) van)
  · exact ⟨k,by omega,(sub_eq_zero.mp van).symm⟩

end XXZ.FusionPhysicalRamifiedRows
