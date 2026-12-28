import XXZ.PhaseThreeRamifiedFractions
import XXZ.PhaseThreeRamifiedAnnulus

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalRamifiedEndpoints. Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Complex Polynomial Filter Finset Set Topology
namespace XXZ.FusionPhysicalRamifiedEndpoints
open FusionPhysicalFrozenRows (Germ order layer)
open FusionPhysicalAnnulus (idx edge shiftP Ordinary)
open FusionPhysicalRamifiedFractions (layerPolynomial)
open FusionPhysicalTerminalTelescope (Good)
open FusionPhysicalMarkedContinuation (Equations)
open FusionPhysicalFrozenRows (positive_pow)
open FusionPhysicalFrozenFusionDegree (shift bare)

variable {I T:Type*} [Fintype I] {l:Filter T} [NeBot l] {u:T→ℂ} {A Q:T→ℂ[X]} {f:I→ℤ} {b:I→ℂ}

private def exponent (c D:ℤ) (j:ℕ) (i:Fin (j+1)):=c+D*idx j i
private def endExp (c D:ℤ) (j:ℕ) (v:Bool):ℤ:=if v then c+D*edge j else c-D*edge j
private def linD (u:ℂ) (e:ℤ):ℂ[X]:=if e<0 then X+C (u^(-e)) else C (u^e)*X+1
private def linN (u:ℂ) (e:ℤ):ℂ[X]:=if e<0 then 2*(X-C (u^(-e))) else 2*(C (u^e)*X-1)
private def linB (e:ℤ):ℂ[X]:=if e<0 then X else 1

private theorem lin (x:ℂ) (nx:x≠0) (e:ℤ) (y:ℂ):
    (linN x e).eval y/(linD x e).eval y=2*(x^e*y-1)/(x^e*y+1):=by
  by_cases neg:e<0
  · simp only [linD,linN,if_pos neg,eval_mul,eval_ofNat,eval_add,eval_C,eval_X,eval_sub,zpow_neg]
    let v:=x^e
    have nv:v≠0:=zpow_ne_zero _ nx
    change 2*(y-v⁻¹)/(y+v⁻¹)=2*(v*y-1)/(v*y+1)
    rw [show v*y-1=v*(y-v⁻¹) by field_simp,show v*y+1=v*(y+v⁻¹) by field_simp]
    rw [←mul_assoc,mul_comm (2:ℂ) v,mul_assoc,mul_div_mul_left _ _ nv]
  · simp [linN,linD,neg]

private theorem lin_limit (lim:Tendsto u l (𝓝 0)) {e:ℤ} (ne:e≠0) (y:ℂ):
    Tendsto (fun t=>(linD (u t) e).eval y) l (𝓝 ((linB e).eval y)):=by
  rcases lt_or_gt_of_ne ne with neg|pos
  · simpa [linD,linB,neg] using (tendsto_const_nhds (x:=y)).add (positive_pow lim (by omega : 0< -e))
  · simpa [linD,linB,not_lt.mpr pos.le] using ((positive_pow lim pos).mul_const y).add_const 1

private def dil (f:I→ℤ) (e:ℤ) (u:ℂ) (A:ℂ[X]):=C ((u^(order f e))⁻¹)*shiftP u e A
private def denominator (u:ℂ) (A:ℂ[X]) (f:I→ℤ) (c D:ℤ) (j:ℕ):Fin (j+1) ⊕ Bool→ℂ[X]
  | .inl i=>linD u (exponent c D j i)
  | .inr v=>dil f (endExp c D j v) u A
private def numerator (u:ℂ) (Q:ℂ[X]) (f:I→ℤ) (c D:ℤ) (j:ℕ):Fin (j+1) ⊕ Bool→ℂ[X]
  | .inl i=>linN u (exponent c D j i)
  | .inr v=>if v then -(dil f (endExp c D j v) u Q) else dil f (endExp c D j v) u Q
private def frozen (f:I→ℤ) (b:I→ℂ) (c D:ℤ) (j:ℕ):Fin (j+1) ⊕ Bool→ℂ[X]
  | .inl i=>linB (exponent c D j i)
  | .inr v=>layerPolynomial f b (endExp c D j v)

private theorem arg {x:ℂ} (nx:x≠0) (c D e:ℤ) (y:ℂ):
    (x^D)^e*(x^c*y)=x^(c+D*e)*y:=by
  rw [←zpow_mul,←mul_assoc,←zpow_add₀ nx,add_comm]

private theorem ratio (x:ℂ) (nx:x≠0) (A Q:ℂ[X]) (f:I→ℤ) (c D:ℤ) (j:ℕ) (v:Bool) (y:ℂ):
    (numerator x Q f c D j (.inr v)).eval y/(denominator x A f c D j (.inr v)).eval y=
      (if v then -(Q.eval (x^(endExp c D j v)*y)/A.eval (x^(endExp c D j v)*y))
       else Q.eval (x^(endExp c D j v)*y)/A.eval (x^(endExp c D j v)*y)):=by
  cases v <;> simp [numerator,denominator,dil,shiftP,neg_div,mul_div_mul_left,inv_ne_zero (zpow_ne_zero _ nx)]

private theorem actual {x y:ℂ} {c D:ℤ} {j L:ℕ} {A Q:ℂ[X]} (nx:x≠0) (wr:Equations L (x^D) A Q)
    (reg:Ordinary (x^D) A j (x^c*y)) (f:I→ℤ):
    FusionWidePhysical.W L (x^D) A j (x^c*y)=
      ∑k,(numerator x Q f c D j k).eval y/(denominator x A f c D j k).eval y:=by
  classical
  rw [FusionPhysicalAnnulus.telescope (zpow_ne_zero _ nx) wr.wronskian _ _ reg,Fintype.sum_sum_type]
  simp only [Fintype.sum_bool,ratio]
  have bs:(∑i:Fin (j+1),(numerator x Q f c D j (.inl i)).eval y/(denominator x A f c D j (.inl i)).eval y)=∑i∈range (j+1),2*(x^(c+D*idx j i)*y-1)/(x^(c+D*idx j i)*y+1):=by
    simp only [numerator,denominator,lin x nx,exponent]
    exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>2*(x^(c+D*idx j i)*y-1)/(x^(c+D*idx j i)*y+1)) _
  rw [bs]
  rw [ratio x nx A Q f c D j true y,ratio x nx A Q f c D j false y]
  simp only [FusionPhysicalAnnulus.rat,FusionPhysicalAnnulus.bare,arg nx,endExp,Bool.false_eq_true,if_false,if_true,mul_neg,←sub_eq_add_neg]
  ring

private theorem ordinary (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0) (lim:Tendsto u l (𝓝 0)) (nz:∀i,b i≠0)
    (c D:ℤ) (j:ℕ) {y:ℂ} (ok:Good b y):
    ∀ᶠ t in l, Ordinary ((u t)^D) (A t) j ((u t)^c*y):=by
  have av (e:ℤ):∀ᶠ t in l,(A t).eval ((u t)^e*y)≠0:=by
    have lv:=FusionPhysicalFrozenRows.eval g nu lim e (tendsto_const_nhds (x:=y))
    filter_upwards [lv.eventually_ne (FusionPhysicalTerminalTelescope.nonzero_layer nz ok.1 ok.2.2.1 e)] with t h
    intro bad;apply h;simp [bad]
  have nm:y≠ -1:=by simpa [ne_eq,add_eq_zero_iff_eq_neg] using ok.2.1
  have bd:∀ᶠ t in l,∀i∈range (j+1),(u t)^(c+D*idx j i)*y+1≠0:=
    (eventually_all_finset _).mpr (fun i _=>bare ok.1 nm nu lim _)
  have ad:∀ᶠ t in l,∀i∈range (j+2),(A t).eval ((u t)^(c+D*(idx j i-1))*y)≠0:=
    (eventually_all_finset _).mpr (fun i _=>av _)
  filter_upwards [nu,bd,ad] with t ht hb ha
  simpa only [Ordinary,arg ht] using And.intro hb ha

theorem no_pole {L j:ℕ} {c D s k:ℤ} (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0)
    (lim:Tendsto u l (𝓝 0)) (nz:∀i,b i≠0) (eqs:∀ᶠ t in l,Equations L ((u t)^D) (A t) (Q t))
    (hd:0<D) (nb:∀i∈range (j+1),c+D*idx j i≠0)
    (left:∀i,f i≠c-D*edge j) (right:∀i,f i≠c+D*edge j) (hit:∃i,f i=s-D)
    (dom:∀y,Good b y→Tendsto (fun t=>(u t)^k*FusionWidePhysical.W L ((u t)^D) (A t) j ((u t)^c*y))
      l (𝓝 ((-2)/(layer f b (s-D) y*layer f b (s+D) y)))):False:=by
  classical
  let G:=layerPolynomial f b (s-D)*layerPolynomial f b (s+D)
  let B:=frozen f b c D j
  have safe {y:ℂ} (ny:y≠0) (a:Fin (j+1) ⊕ Bool):(B a).eval y≠0:=by
    obtain i|v:=a
    · change (linB _).eval y≠0
      unfold linB;split <;> simp_all
    · cases v
      · exact FusionPhysicalRamifiedFractions.no_root nz left ny
      · exact FusionPhysicalRamifiedFractions.no_root nz right ny
  have denominator_limit (y:ℂ) (a:Fin (j+1) ⊕ Bool):
      Tendsto (fun t=>(denominator (u t) (A t) f c D j a).eval y) l (𝓝 ((B a).eval y)):=by
    cases a with
    | inl i=>exact lin_limit lim (nb i (mem_range.mpr i.isLt)) y
    | inr v=>
      simpa only [B,frozen,denominator,dil,eval_mul,eval_C,shiftP,eval_comp,eval_X,
        FusionPhysicalRamifiedFractions.layer_eval,div_eq_inv_mul] using
          FusionPhysicalFrozenRows.eval g nu lim (endExp c D j v) (tendsto_const_nhds (x:=y))
  have small:∀ᶠ t in l,‖(u t)^D‖<1:=(positive_pow lim hd).norm.eventually_lt_const (by norm_num)
  have deg:∀ᶠ t in l,∀a:Fin (j+1) ⊕ Bool,(numerator (u t) (Q t) f c D j a).natDegree≤L+1 ∧
      (denominator (u t) (A t) f c D j a).natDegree≤L+1:=by
    filter_upwards [eqs,small,nu] with t wr sm nt a
    have pd:=wr.bound
    have dildeg (C:ℂ[X]) (e:ℤ):(dil f e (u t) C).natDegree≤C.natDegree:=
      (natDegree_C_mul_le _ _).trans (shift _ _ _)
    cases a with
    | inl i=>
      simp only [numerator,denominator,linN,linD]
      split <;> constructor <;> apply le_trans (b:=1) <;> first | compute_degree! | omega
    | inr v=>
      cases v <;> simp only [numerator,denominator,Bool.false_eq_true,if_false,if_true,natDegree_neg] <;>
        exact ⟨(dildeg _ _).trans (by omega),(dildeg _ _).trans (by have := wr.degree;omega)⟩
  have og (y:ℂ) (hy:Good b y):G.eval y≠0:=by
    simp only [G,eval_mul,FusionPhysicalRamifiedFractions.layer_eval]
    exact mul_ne_zero (FusionPhysicalTerminalTelescope.nonzero_layer nz hy.1 hy.2.2.1 _)
      (FusionPhysicalTerminalTelescope.nonzero_layer nz hy.1 hy.2.2.1 _)
  obtain ⟨H,id⟩:=FusionPhysicalRamifiedFractions.compare (S:={y|Good b y}) (FusionPhysicalTerminalTelescope.infinite_good b)
    (F:=C (-2)) (G:=G) (B:=B) (scale:=fun t=>(u t)^k) deg
    (fun y _ a=>denominator_limit y a) (fun y good a=>safe good.1 a) og (by
      intro y hy
      have v:=dom y hy
      simp only [G,eval_C,eval_mul,FusionPhysicalRamifiedFractions.layer_eval]
      apply v.congr'
      filter_upwards [nu,eqs,ordinary g nu lim nz c D j hy] with t nt wr reg
      rw [actual nt wr reg f])
  obtain ⟨i,hi⟩:=hit
  have atb:=congrArg (fun P:ℂ[X]=>P.eval (b i)) id
  have zero:(layerPolynomial f b (s-D)).eval (b i)=0:=hi ▸ FusionPhysicalRamifiedFractions.occupied (f:=f) (b:=b) i
  simp only [G,eval_mul,zero,zero_mul,mul_zero,eval_C,eval_prod] at atb
  exact (mul_ne_zero (by norm_num : (-2:ℂ)≠0) (prod_ne_zero_iff.mpr (fun a _=>safe (nz i) a))) atb.symm

end XXZ.FusionPhysicalRamifiedEndpoints
