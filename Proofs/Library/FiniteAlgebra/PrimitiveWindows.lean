import Mathlib.Analysis.SpecialFunctions.Log.Basic
import XXZ.PhaseThreePrimitiveLimit
import Mathlib.Data.Nat.Factorial.Basic

/-! Adapted from the Lean 4.19 project file FusionPolynomialRootScales.
The physical specialization is supplied in PhaseThreePrimitiveRoots. -/

noncomputable section
open Polynomial Filter Finset Complex Topology
namespace XXZ.FusionPolynomialRootScales

private theorem comparable {S:Finset ℕ} (ns:S.Nonempty) {a:ℕ→ℂ}
    (nz:∀i∈S,a i≠0) (zero:∑i∈S,a i=0):
    ∃i∈S,∃j∈S,i<j ∧ ‖a i‖≤S.card*‖a j‖ ∧ ‖a j‖≤S.card*‖a i‖:=by
  obtain ⟨i,hi,top⟩:=S.exists_max_image (fun i=>‖a i‖) ns
  have rest:∑j∈S.erase i,a j= -(a i):=by
    have k:=sum_erase_add (s:=S) a hi
    rw [zero] at k;linear_combination k
  have other:(S.erase i).Nonempty:=by
    by_contra! emp
    rw [emp,sum_empty] at rest
    exact nz i hi (by linear_combination rest)
  obtain ⟨j,hj,second⟩:=(S.erase i).exists_max_image (fun j=>‖a j‖) other
  have ne:=ne_of_mem_erase hj
  have mem:=mem_of_mem_erase hj
  have maj:‖a i‖≤S.card*‖a j‖:=calc
    _ = ‖∑k∈S.erase i,a k‖:=by rw [rest,norm_neg]
    _ ≤ ∑k∈S.erase i,‖a k‖:=norm_sum_le _ _
    _ ≤ ∑_k∈S.erase i,‖a j‖:=sum_le_sum second
    _ ≤ _:=by simp only [sum_const,nsmul_eq_mul];gcongr;exact erase_subset ..
  have one:(1:ℝ)≤S.card:=by exact_mod_cast ns.card_pos
  have inv:‖a j‖≤S.card*‖a i‖:=(top j mem).trans (le_mul_of_one_le_left (norm_nonneg _) one)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨j,mem,i,hi,h,inv,maj⟩
  · exact ⟨i,hi,j,mem,h,maj,inv⟩

private def residual (P:ℂ[X]) : ℂ[X]:=if h:P≠0 then (P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 0).choose else 0
private theorem split {P:ℂ[X]} (hp:P≠0):P=X^(P.rootMultiplicity 0)*residual P ∧ (residual P).eval 0≠0:=by
  have r:=(P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0).choose_spec
  refine ⟨by simpa [residual,hp] using r.1,?_⟩
  intro zero
  apply r.2
  apply Polynomial.dvd_iff_isRoot.mpr
  simpa [residual,hp,Polynomial.IsRoot] using zero

/-- A fixed complex polynomial in two variables imposes finitely many
possible scales on all its nonzero roots as the first variable tends to
zero. A common ramified variable makes all scale exponents integers. -/
theorem windows (F:Polynomial (Polynomial ℂ)) (nf:F≠0):
    ∃D:ℕ,0<D ∧ ∃E:Finset ℤ,∃K:ℝ,0<K ∧ ∀ᶠ u:ℂ in 𝓝 0, u≠0 → ∀z:ℂ,z≠0 →
      (F.map (evalRingHom (u^D))).eval z=0 → ∃e∈E,K⁻¹≤‖z/u^e‖ ∧ ‖z/u^e‖≤K:=by
  classical
  let S:=F.support
  let D:ℕ:=F.natDegree.factorial
  have dp:0<D:=Nat.factorial_pos _
  let h (i:ℕ):ℕ:=(F.coeff i).rootMultiplicity 0
  let R (i:ℕ):ℂ[X]:=residual (F.coeff i)
  let f (i j:ℕ):ℤ:=((D/(j-i):ℕ):ℤ)*((h i:ℤ)-h j)
  let E:Finset ℤ:=(S.product S).image (fun a=>f a.1 a.2)
  let M:ℝ:=1+∑i∈S,|Real.log ‖(R i).eval 0‖|
  let B:=2*M+Real.log S.card
  have sp:S.Nonempty:=Polynomial.support_nonempty.mpr nf
  have posM:0<M:=by dsimp [M];positivity
  have cpos:(0:ℝ)<S.card:=by exact_mod_cast sp.card_pos
  have poslog:0≤Real.log S.card:=Real.log_nonneg (by exact_mod_cast sp.card_pos)
  have posB:0≤B:=by dsimp [B];linarith
  refine ⟨D,dp,E,Real.exp B,Real.exp_pos _,?_⟩
  have up:Tendsto (fun u:ℂ=>u^D) (𝓝 0) (𝓝 0):=by
    simpa only [id_eq,zero_pow dp.ne'] using (tendsto_id (x := 𝓝 (0:ℂ))).pow D
  have coeff {i:ℕ} (im:i∈S):F.coeff i=X^(h i)*R i ∧ (R i).eval 0≠0:=split (Polynomial.mem_support_iff.mp im)
  have bounded (i:ℕ) (im:i∈S):∀ᶠ u:ℂ in 𝓝 0,(R i).eval (u^D)≠0 ∧ |Real.log ‖(R i).eval (u^D)‖|≤M:=by
    have lim:=((R i).continuous.continuousAt (x:=(0:ℂ))).tendsto.comp up
    have nz:=(coeff im).2
    have cv:=((Real.continuousAt_log (norm_ne_zero_iff.mpr nz)).tendsto.comp lim.norm).abs
    have bd:|Real.log ‖(R i).eval 0‖|<M:=by
      have v:=single_le_sum (s:=S) (f:=fun i=>|Real.log ‖(R i).eval 0‖|) (fun k _=>abs_nonneg _) im
      dsimp [M];linarith
    exact (lim.eventually_ne nz).and ((cv.eventually_lt_const bd).mono (fun _ a=>a.le))
  filter_upwards [(eventually_all_finset S).mpr bounded] with u bu
  intro nu z nz root
  let a (i:ℕ):ℂ:=(F.coeff i).eval (u^D)*z^i
  have av (i:ℕ) (im:i∈S):a i=(u^D)^(h i)*(R i).eval (u^D)*z^i:=by
    dsimp [a];rw [(coeff im).1];simp
  have nuD:=pow_ne_zero D nu
  have na (i:ℕ) (im:i∈S):a i≠0:=by
    rw [av i im];exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ nuD) (bu i im).1) (pow_ne_zero _ nz)
  have loga (i:ℕ) (im:i∈S):Real.log ‖a i‖=(h i:ℝ)*D*Real.log ‖u‖+Real.log ‖(R i).eval (u^D)‖+i*Real.log ‖z‖:=by
    have pu:=norm_pos_iff.mpr nu
    have pz:=norm_pos_iff.mpr nz
    have pr:=norm_pos_iff.mpr (bu i im).1
    rw [av i im,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,Real.log_mul,Real.log_mul,Real.log_pow,Real.log_pow,Real.log_pow] <;> first | positivity | ring
  have zero:∑i∈S,a i=0:=by
    simpa only [eval_map,eval₂_eq_sum,Polynomial.sum,a,S,coe_evalRingHom] using root
  obtain ⟨i,hi,j,hj,ij,le,ge⟩:=comparable sp na zero
  have lj:=norm_pos_iff.mpr (na j hj)
  have li:=norm_pos_iff.mpr (na i hi)
  have lower:=Real.log_le_log li le
  have upper:=Real.log_le_log lj ge
  rw [Real.log_mul cpos.ne' lj.ne'] at lower
  rw [Real.log_mul cpos.ne' li.ne'] at upper
  let m:=j-i
  have mp : 0 < m := Nat.sub_pos_of_lt ij
  have dv:m∣D:=Nat.dvd_factorial mp ((Nat.sub_le _ _).trans (Polynomial.le_natDegree_of_mem_supp _ hj))
  have cancel:(m:ℝ)*(D/m:ℕ)=D:=by exact_mod_cast Nat.mul_div_cancel' dv
  have mj:(m:ℝ)+i=j:=by exact_mod_cast Nat.sub_add_cancel ij.le
  have fe:(m:ℝ)*(f i j:ℝ)=D*((h i:ℝ)-h j):=by
    simp only [f,Int.cast_mul,Int.cast_natCast,Int.cast_sub,←mul_assoc]
    rw [cancel]
  let x:=Real.log ‖z/u^(f i j)‖
  have xeq:x=Real.log ‖z‖-(f i j:ℝ)*Real.log ‖u‖:=by
    simp only [x,norm_div,norm_zpow,Real.log_div (norm_ne_zero_iff.mpr nz) (zpow_ne_zero _ (norm_ne_zero_iff.mpr nu)),Real.log_zpow]
  have eq:(m:ℝ)*x=Real.log ‖a j‖-Real.log ‖a i‖ -
      (Real.log ‖(R j).eval (u^D)‖-Real.log ‖(R i).eval (u^D)‖):=by
    rw [xeq,loga i hi,loga j hj,mul_sub,←mul_assoc,fe,←mj]
    ring
  have br: |(m:ℝ)*x|≤B:=by
    rw [eq,abs_le]
    have b1:=abs_le.mp (bu i hi).2
    have b2:=abs_le.mp (bu j hj).2
    dsimp [B];constructor <;> linarith
  have dist:|x|≤B:=by
    have one:(1:ℝ) ≤ m := by exact_mod_cast mp
    rw [abs_mul,abs_of_nonneg (by positivity:0≤(m:ℝ))] at br
    exact (le_mul_of_one_le_left (abs_nonneg _) one).trans br
  have nn:0<‖z/u^(f i j)‖:=norm_pos_iff.mpr (div_ne_zero nz (zpow_ne_zero _ nu))
  refine ⟨f i j,mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩,?_,?_⟩
  · rw [←Real.exp_neg,←Real.exp_log nn]
    exact Real.exp_le_exp.mpr (abs_le.mp dist).1
  · rw [←Real.exp_log nn]
    exact Real.exp_le_exp.mpr (abs_le.mp dist).2


end XXZ.FusionPolynomialRootScales
