import XXZ.PhaseFourDetShiftDirections

/-! Step 60 isotropic §4. On an exact solution the derivative of
the divisor is multiplied by the zero residual. In particular, the
original Jacobian composed with the differential of the input change
takes the new directions to the columns of the output change. -/
noncomputable section
open Polynomial Filter Matrix Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step37 Step37.FcWronskian Step61.Chart
variable {n m k : ℕ} {z : ℂ} {U V P R : ℂ → ℂ[X]} {u v p r : ℂ[X]}

theorem DPoly.pack (hu : DPoly U u) (hp : DPoly P p) (n : ℕ) :
    HasDerivAt (fun t => Isotropic.pack n (U t) (P t)) (Isotropic.pack n u p) 0 := by
  apply hasDerivAt_pi.mpr
  rintro (i|j)
  · exact hu i.val
  exact hp j.val

theorem DPoly.glue (hu : DPoly U u) (hv : DPoly V v) (n m : ℕ) :
    HasDerivAt (fun t => Isotropic.glue n m (U t) (V t)) (Isotropic.glue n m u v) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Isotropic.glue]
  split
  · exact hu _
  exact hv _

theorem DPoly.joined (hu : DPoly U u) (hv : DPoly V v) (hp : DPoly P p) (hr : DPoly R r)
    (n m : ℕ) :
    HasDerivAt (fun t => Isotropic.joined n m (U t) (V t) (P t) (R t))
      (Isotropic.joined n m u v p r) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Isotropic.joined,vector,Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl i => exact hasDerivAt_pi.mp (hu.glue hv n m) i
  | inr i => exact hasDerivAt_pi.mp (hp.glue hr n m) i

theorem pack_exact (x : Index n → ℂ) : pack n (Q n x) (T n x) = x := by
  funext i
  cases i with
  | inl i => exact input_low n 1 (x ∘ Sum.inl) i
  | inr i => exact input_low n 0 (x ∘ Sum.inr) i

theorem divisor_eq {U : ℂ[X]} (hu : U.IsMonicOfDegree m) (a : ℂ) :
    divisor m a U = Shift.norm (argSum a) (argProd a) U := by
  let v := pack m U 0
  have hv : Q m v = U := Q_pack hu _
  have ht : T m v = 0 := T_pack _ (by rw [degree_zero];exact WithBot.bot_lt_coe _)
  have h : divisor m a U = site m a v := by simp [v,pack,divisor]
  rw [h,Shift.site_eq,hv,ht]
  simp [Shift.diff]

theorem jacobian_direction {w : ℂ → Index n → ℂ} {w' : Index n → ℂ}
    {g : ℂ[X]} (hw : HasDerivAt w w' 0)
    (he : DPoly (fun t => site n (cosh z) (w t)) g) :
    J (cosh z) (w 0) *ᵥ vector n w' = fun i => g.coeff i.val := by
  have hd := (differentiable_mapCoeff n (cosh z) (w 0)).hasFDerivAt.comp_hasDerivAt (0:ℂ) hw
  rw [fderiv_mapCoeff] at hd
  rw [J,vector,reindex_mul]
  funext i
  have h := hasDerivAt_pi.mp hd (finSumFinEquiv.symm i)
  simp only [Function.comp_apply,mapCoeff,Equiv.apply_symm_apply] at h
  exact h.unique (he _)

theorem companion_bound {P : ℂ[X]} (hp : P.degree < m) (e : ℂ) (d : ℕ) :
    (companion P d e).natDegree ≤ m :=
  natDegree_le_of_degree_le (companion_small hp _ _).le

theorem input_variation (hm : m ≤ n)
    (hu : DPoly U u) (hv : DPoly V v) (hp : DPoly P p) (hr : DPoly R r)
    (hU : ∀ t, (U t).IsMonicOfDegree m) (hV : ∀ t, (V t).IsMonicOfDegree (n-m))
    (hP : ∀ t, (P t).degree < m) (hR : ∀ t, (R t).degree < n-m) (e : ℂ) :
    ∃ w' : Index n → ℂ,
      HasDerivAt (fun t => pack n ((U t).scaleRoots e * V t)
        (companion (P t) (2*n-m+1) e * V t + R t * (U t).scaleRoots e)) w' 0 ∧
      vector n w' =
        inputBasis hm ((U 0).scaleRoots e) (V 0) (companion (P 0) (2*n-m+1) e) (R 0) e *ᵥ
          joined n m u v p r := by
  have h₁ := hu.scale hU e
  have h₂ := hp.companion
    (fun y => (natDegree_le_of_degree_le (hP y).le).trans (by omega : m ≤ 2*n-m+1)) e
  have h₃ := (h₁.mul hv).pack ((h₂.mul hv).add (hr.mul h₁)) n
  refine ⟨_,h₃,?_⟩
  rw [input_action hm ((Rational.scaled_monic (hU 0) e).1.le) (hV 0).1.le
    (companion_bound (hP 0) _ _) (natDegree_le_of_degree_le (hR 0).le)
    (hu.monic hU) (hv.monic hV) (hp.small hP) (hr.small hR)]
  apply congrArg (vector n)
  exact congrArg₂ (pack n) (by ring) (by ring)

namespace Rational
open Step61.Auxiliary (first)
variable {w : Domain n m} {c : ℂ[X]}

def coordU (w : Domain n m) := first w.1
def coordV (w : Domain n m) := Q (n-m) w.2
def coordP (w : Domain n m) := Rational.p w.1 (coordV w)
def coordR (w : Domain n m) := T (n-m) w.2
def scaledU (z : ℂ) (w : Domain n m) := (coordU w).scaleRoots (z^2)
def scaledP (z : ℂ) (w : Domain n m) := companion (coordP w) (2*n-m+1) (z^2)

def original (z : ℂ) (w : Domain n m) :=
  pack n (scaledU z w * coordV w) (scaledP z w * coordV w + coordR w*scaledU z w)

def collect (w : Domain n m) := joined n m (coordU w) (coordV w) (coordP w) (coordR w)

theorem coordU_monic (w : Domain n m) : (coordU w).IsMonicOfDegree m := first_monic _
theorem coordV_monic (w : Domain n m) : (coordV w).IsMonicOfDegree (n-m) :=
  ⟨(Q_leading _ _).2,(Q_leading _ _).1⟩
theorem coordP_small (w : Domain n m) : (coordP w).degree < m := p_degree _ _
theorem coordR_small (w : Domain n m) : (coordR w).degree < n-m := T_degree_lt _ _

theorem original_eq (hm : m ≤ n) (z : ℂ) (w : Domain n m) :
    Q n (original z w) = scaledU z w * coordV w ∧
    T n (original z w) = scaledP z w * coordV w + coordR w*scaledU z w := by
  obtain ⟨v,hq,ht⟩ := decode hm (coordU_monic w) (coordP_small w) (coordV_monic w)
    (coordR_small w) (z^2)
  have he : original z w = v := by
    rw [original,scaledU,scaledP,←hq,←ht,pack_exact]
  rw [he]
  exact ⟨hq,ht⟩

def mult (z : ℂ) (w : Domain n m) :=
  Shift.norm (argSum (cosh z)) (argProd (cosh z)) (scaledU z w)

set_option maxHeartbeats 600000 in
theorem full_identity (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n)) (hz : z ≠ 0)
    (w : Domain n m) :
    site n (cosh z) (original z w) =
      c.scaleRoots (z^2) + mult z w * high z w.1 w.2 +
        companion (low c z w.1 w.2) (2*n) (z^2) := by
  rw [add_comm (_+_) (companion _ _ _),←sub_eq_iff_eq_add,←sub_sub]
  apply down_inj (e:=z^2) (pow_ne_zero 2 hz)
  rw [Shift.companion_comp _ (natDegree_le_of_degree_le (low_degree hm hc z w).le)]
  have h := original_eq hm z w
  exact Shift.scaled_residual (u:=coordU w) (p:=coordP w) (V:=coordV w) (R:=coordR w)
    (a:=aux w.1) (c:=c) (x:=original z w) hm (coordU_monic w).1
    (natDegree_le_of_degree_le (coordP_small w).le) hz (aux_monic _ hm).1 hc.1 h.1 h.2

end Rational
end XXZ.Step65.Det.Isotropic

end

/-! The derivative of the chart in the prescribed site directions.
At zero its image in u,V,p,R is injective. Away from zero the chain
rule gives the exact two-sided matrix equation. -/
noncomputable section
open Polynomial Filter Matrix Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Chart Step37.FcWronskian
variable {n m : ℕ} {c : ℂ[X]} {a z : ℂ}
    {w : Domain n m} {h : m ≤ n} {b : Vec n}

def change (h : m ≤ n) (z : ℂ) (w : Domain n m) : Square n :=
  inputBasis h (scaledU z w) (coordV w) (scaledP z w) (coordR w) (z^2)

def basis (z : ℂ) (w : Domain n m) : Square n :=
  outputBasis n m (mult z w) (z^2)

def D (c : ℂ[X]) (a z : ℂ) (w : Domain n m) :=
  Jac.partialMap (equations c a) (z,w)

theorem families {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f : E → Domain n m} (hf : AnalyticAt ℂ f x)
    (h0 : (coordV (f x)).eval 0 ≠ 0) :
    Family (fun t => coordU (f t)) x ∧ Family (fun t => coordV (f t)) x ∧
    Family (fun t => coordP (f t)) x ∧ Family (fun t => coordR (f t)) x := by
  have hx : AnalyticAt ℂ (fun t => (f t).1) x := analyticAt_fst.comp hf
  have hy : AnalyticAt ℂ (fun t => (f t).2) x := analyticAt_snd.comp hf
  obtain ⟨hv,hr⟩ := input_family hy
  exact ⟨first_family hx,hv,p_family hx hv h0,hr⟩

theorem collect_analytic (h0 : (coordV w).eval 0 ≠ 0) : AnalyticAt ℂ collect w := by
  obtain ⟨hu,hv,hp,hr⟩ := families (f:=id) (x:=w) analyticAt_id h0
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [collect,joined,vector,Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl i =>
    simp only [Sum.elim_inl,glue]
    split <;> [exact hu.coeff _;exact hv.coeff _]
  | inr i =>
    simp only [Sum.elim_inr,glue]
    split <;> [exact hp.coeff _;exact hr.coeff _]

theorem original_analytic (hm : m ≤ n) {f : ℂ → Domain n m} (hf : AnalyticAt ℂ f 0)
    (h0 : (coordV (f 0)).eval 0 ≠ 0) :
    AnalyticAt ℂ (fun z => original z (f z)) 0 := by
  obtain ⟨hu,hv,hp,hr⟩ := families hf h0
  have hU : Family (fun z => scaledU z (f z)) 0 :=
    Shift.family_scale (analyticAt_id.pow 2) hu (fun z => (coordU_monic _).1)
  have hP : Family (fun z => scaledP z (f z)) 0 := by
    refine ⟨⟨m,fun z => companion_bound (coordP_small _) _ _⟩,?_⟩
    intro i
    have hd (z) : (coordP (f z)).natDegree ≤ 2*n-m+1 := by
      have hn : (coordP (f z)).degree < m := coordP_small _
      exact (natDegree_le_of_degree_le hn.le).trans (by omega)
    simp only [scaledP,fun z => companion_coeff _ (hd z) (z^2) i]
    exact (hp.coeff i).mul ((analyticAt_id.pow 2).pow _)
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact (hU.mul hv).coeff i.val
  exact ((hP.mul hv).add (hr.mul hU)).coeff i.val

theorem mult_family {f : ℂ → Domain n m} (hf : AnalyticAt ℂ f 0)
    (z : ℂ) : Family (fun t => mult z (f t)) 0 := by
  have hu : Family (fun t => coordU (f t)) 0 := first_family (analyticAt_fst.comp hf)
  exact Shift.family_norm (Family.const _) (Family.const _)
    (Shift.family_scale analyticAt_const hu (fun t => (coordU_monic _).1))

theorem along_derivatives (hc : c.IsMonicOfDegree (2*n))
    (h0 : (coordV w).eval 0 ≠ 0)
    (ha : AnalyticAt ℂ (equations c a) (z,w))
    (v : Domain n m) (ht : D c a z w v = prescribe h b) :
    ∃ (f : ℂ → Domain n m) (du dv dp dr : ℂ[X]),
      AnalyticAt ℂ f 0 ∧ f 0 = w ∧
      DPoly (fun t => coordU (f t)) du ∧ DPoly (fun t => coordV (f t)) dv ∧
      DPoly (fun t => coordP (f t)) dp ∧ DPoly (fun t => coordR (f t)) dr ∧
      fderiv ℂ collect w v = joined n m du dv dp dr ∧
      DPoly (fun t => low c z (f t).1 (f t).2) (rem h b) ∧
      DPoly (fun t => high z (f t).1 (f t).2) (quo h b) := by
  let f (t : ℂ) := w+t • v
  have hf : AnalyticAt ℂ f 0 := by unfold f;fun_prop
  have he : f 0 = w := by simp [f]
  have hf' : HasDerivAt f v 0 := affine_line w v
  obtain ⟨hu,hv,hp,hr⟩ := families hf (by rw [he];exact h0)
  obtain ⟨du,hU⟩ := differential hu
  obtain ⟨dv,hV⟩ := differential hv
  obtain ⟨dp,hP⟩ := differential hp
  obtain ⟨dr,hR⟩ := differential hr
  have hd : HasDerivAt (fun t => equations c a (z,f t)) (prescribe h b) 0 := by
    rw [←ht]
    exact (Jac.partial_has ha).comp_hasDerivAt_of_eq _ hf' he.symm
  exact ⟨f,du,dv,dp,dr,hf,he,hU,hV,hP,hR,
    ((collect_analytic h0).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hf' he.symm).unique
      (hU.joined hV hP hR n m),low_deriv hc hd,high_deriv hd⟩

theorem center_kernel (hc : c.IsMonicOfDegree (2*n))
    (h0 : (coordV w).eval 0 ≠ 0)
    (v : Domain n m) (ht : D c a 0 w v = prescribe h b)
    (hv : fderiv ℂ collect w v = 0) : b = 0 := by
  obtain ⟨f,du,dv,dp,dr,hf,_,hU,hV,hP,hR,he,hL,hH⟩ :=
    along_derivatives hc h0 (equations_analytic h h0 c a) v ht
  obtain ⟨rfl,rfl,rfl,rfl⟩ := joined_zero h
    (hU.monic (fun t => coordU_monic _)) (hV.monic (fun t => coordV_monic _))
    (hP.small (fun t => coordP_small _)) (hR.small (fun t => coordR_small _)) (he.symm.trans hv)
  exact variation_zero hf hU hV hP hR hL hH

set_option maxHeartbeats 600000 in
theorem response (hc : c.IsMonicOfDegree (2*n))
    (h0 : (coordV w).eval 0 ≠ 0) (hz : z ≠ 0)
    (ha : AnalyticAt ℂ (equations c a) (z,w))
    (hx : equations c a (z,w) = 0)
    (v : Domain n m) (ht : D c a z w v = prescribe h b) :
    J (cosh z) (original z w) *ᵥ (change h z w *ᵥ fderiv ℂ collect w v) =
      basis z w *ᵥ b := by
  obtain ⟨f,du,dv,dp,dr,hf,he,hU,hV,hP,hR,hd,hL,hH⟩ :=
    along_derivatives hc h0 ha v ht
  obtain ⟨w',hw',he'⟩ := input_variation h hU hV hP hR (fun t => coordU_monic _)
    (fun t => coordV_monic _) (fun t => coordP_small _) (fun t => coordR_small _) (z^2)
  obtain ⟨g,hg⟩ := differential (mult_family hf z)
  have hfull := ((DPoly.const (c.scaleRoots (z^2))).add (hg.mul hH)).add
    (hL.companion (fun t => natDegree_le_of_degree_le (low_degree h hc z (f t)).le) (z^2))
  simp only [he,high_zero h hx,mul_zero,zero_add] at hfull
  have hsite : DPoly (fun t => site n (cosh z) (original z (f t)))
      (mult z w * quo h b + companion (rem h b) (2*n) (z^2)) :=
    hfull.congr fun t => (full_identity h hc hz (f t)).symm
  have hJ := jacobian_direction (w:=fun t => original z (f t)) hw' hsite
  rw [he] at hJ he'
  rw [hd,change,scaledU,scaledP,←he',hJ]
  funext i
  conv_rhs => rw [←assemble h b]
  rw [basis,output_action h _ _ (remainder_small h b) (quotient_small h b),add_comm]

end XXZ.Step65.Det.Isotropic.Rational
