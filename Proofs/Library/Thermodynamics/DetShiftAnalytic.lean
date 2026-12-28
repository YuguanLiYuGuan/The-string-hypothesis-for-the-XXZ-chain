import XXZ.PhaseFourDetShiftEquation

/-! Analyticity of the two residuals in step 60 isotropic §2.
We use the coefficientwise polynomial families from Step 61. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Det.Isotropic.Shift
open Step61.Chart Step37.FcWronskian
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {s t U V P Q : E → ℂ[X]} {a : E → ℂ}

def Both (s t U : E → ℂ[X]) (x : E) :=
  Family (fun y => (atRoot (s y) (t y) (U y)).re) x ∧
  Family (fun y => (atRoot (s y) (t y) (U y)).im) x

theorem family_C (ha : AnalyticAt ℂ a x) : Family (fun y => C (a y)) x := by
  simpa only [mul_one] using Family.constMul ha (Family.const 1)

theorem Both.C (ha : AnalyticAt ℂ a x) : Both s t (fun y => Polynomial.C (a y)) x := by
  simp only [Both,atRoot_C]
  exact ⟨family_C ha,Family.const 0⟩

theorem Both.add (hu : Both s t U x) (hv : Both s t V x) :
    Both s t (fun y => U y + V y) x := by
  simp only [Both,map_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  exact ⟨hu.1.add hv.1,hu.2.add hv.2⟩

theorem Both.mul (hs : Family s x) (ht : Family t x) (hu : Both s t U x) (hv : Both s t V x) :
    Both s t (fun y => U y * V y) x := by
  simp only [Both,map_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,neg_mul,
    ←sub_eq_add_neg]
  exact ⟨(hu.1.mul hv.1).sub ((ht.mul hu.2).mul hv.2),
    ((hu.1.mul hv.2).add (hu.2.mul hv.1)).add ((hs.mul hu.2).mul hv.2)⟩

theorem Both.pow_X (hs : Family s x) (ht : Family t x) (n : ℕ) :
    Both s t (fun _ => X^n) x := by
  induction n with
  | zero =>
    simpa only [pow_zero,C_1] using Both.C (s:=s) (t:=t)
      (show AnalyticAt ℂ (fun _ => (1:ℂ)) x from analyticAt_const)
  | succ n ih =>
    have hx : Both s t (fun _ => X) x := by
      simp only [Both,atRoot_X]
      exact ⟨Family.const _,Family.const _⟩
    simpa only [pow_succ] using ih.mul hs ht hx

theorem both (hs : Family s x) (ht : Family t x) (hu : Family U x) : Both s t U x := by
  obtain ⟨N,hN⟩ := hu.bounded
  have he : U = fun y => ∑ i ∈ range (N+1), C ((U y).coeff i)*X^i :=
    funext fun y => (U y).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hN y))
  rw [he]
  suffices ∀ S : Finset ℕ, Both s t (fun y => ∑ i ∈ S, C ((U y).coeff i)*X^i) x from
    this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,C_0] using Both.C (s:=s) (t:=t)
      (show AnalyticAt ℂ (fun _ => (0:ℂ)) x from analyticAt_const)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact ((Both.C (hu.coeff i)).mul hs ht (Both.pow_X hs ht i)).add ih

theorem family_norm (hs : Family s x) (ht : Family t x) (hu : Family U x) :
    Family (fun y => norm (s y) (t y) (U y)) x := by
  have h := both hs ht hu
  simp only [norm,sq]
  exact ((ht.mul (h.2.mul h.2)).add ((hs.mul h.2).mul h.1)).add (h.1.mul h.1)

theorem family_diff (hs : Family s x) (ht : Family t x) (hp : Family P x) (hu : Family U x) :
    Family (fun y => diff (s y) (t y) (P y) (U y)) x := by
  have h := both hs ht hp
  have g := both hs ht hu
  exact (h.2.mul g.1).sub (h.1.mul g.2)

theorem family_down (ha : AnalyticAt ℂ a x) :
    Family (fun y => down (a y)) x :=
  Family.constMul ha (Family.const X)

theorem family_A (ha : AnalyticAt ℂ a x) (hV : Family V x) (hR : Family P x) :
    Family (fun y => A (a y) (V y) (P y)) x := by
  have hs : Family (fun y => argSum (cosh (a y))) x :=
    (Family.constMul (by fun_prop : AnalyticAt ℂ (fun y => 2*cosh (a y)) x)
      (Family.const _)).add (family_C (by fun_prop : AnalyticAt ℂ (fun y => cosh (a y)-1) x))
  have ht : Family (fun y => argProd (cosh (a y))) x := by
    have h := (Family.const X).sub
      (family_C (by fun_prop : AnalyticAt ℂ (fun y => (cosh (a y)-1)/2) x))
    simpa only [argProd,sq] using h.mul h
  exact (family_norm hs ht hV).add ((Family.const _).mul (family_diff hs ht hR hV))

theorem family_lower (ha : AnalyticAt ℂ a x) (h0 : a x = 0)
    (hu : Family U x) (hp : Family P x) (hv : Family V x) (hq : Family Q x) (c : ℂ[X]) :
    Family (fun y => lower (a y) (U y) (P y) (V y) (Q y) c) x := by
  have hoff : AnalyticAt ℂ (fun y => offset (a y)) x :=
    analytic_offset.comp_of_eq ha h0
  have hs : Family (fun y => scaledSum (a y)) x :=
    (Family.constMul (by fun_prop : AnalyticAt ℂ (fun y => 2*cosh (a y)) x)
      (Family.const _)).add (family_C (analyticAt_const.mul hoff))
  have ht : Family (fun y => scaledProd (a y)) x := by
    have h := (Family.const X).sub (family_C hoff)
    simpa only [scaledProd,sq] using h.mul h
  have hd := family_down (ha.pow 2)
  exact (((family_norm hs ht hu).mul hq).add
    ((((Family.const 1).add hd).mul (family_norm hs ht (hv.comp hd))).mul
      (family_diff hs ht hp hu))).sub (Family.const c)

theorem family_scale {k : ℕ} (ha : AnalyticAt ℂ a x) (hu : Family U x)
    (hd : ∀ y, (U y).natDegree = k) :
    Family (fun y => (U y).scaleRoots (a y)) x := by
  refine ⟨⟨k,fun y => by rw [natDegree_scaleRoots,hd]⟩,?_⟩
  intro i
  simp only [coeff_scaleRoots,hd]
  exact (hu.coeff i).mul (ha.pow _)

theorem family_upper {k : ℕ} (ha : AnalyticAt ℂ a x)
    (hv : Family V x) (hp : Family P x) (hq : Family Q x)
    (hd : ∀ y, (Q y).natDegree = k) :
    Family (fun y => upper (a y) (V y) (P y) (Q y)) x :=
  (family_A ha hv hp).sub (family_scale (ha.pow 2) hq hd)

end XXZ.Step65.Det.Isotropic.Shift
