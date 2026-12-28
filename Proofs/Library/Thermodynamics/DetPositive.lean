import XXZ.PhaseFourDetFactorization
import XXZ.PhaseFourDetIsotropic
import XXZ.PhaseThreeAngleEndpoint

/-! Step 65 §2, return from η to X at the isotropic point.
The parameter X-2 has a zero of order two in η. Both determinant
orders below are therefore doubled before comparison. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step33 Step37 Step37.FcWronskian Step61.Site

theorem sinh_order : meromorphicOrderAt sinh 0 = 1 := by
  have ha : AnalyticAt ℂ sinh 0 := analyticAt_sinh
  rw [ha.meromorphicOrderAt_eq,ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero sinh_zero
    (by rw [(hasDerivAt_sinh 0).deriv,cosh_zero];exact one_ne_zero)]
  rfl

theorem variable_order :
    meromorphicOrderAt (fun z => 2*cosh z-2) 0 = ((2:ℤ):WithTop ℤ) := by
  let f (z : ℂ) := 2*sinh (z/2)
  have he : (fun z => 2*cosh z-2) = f^2 := by
    funext z
    rw [Pi.pow_apply]
    unfold f
    have h := cosh_two_mul (z/2)
    rw [show 2*(z/2)=z by ring] at h
    linear_combination 2*h + 2*cosh_sq_sub_sinh_sq (z/2)
  have ha : AnalyticAt ℂ f 0 := by unfold f;fun_prop
  have hd : deriv f 0 ≠ 0 := by
    have h := (((hasDerivAt_id' (0:ℂ)).div_const 2).csinh).const_mul (2:ℂ)
    erw [h.deriv]
    norm_num
  rw [he,meromorphicOrderAt_pow ha.meromorphicAt,ha.meromorphicOrderAt_eq,
    ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [f]) hd]
  norm_num

theorem value_order_zero (n : ℕ) :
    meromorphicOrderAt (value n) 0 =
      (((2*(poly n).rootMultiplicity 2:ℕ):ℤ):WithTop ℤ) := by
  obtain ⟨P,hP,hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (poly n)
    (poly_nonzero n) 2
  let f (z : ℂ) := 2*cosh z-2
  let g (z : ℂ) := P.eval (2*cosh z)
  have h : value n = f^((poly n).rootMultiplicity 2) * g := by
    funext z
    rw [value_eq]
    conv_lhs => rw [hP]
    simp [f,g]
  have hf : AnalyticAt ℂ f 0 := by unfold f;fun_prop
  have hg : AnalyticAt ℂ g 0 :=
    (eval_analytic P _).comp (show AnalyticAt ℂ (fun z => 2*cosh z) 0 by fun_prop)
  have hn : meromorphicOrderAt g 0 = 0 := by
    rw [←WithTop.coe_zero,meromorphicOrderAt_eq_int_iff hg.meromorphicAt]
    exact ⟨g,hg,fun e => hnd (dvd_iff_isRoot.mpr (by simpa [IsRoot,g] using e)),by simp⟩
  rw [h,meromorphicOrderAt_mul (hf.meromorphicAt.pow _) hg.meromorphicAt,
    meromorphicOrderAt_pow hf.meromorphicAt,hn,add_zero,variable_order]
  norm_cast
  ring

theorem factor_order_zero (n : ℕ) : meromorphicOrderAt (factor n) 0 =
    (((2*(2*n*Fintype.card (Word n)):ℕ):ℤ):WithTop ℤ) := by
  have h : factor n = sinh ^ (2*(2*n*Fintype.card (Word n))) := by
    funext z
    rw [factor,Ray.cosh_nu,Pi.pow_apply,pow_mul (sinh z) 2]
  rw [h,meromorphicOrderAt_pow analyticAt_sinh.meromorphicAt,sinh_order,mul_one]
  norm_cast

variable {n : ℕ} {k : Word n → ℕ} {H : ℂ → FcMat n} {w : Word n → ℂ → Index n → ℂ}
    {u p V R : Word n → ℂ → ℂ[X]}

theorem order_sum_zero (hh : ∀ᶠ z in 𝓝 (0:ℂ), IsUnit (H z).det)
    (hw : ∀ i, Coordinates 0 (fun z j => H z j i) (w i))
    (hb : ∀ i, Branch n (k i) (w i) (u i) (p i) (V i) (R i))
    (hj : ∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) 0 =
      (((2*(k i*(2*n-k i-1)):ℕ):ℤ):WithTop ℤ)) :
    (poly n).rootMultiplicity 2 = ∑ i, (2*n-2*k i) := by
  let b (z : ℂ) := ∏ i, (B (w i z)).det
  let j (z : ℂ) := ∏ i, (J (cosh z) (w i z)).det
  have mb : MeromorphicAt b 0 := .fun_prod (fun i _ => (related_B (hw i)).1)
  have mj : MeromorphicAt j 0 := .fun_prod (fun i _ => (related_J (hw i)).1)
  have e : value n * b =ᶠ[𝓝[≠] (0:ℂ)] factor n * j := punctured hh hw
  have h := meromorphicOrderAt_congr e
  rw [meromorphicOrderAt_mul (value_analytic _ _).meromorphicAt mb,
      meromorphicOrderAt_mul (factor_analytic _ _).meromorphicAt mj,
      value_order_zero,factor_order_zero] at h
  unfold b j at h
  rw [meromorphicOrderAt_fun_prod (fun i _ => (related_B (hw i)).1),
      meromorphicOrderAt_fun_prod (fun i _ => (related_J (hw i)).1)] at h
  simp_rw [fun i => (hb i).order,hj] at h
  have cs (a : Word n → ℕ) :
      (∑ i, ((a i : ℤ) : WithTop ℤ)) = (((∑ i, a i : ℕ) : ℤ) : WithTop ℤ) := by
    rw [Nat.cast_sum]
    exact (map_sum (WithTop.addHom : ℤ →+ WithTop ℤ) (fun i => (a i:ℤ)) univ).symm
  rw [cs,cs,←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_inj,←Nat.cast_add,←Nat.cast_add,
    Int.ofNat_inj] at h
  have e₀ (i : Word n) : 2*(2*n-2*k i) + 2*(k i*(2*n-k i+1)) =
      2*(2*n) + 2*(k i*(2*n-k i-1)) := by
    have hk := (hb i).range
    by_cases hn : n = 0
    · have hh : k i = 0 := by omega
      simp [hn,hh]
    have he : 2*n-k i+1 = (2*n-k i-1)+2 := by omega
    rw [he,Nat.mul_add]
    omega
  have hh' : (∑ i, (2*(2*n-2*k i) + 2*(k i*(2*n-k i+1)))) =
      ∑ i, (2*(2*n) + 2*(k i*(2*n-k i-1))) := sum_congr rfl (fun i _ => e₀ i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,smul_eq_mul,
    mul_comm (Fintype.card (Word n)),mul_assoc 2] at hh'
  omega

theorem order_by_count (hk : ∀ i, k i ≤ n)
    (hc : ∀ j, j ≤ n → (univ.filter (fun i => k i = j)).card = Angle.dimension n j) :
    (∑ i, (2*n-2*k i)) = Angle.endOrder n := by
  have h : ∀ i ∈ univ, k i ∈ range (n+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hk i))
  rw [←sum_fiberwise_of_maps_to' h (fun j => 2*n-2*j),sum_range_succ,←Angle.order_sum]
  simp only [sum_const,smul_eq_mul,Nat.sub_self,mul_zero,add_zero]
  exact sum_congr rfl fun j hj => by rw [hc j (mem_range.mp hj).le]

end XXZ.Step65.Det.Isotropic

end

/-! All inputs left in (5) concern the same physical columns as the
local equations, or the comparison away from the exceptional nodes.
The orders at both endpoints and at every interior node are derived. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Arithmetic

def AtPositive (n : ℕ) : Prop :=
  ∃ (k : Word n → ℕ) (H : ℂ → FcMat n) (w : Word n → ℂ → Index n → ℂ)
      (u p V R : Word n → ℂ → ℂ[X]),
    (∀ᶠ z in 𝓝 (0:ℂ), IsUnit (H z).det) ∧
    (∀ i, Coordinates 0 (fun z j => H z j i) (w i)) ∧
    (∀ i, Isotropic.Branch n (k i) (w i) (u i) (p i) (V i) (R i)) ∧
    (∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) 0 =
      (((2*(k i*(2*n-k i-1)):ℕ):ℤ):WithTop ℤ)) ∧
    (∀ j, j ≤ n → (univ.filter (fun i => k i = j)).card = Angle.dimension n j)

theorem AtPositive.order {n : ℕ} (h : AtPositive n) :
    (poly n).rootMultiplicity 2 = Angle.endOrder n := by
  obtain ⟨k,H,w,u,p,V,R,hh,hw,hb,hj,hc⟩ := h
  exact (Isotropic.order_sum_zero hh hw hb hj).trans
    (Isotropic.order_by_count (fun i => (hb i).range) hc)

theorem factorization_of_branches (n : ℕ)
    (hi : ∀ m ∈ Icc 2 n, ∀ d ∈ Angle.numerators m, AtInterior n m d)
    (he : AtPositive n)
    (hr : ∀ x : ℝ, -2 < x → x < 2 → ¬ Node n x → (poly n).eval (x:ℂ) ≠ 0)
    (hc : ∀ x : ℂ, x.im ≠ 0 →
      (poly n).rootMultiplicity x = (polyC (xxzPoly n)).rootMultiplicity x) :
    ∃ c : ℂ, c ≠ 0 ∧ poly n = C c * Angle.corrected n :=
  factorization_of_orders n hi he.order hr hc

end XXZ.Step65.Det
