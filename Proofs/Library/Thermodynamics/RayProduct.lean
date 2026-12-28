import XXZ.PhaseFourDetAwayMatch
import XXZ.PhaseFourActual
import XXZ.PhaseFourRayNode
import XXZ.PhaseFourRayRoots
import XXZ.PhaseFourRay

/-! Clear the entire interior denominator, in the X=2Δ convention.
The sign is fixed by orderSum ≤ 0. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
open Arithmetic

def kPole (n s : ℕ) := (-orderSum n s).toNat
def holes (n : ℕ) : ℂ[X] := ∏ s ∈ Icc 2 n, Angle.psi s^kPole n s

theorem pole_cast (hs : 2 ≤ m) : (kPole n m : ℤ) = -orderSum n m := by
  apply Int.toNat_of_nonneg
  have h := Step70.Poles.nonneg (n:=n) hs
  rw [Step70.Poles.weight] at h
  exact_mod_cast h

theorem holes_monic (n : ℕ) : (holes n).Monic :=
  monic_prod_of_monic _ _ fun i _ => (Angle.monic _).pow _

theorem holes_at (hs : m ∈ Icc 2 n) (hr : d ∈ Angle.numerators m) :
    (holes n).rootMultiplicity (Angle.node m d:ℂ) = kPole n m := by
  rw [holes,Angle.prod_order _ _ (fun i => (Angle.monic i).pow _)]
  have hm := (mem_Icc.mp hs).1
  trans ∑ t ∈ Icc 2 n, if m=t then kPole n t else 0
  · refine sum_congr rfl fun t ht => ?_
    rw [Angle.pow_order _ _ (Angle.monic _),Angle.order_at hm hr (mem_Icc.mp ht).1,
        mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq,ite_eq_left hs]

theorem holes_unit {x : ℂ} (hx : ¬ Node n x) : (holes n).eval x ≠ 0 := by
  rw [holes,eval_prod]
  apply prod_ne_zero_iff.mpr
  intro m hm
  rw [eval_pow]
  refine pow_ne_zero _ ?_
  rw [Angle.psi,eval_prod]
  refine prod_ne_zero_iff.mpr fun d hd => ?_
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h => hx ⟨m,hm,d,hd,h⟩

theorem not_node {x : ℝ} (hx : x ≤ -2 ∨ 2 ≤ x) : ¬ Node n x := by
  rintro ⟨m,hm,d,hd,e⟩
  have he := ofReal_injective e
  have hi := Angle.interior (mem_Icc.mp hm).1 hd
  rcases hx with h|h <;> linarith [hi.1,hi.2]

def val (p : ℂ[X]) (z : ℂ) := p.eval (2*cosh z)

theorem val_an (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (val p) z :=
  (eval_analytic p _).comp (f:=fun z => 2*cosh z) (by fun_prop)

theorem val_frac (p : ℂ[X]) : frac (val p) := by
  unfold val
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [eval_add] using ha.add hb
  | monomial k a =>
    simp only [←C_mul_X_pow_eq_monomial,eval_mul,eval_pow,eval_C,eval_X]
    apply (frac.const _).mul
    induction k with
    | zero => simpa using frac.const 1
    | succ k ih => simpa only [pow_succ] using ih.mul ((frac.const 2).mul frac.ch)

theorem val_ord {p : ℂ[X]} {α : ℂ} (hp : p ≠ 0) (ha : sinh α ≠ 0) :
    meromorphicOrderAt (val p) α =
      (((p.rootMultiplicity (2*cosh α)):ℤ):WithTop ℤ) := by
  have hc : AnalyticAt ℂ (fun z : ℂ => 2*cosh z) α := by fun_prop
  have hd : deriv (fun z : ℂ => 2*cosh z) α ≠ 0 := by
    rw [((hasDerivAt_cosh α).const_mul (2:ℂ)).deriv]
    exact mul_ne_zero two_ne_zero ha
  change meromorphicOrderAt ((fun x => p.eval x) ∘ (fun z => 2*cosh z)) α = _
  rw [meromorphicOrderAt_comp_of_deriv_ne_zero hc hd]
  obtain ⟨Q,hQ,hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp (2*cosh α)
  apply (meromorphicOrderAt_eq_int_iff (eval_analytic p _).meromorphicAt).mpr
  refine ⟨fun x => Q.eval x,eval_analytic Q _,fun h => hnd (dvd_iff_isRoot.mpr h),
    .of_forall fun x => ?_⟩
  conv_lhs => rw [hQ]
  simp [smul_eq_mul]

theorem val_zero {p : ℂ[X]} {α : ℂ} (ha : p.eval (2*cosh α) ≠ 0) :
    meromorphicOrderAt (val p) α = 0 := by
  rw [←WithTop.coe_zero,meromorphicOrderAt_eq_int_iff (val_an p _).meromorphicAt]
  exact ⟨_,val_an p _,ha,by simp⟩

end XXZ.Step65.Ray
end

/-! Geometry of the two lifts of X. A vanishing pivot below the
last index can only occur above a reduced interior node or ±2. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
open Arithmetic
variable {α ζ : ℂ} {N : ℂ → FcMat n}

theorem lift_pivots (h : 2*cosh α = 2*cosh ζ) (hp : Pivots n ζ) : Pivots n α := by
  have he (k : ℕ) (hx : sinh (k*ζ:ℂ) ≠ 0) : sinh (k*α:ℂ) ≠ 0 := by
    rw [sinh,←mul_neg,exp_nat_mul,exp_nat_mul] at hx ⊢
    rw [Complex.exp_neg α]
    rcases lifts h with e|e
    · rw [Complex.exp_neg,Complex.exp_neg,_root_.inv_inj] at e
      rw [e,←Complex.exp_neg];exact hx
    rw [Complex.exp_neg,inv_eq_iff_eq_inv] at e
    rw [e,inv_inv,←Complex.exp_neg,←neg_sub,neg_div]
    exact neg_ne_zero.mpr hx
  refine ⟨?_,fun k hk hl => he k (hp.nonzero k hk hl)⟩
  simpa using he 1 (by simpa using hp.sinh_ne)

theorem pivots_off (ha : 2*cosh α ≠ 2) (hb : 2*cosh α ≠ -2)
    (hc : ¬ Node n (2*cosh α)) : Pivots n α := by
  rcases lt_trichotomy α.re 0 with h|h|h
  · exact lift_pivots (ζ:=-α) (by rw [cosh_neg]) (Pivots.positive_re n (by simpa))
  · have e : (α.im:ℂ)*I = α := by simpa [h] using α.re_add_im
    have h1 : 2*cosh α = ((2*Real.cos α.im:ℝ):ℂ) := by
      rw [ofReal_mul,ofReal_ofNat,ofReal_cos,←cosh_mul_I,e]
    have h2 : -2 < 2*Real.cos α.im := by
      apply lt_of_le_of_ne (by linarith [Real.neg_one_le_cos α.im])
      intro he;apply hb;rw [h1,←he];norm_num
    have h3 : 2*Real.cos α.im < 2 := by
      apply lt_of_le_of_ne (by linarith [Real.cos_le_one α.im])
      intro he;apply ha;rw [h1,he];norm_num
    obtain ⟨z,hz,hp⟩ := pivots_interior (n:=n) h2 h3 (h1 ▸ hc)
    exact lift_pivots (h1.trans hz) hp
  exact Pivots.positive_re n h

def ends (n : ℕ) : ℂ[X] := (X^2-4)^((endpointPower n).toNat)
def rhs (n : ℕ) : ℂ → ℂ := val (polyC (xxzPoly n)) * val (ends n)

theorem ends_nonzero (ha : 2*cosh α ≠ 2) (hb : 2*cosh α ≠ -2) :
    (ends n).eval (2*cosh α) ≠ 0 := by
  rw [ends,eval_pow,eval_sub,eval_pow,eval_X,eval_ofNat]
  apply pow_ne_zero
  rw [show (2*cosh α)^2-4 = (2*cosh α-2)*(2*cosh α- -2) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)

theorem rhs_an (n : ℕ) (α : ℂ) : AnalyticAt ℂ (rhs n) α :=
  (val_an _ _).mul (val_an _ _)

theorem rhs_nontop (n : ℕ) : ∀ z, meromorphicOrderAt (rhs n) z ≠ ⊤ := by
  apply order_finite_of_ray (fun z => (rhs_an n z).meromorphicAt)
  intro t ht
  have h : 2*cosh (t:ℂ) = ((2*Real.cosh t:ℝ):ℂ) := by push_cast; rfl
  have hu := Real.one_lt_cosh.mpr ht.ne'
  simp only [rhs,Pi.mul_apply,val,h]
  apply mul_ne_zero (Near.center_ne n _)
  rw [←h]
  apply ends_nonzero
  · rw [h];norm_cast;linarith
  rw [h,← ofReal_ofNat,← ofReal_neg,Ne, ofReal_inj];linarith

theorem endpoint_eq {α : ℂ} (hx : sinh α = 0) (n : ℕ) :
    meromorphicOrderAt (val (ends n)) α = (((2 * (endpointPower n).toNat:ℕ):ℤ):WithTop ℤ) := by
  have he : val (ends n) = (sinh ^ (2*(endpointPower n).toNat)) *
      (fun _ => (4:ℂ) ^ (endpointPower n).toNat) := by
    ext1 z
    rw [val,ends,eval_pow,eval_sub,eval_pow,eval_X,eval_ofNat,Pi.mul_apply,Pi.pow_apply,pow_mul,
      ←mul_pow,show (2*cosh z)^2-4=sinh z^2*4 by linear_combination 4*cosh_sq_sub_sinh_sq z]
  have hh : meromorphicOrderAt sinh α = 1 := by
    have ha : AnalyticAt ℂ sinh α := analyticAt_sinh
    rw [ha.meromorphicOrderAt_eq,ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hx
      (by rw [(hasDerivAt_sinh α).deriv];intro e;have := cosh_sq_sub_sinh_sq α;rw [e,hx] at this;norm_num at this)]
    rfl
  rw [he,meromorphicOrderAt_mul (analyticAt_sinh.meromorphicAt.pow _)
    (MeromorphicAt.const _ _),meromorphicOrderAt_pow analyticAt_sinh.meromorphicAt,hh,mul_one,
    meromorphicOrderAt_const,ite_eq_right (pow_ne_zero _ (show (4:ℂ) ≠ 0 by norm_num)),add_zero]
  norm_cast

end XXZ.Step65.Ray
end

/-! The divisor of the Jacobian norm with the finite-angle poles
cleared. Distinguish the two isotropic fibres explicitly. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
open Arithmetic
variable {α ζ : ℂ} {N : ℂ → FcMat n}
def lhs (N : ℂ → FcMat n) := (fun z => (N z).det) * val (holes n)
def eOrder (n : ℕ) := ((2*endpointPower n : ℤ):WithTop ℤ)

theorem end_nonneg (n : ℕ) : 0 ≤ endpointPower n := by
  rw [←endpoint]
  apply sum_nonneg
  intro k hk
  have h := mem_range.mp hk
  apply mul_nonneg (by positivity)
  rcases Nat.eq_zero_or_pos k with h0|h0
  · simp [h0,contribution]
  apply mul_nonneg (by positivity)
  omega

theorem at_end (hN : RealAction jdet N)
    (he : meromorphicOrderAt (fun z => (N z).det) α = eOrder n)
    (x : ℝ) (hx : x = 2 ∨ x = -2) (hv : 2*cosh α = (x:ℂ)) :
    meromorphicOrderAt (lhs N) α = meromorphicOrderAt (rhs n) α := by
  have hs : sinh α = 0 := by
    have hu : cosh α ^ 2 = 1 := by
      rcases hx with rfl|rfl <;> push_cast at hv
      · rw [show cosh α = 1 by linear_combination hv / 2];norm_num
      rw [show cosh α = -1 by linear_combination hv / 2];norm_num
    apply sq_eq_zero_iff.mp
    linear_combination hu - cosh_sq_sub_sinh_sq α
  have hh : (holes n).eval (2*cosh α) ≠ 0 := by
    rw [hv]
    apply holes_unit
    exact not_node (by rcases hx with h|h <;> simp [h])
  have hp : (polyC (xxzPoly n)).eval (2*cosh α) ≠ 0 := by
    rw [hv];exact Near.center_ne _ _
  rw [lhs,rhs,meromorphicOrderAt_mul (meromorphic_det hN.1 α) (val_an _ _).meromorphicAt,
    meromorphicOrderAt_mul (val_an _ _).meromorphicAt (val_an _ _).meromorphicAt,he,val_zero hh,
    val_zero hp,endpoint_eq hs,add_zero,zero_add,eOrder,Nat.cast_mul,Nat.cast_ofNat,
    Int.toNat_of_nonneg (end_nonneg n)]

theorem at_node_order (hN : RealAction jdet N) (hf : ∀ i j, frac (fun z => N z i j))
    (hx : Node n (2*cosh α)) (h1 : 2*cosh α ≠ 2) (h2 : 2*cosh α ≠ -2) :
    meromorphicOrderAt (lhs N) α = meromorphicOrderAt (rhs n) α := by
  obtain ⟨m,hm,d,hd,he⟩ := hx
  have hs : sinh α ≠ 0 := by
    intro h
    apply mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)
    linear_combination 4*cosh_sq_sub_sinh_sq α + 4*sinh α*h
  have hp : (polyC (xxzPoly n)).eval (2*cosh α) ≠ 0 := by
    rw [he];exact Near.center_ne _ _
  rw [lhs,rhs,meromorphicOrderAt_mul (meromorphic_det hN.1 α) (val_an _ _).meromorphicAt,
    meromorphicOrderAt_mul (val_an _ _).meromorphicAt (val_an _ _).meromorphicAt,
    lift_order hN hf (fun _ _ => Step61.Specialize.responses n) (mem_Icc.mp hm).1 hd he,val_zero hp,val_zero (ends_nonzero h1 h2),
    val_ord (holes_monic n).ne_zero hs,he,holes_at hm hd,pole_cast (mem_Icc.mp hm).1,
    ←WithTop.coe_add,add_neg_cancel,WithTop.coe_zero,zero_add]

theorem at_regular (hN : RealAction jdet N)
    (hx : ¬Node n (2*cosh α)) (h1 : 2*cosh α ≠ 2) (h2 : 2*cosh α ≠ -2) :
    meromorphicOrderAt (lhs N) α = meromorphicOrderAt (rhs n) α := by
  have hp := pivots_off h1 h2 hx
  rw [lhs,rhs,meromorphicOrderAt_mul (meromorphic_det hN.1 α) (val_an _ _).meromorphicAt,
    meromorphicOrderAt_mul (val_an _ _).meromorphicAt (val_an _ _).meromorphicAt,
    val_zero (holes_unit hx),val_zero (ends_nonzero h1 h2),hp.order_J hN,hp.orders,
    val_ord (Angle.poly_ne n) hp.sinh_ne]

theorem data_unit (hN : RealAction jdet N) (hf : ∀ i j, frac (fun z => N z i j))
    (hp : AtPositive n)
    (hm : meromorphicOrderAt (fun z => (N z).det) (Real.pi*I) = eOrder n)
    :
    ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ, z.re = 0 → ∀ a : ℂ,
      Tendsto (lhs N) (𝓝[≠] z) (𝓝 a) → ‖a‖ = b*‖rhs n z‖ := by
  have hperiod {z w : ℂ} := periodic_order (α:=z) (ζ:=w) (frac.det hf)
    (meromorphic_det hN.1) (finite_J hN)
  have ho (z : ℂ) : meromorphicOrderAt (lhs N) z = meromorphicOrderAt (rhs n) z := by
    by_cases h1 : 2*cosh z = 2
    · have h2 : exp (-z) = exp (-(0:ℂ)) := by
        simpa using lifts (ζ:=0) (α:=z) (by simpa using h1)
      exact at_end hN ((hperiod h2).trans (positive hN hp)) 2 (.inl rfl) (by simpa using h1)
    by_cases h2 : 2*cosh z = -2
    · have hv : exp (-z) = exp (-(Real.pi*I)) := by
        have he := lifts (ζ:=Real.pi*I) (α:=z) (by rw [h2,cosh_mul_I,←ofReal_cos,Real.cos_pi];norm_num)
        simpa [Complex.exp_neg,exp_pi_mul_I] using he
      exact at_end hN ((hperiod hv).trans hm) (-2) (.inr rfl) (by simpa using h2)
    by_cases hx : Node n (2*cosh z)
    · exact at_node_order hN hf hx h1 h2
    exact at_regular hN hx h1 h2
  obtain ⟨b,hb,he⟩ := unit_norm (f:=lhs N) (g:=rhs n)
    ((frac.det hf).mul (val_frac _)) ((val_frac _).mul (val_frac _))
    (fun z => (meromorphic_det hN.1 z).mul (val_an _ _).meromorphicAt)
    (fun z => (rhs_an _ _).meromorphicAt) ho (rhs_nontop n)
  exact ⟨b,hb,fun z hz => he z hz (rhs_an n z).continuousAt⟩

end XXZ.Step65.Ray
end
