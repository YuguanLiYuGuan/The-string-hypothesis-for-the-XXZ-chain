import XXZ.Paper93BUnit
import XXZ.Paper93BPrimitive
/-! The scalar identification uses the two lifts of X = 2 cosh z.
A simultaneous change (z,u) ↦ (−z,−u) leaves the double row unchanged.
This kills a possible Laurent monomial invisible to absolute values on the unit circle.
Compare XXZ.PhaseFourMirrorPhysical, which uses z ↦ z + πi for a different involution. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Paper93B.Integrality
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Step65 Step65.Integral Step65.Det
variable {n : ℕ}

open Step60.Fusion Step61.Orbit Step61.Chart Step61.Auxiliary Bethe
open Step61.Specialize Step70.Poles PhaseThreeCount Arithmetic
open Step65.Ray
variable {N : ℂ → FcMat n}

theorem turn {z : ℂ} {w : Index n → ℂ} {τ : ℂ → ℂ}
    (h : ScalarEquation n z 0 w τ) :
    ScalarEquation n (-z) 0 w (fun u => τ (-u)) := by
  refine ⟨by rw [cosh_neg];exact h.1,fun u => ?_⟩
  suffices ∀ v : ℂ, τ v * normDen n (-z) (-v) * (Q n w).eval (s (-v+-z/2)) =
      numeratorA (n:=n) 0 (-z) (-v) * (Q n w).eval (s (-v- -z/2)) +
      numeratorD (n:=n) 0 (-z) (-v) * (Q n w).eval (s (-v+3*(-z)/2)) from
    by simpa only [neg_neg] using this (-u)
  intro v
  have a := h.2 v
  simp only [normDen,numeratorA,numeratorD,sitePower,s,
    show -v + -z / 2 = -(v + z / 2) by ring,
    show -v - -z / 2 = -(v - z / 2) by ring,
    show -v + 3 * -z / 2 = -(v + 3 * z / 2) by ring,
    show 2 * -v + -z = -(2*v+z) by ring, ←neg_add, sinh_neg,cosh_neg,
    Even.neg_pow (even_two_mul _),neg_sq] at a ⊢
  linear_combination -a

theorem negate_transfer (z u : ℂ) :
    Step60.Fusion.T n (-z) u = Step60.Fusion.T n z (-u) := by
  rw [Step60.Fusion.T,Step60.Fusion.T,←transfer_eq_inhomogeneous,
    ←transfer_eq_inhomogeneous,show -u + z = -(u + -z) by ring,sinh_neg,sinh_neg,sinh_neg]
  simp only [div_neg,neg_div]

theorem negate_value (p : Line n) (j : Index n) :
    EvalAt (-(p.η:ℂ)) p.v (fun r => r.w j) (p.w j) := by
  obtain ⟨τ,hs,he⟩ := Mirror.line p
  have h (u : ℂ) : Step60.Fusion.T n (-(p.η:ℂ)) u *ᵥ p.v = τ (-u) • p.v := by
    rw [negate_transfer,he]
  have hm : Pivots n (-(p.η:ℂ)) := lift_pivots (ζ:=(p.η:ℂ)) (by rw [cosh_neg])
    (Pivots.positive_re n p.pos)
  obtain ⟨P,hP,hE⟩ := regular_read n
  refine ⟨_,hP.atCenter (hE _ hm.sinh_ne (pivot_all hm) 0) j,?_⟩
  have ha := hP _ hm.sinh_ne (pivot_all hm) _ _ _ ⟨_,p.ne,h⟩ (turn hs)
  rw [applied_action (P j) h]
  exact congrArg (fun a : ℂ => a • p.v) (congrFun ha j)

theorem even_det (h : RealAction jdet N) {x : ℝ} (hx : 0 < x)
    (hn : AtCenter (-(x:ℂ)) jdet N) : (N (-x)).det = (N x).det := by
  obtain ⟨p,he,b,hb⟩ := lines_exist n hx
  have hv (i) : (N x) *ᵥ b i = jdet (p i) • b i := by
    simpa only [hb i,he i] using h.2 (p i)
  have hw (i) : (N (-(x:ℂ))) *ᵥ b i = jdet (p i) • b i := by
    obtain ⟨A,ha,heq⟩ := EvalAt.jacobian (negate_value (p i))
    rw [he i] at ha
    rw [he i,hb i,cosh_neg,ha.eq hn] at heq
    simpa only [jdet,he i,hb i] using heq
  rw [by_columns (M:=N (-(x:ℂ))) (a:=fun i => jdet (p i)) (W_ne b)
      (fun i => by simpa only [W_apply] using hw i),
      by_columns (M:=N x) (a:=fun i => jdet (p i)) (W_ne b)
        (fun i => by simpa only [W_apply] using hv i)]

theorem no_power (hN : RealAction jdet N) {c : ℂ} (hc : c ≠ 0) {k l : ℕ}
    (he : ∀ z, ∀ᶠ w in 𝓝[≠] z, lhs N w * exp (-w)^k = c * (Ray.rhs n w * exp (-w)^l)) :
    k = l := by
  have ha : ∀ᶠ z in 𝓝[≠] (0:ℂ), AtCenter z jdet N :=
    (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hN.1 i j 0).eventually_analyticAt).mono fun _ e => ⟨hN,e⟩
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))),
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 from self_mem_nhdsWithin).mono fun x hx =>
        ofReal_ne_zero.mpr (ne_of_gt hx)⟩
  have ht' : Tendsto (fun t : ℝ => -(t:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_iff.mp ht).1.neg,?_⟩
    exact (tendsto_nhdsWithin_iff.mp ht).2.mono fun t h => neg_ne_zero.mpr h
  have hz := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (rhs_an n 0).meromorphicAt).mp (rhs_nontop n 0)
  obtain ⟨x,hx,he₁,he₂,hx',hα⟩ := (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from
    self_mem_nhdsWithin).and ((ht.eventually (he 0)).and ((ht'.eventually (he 0)).and
      ((ht.eventually hz).and (ht'.eventually ha)))) |>.exists
  have hr : Ray.rhs n (-x) = Ray.rhs n x := by simp [Ray.rhs,Ray.val,cosh_neg]
  have hl : lhs N (-x) = lhs N x := by
    simp only [lhs, Pi.mul_apply,Ray.val,cosh_neg,even_det hN hx hα]
  rw [hl,hr,neg_neg] at he₂
  have hp : exp (x:ℂ)^k * exp (-(x:ℂ))^l = exp (-(x:ℂ))^k * exp (x:ℂ)^l := by
    apply mul_left_cancel₀ (mul_ne_zero hc hx')
    linear_combination exp (-(x:ℂ))^k * he₂ - exp (x:ℂ)^k * he₁
  have hnorm := congrArg norm hp
  simp only [norm_mul,norm_pow,norm_exp,neg_re,ofReal_re,←Real.exp_nat_mul,←Real.exp_add,
    Real.exp_injective.eq_iff] at hnorm
  have hf : (k:ℝ) = l := by
    apply mul_right_cancel₀ hx.ne'
    linarith
  exact_mod_cast hf

def amount (n : ℕ) := (4:ℂ) ^ (Fintype.card (Word n) * n^2)

theorem amount_ne (n : ℕ) : amount n ≠ 0 := pow_ne_zero _ (by norm_num)

/-- The leading coefficient belongs to the norm of the scalar Jacobians,
not to the auxiliary determinant of the Bethe-vector matrix. -/
theorem calibrated (n : ℕ) :
    ∃ (N : ℂ → FcMat n) (u : ℂ), RealAction jdet N ∧
      first (fun z => (N z).det) u ∧
      (∀ z : ℂ, lhs N =ᶠ[𝓝[≠] z] fun w =>
        u / (polyC (xxzPoly n)).leadingCoeff * Ray.rhs n w) ∧
      ∃ a : ℤ, a ≠ 0 ∧ (a:ℂ) = amount n * u / (polyC (xxzPoly n)).leadingCoeff := by
  obtain ⟨N,hN,hf,h⟩ := exact_jacobian_spin n
  rw [←pow_mul,mul_comm (n^2)] at h
  change Integral.frac (fun z => amount n * (N z).det) at h
  obtain ⟨a,ha⟩ := first.frac_int h
  let u := (amount n)⁻¹*(a:ℂ)
  have hu : first (fun z => (N z).det) u := by
    convert (first.const (amount n)⁻¹).mul ha using 1
    funext z
    exact (inv_mul_cancel_left₀ (amount_ne n) (N z).det).symm
  have hs : (ends n).Monic := by
    apply Polynomial.Monic.pow
    have hm := monic_X_pow_sub_C (4:ℂ) (by decide : 2 ≠ (0:ℕ))
    rw [show C (4:ℂ) = 4 by exact map_ofNat C 4] at hm
    exact hm
  have hp : AtPositive n := Step61.Site.XXX.positive n
  obtain ⟨c,hc,he,k,l,hl⟩ := first.proportional (f:=lhs N) (g:=Ray.rhs n)
    (hu.mul (first.val _)) ((first.val _).mul (first.val _))
    (fun z => (meromorphic_det hN.1 z).mul (val_an _ _).meromorphicAt)
    (fun z => (rhs_an n z).meromorphicAt) (orders hN hf hp (Mirror.negative hN hp)) (rhs_nontop n)
  rw [(holes_monic _).leadingCoeff,hs.leadingCoeff,mul_one,mul_one] at he
  have hlead : (polyC (xxzPoly n)).leadingCoeff ≠ 0 := by
    apply leadingCoeff_ne_zero.mpr
    exact fun hh => Near.center_ne n 0 (by rw [hh,eval_zero])
  have he' : u / (polyC (xxzPoly n)).leadingCoeff = c := (div_eq_iff hlead).mpr he
  obtain ⟨i,hi⟩ := scalar n _ (cleared h hl)
  have hkl := no_power hN hc hl
  subst l
  refine ⟨N,u,hN,hu,fun z => ?_,i,?_,?_⟩
  · filter_upwards [hl z] with w hw
    rw [←mul_assoc] at hw
    rw [he']
    exact mul_right_cancel₀ (pow_ne_zero k (exp_ne_zero (-w))) hw
  · intro e
    rw [e,Int.cast_zero] at hi
    exact mul_ne_zero (amount_ne n) hc hi.symm
  rw [mul_div_assoc,he',hi]

end XXZ.Paper93B.Integrality
end
