import XXZ.Paper93BEven
import XXZ.PhaseFourEven
/-! 93B §§7.1, 7.2, 7.5. A rational function is given by a numerator
and nonzero denominator. Identify it by the product over a complete frame
on the positive ray. Uniqueness below also permits unreduced representatives. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Paper93B.Integrality
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Step65 Step65.Integral Step65.Det
variable {n : ℕ}

open Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Arithmetic
open Step65.Ray

def Represents (n : ℕ) (A B : ℂ[X]) : Prop :=
  B ≠ 0 ∧ ∀ x : ℝ, 0 < x → ∀ p : Word n → Line n,
    (∀ i, (p i).η = x) → ∀ b : Module.Basis (Word n) ℂ (Word n → ℂ),
    (∀ i, (p i).v = b i) →
    A.eval (2*cosh x) = (∏ i, (J (cosh x) (p i).w).det) * B.eval (2*cosh x)

def numerator (n : ℕ) (u : ℂ) :=
  C (u / (polyC (xxzPoly n)).leadingCoeff) * polyC (xxzPoly n) * ends n

theorem lead (n : ℕ) : (polyC (xxzPoly n)).leadingCoeff ≠ 0 :=
  leadingCoeff_ne_zero.mpr fun h => Near.center_ne n 0 (by rw [h,eval_zero])

theorem monic_ends (n : ℕ) : (ends n).Monic := by
  apply Polynomial.Monic.pow
  have h := monic_X_pow_sub_C (4:ℂ) (by decide : 2 ≠ (0:ℕ))
  rw [show C (4:ℂ) = 4 by exact map_ofNat C 4] at h
  exact h

theorem lead_numerator (n : ℕ) (u : ℂ) :
    (numerator n u).leadingCoeff = u := by
  rw [numerator,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,(monic_ends n).leadingCoeff,
    mul_one,div_mul_cancel₀ _ (lead n)]

theorem unique {A B P Q : ℂ[X]} (h : Represents n A B) (g : Represents n P Q) :
    A * Q = P * B := by
  apply eq_of_infinite_eval_eq
  apply (fc_infinite_x.image (show Set.InjOn (fun t : ℝ => (t:ℂ)) _
    from Complex.ofReal_injective.injOn)).mono
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨p,hp,b,hb⟩ := lines_exist n (show 0 < x from hx)
  simp only [Set.mem_ofPred_eq,eval_mul,ofReal_mul,ofReal_ofNat,ofReal_cosh,
    h.2 x hx p hp b hb,g.2 x hx p hp b hb]
  ring

theorem rep_of_action {N : ℂ → FcMat n} {h : ℂ} (hN : RealAction jdet N)
    (hw : ∀ z : ℂ, lhs N =ᶠ[𝓝[≠] z] fun w =>
        h / (polyC (xxzPoly n)).leadingCoeff * Ray.rhs n w) :
    Represents n (numerator n h) (holes n) := by
  refine ⟨(holes_monic n).ne_zero,?_⟩
  intro x hx p hp b hb
  obtain ⟨_,R,_,hr⟩ := (Pivots.positive_re n (α:=(x:ℂ)) hx).operators
  have col : (R x).det = ∏ i, (J (cosh x) (p i).w).det := by
    apply by_columns (W_ne b)
    intro i
    simpa only [W_apply,jdet,hp i,hb i] using hr.1.2 (p i)
  have hc : ContinuousAt (lhs R) (x:ℂ) :=
    (Step22.analytic_det hr.2).continuousAt.mul (val_an _ _).continuousAt
  have hd : ContinuousAt (fun w => h / (polyC (xxzPoly n)).leadingCoeff *
      Ray.rhs n w) (x:ℂ) := continuousAt_const.mul (rhs_an n _).continuousAt
  have ee : lhs R =ᶠ[𝓝[≠] (x:ℂ)] fun w => h / (polyC (xxzPoly n)).leadingCoeff *
      Ray.rhs n w := by
    filter_upwards [hr.1.unique hN x,hw x] with w e f
    rw [←f,lhs,lhs,Pi.mul_apply,Pi.mul_apply,e]
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    (hc.continuousWithinAt (s:={(x:ℂ)}ᶜ)).tendsto hd.continuousWithinAt.tendsto ee
  simp only [lhs,Ray.rhs,Pi.mul_apply,Ray.val,col] at h0
  rw [numerator,eval_mul,eval_mul,eval_C,mul_assoc]
  exact h0.symm

theorem product_formula (n : ℕ) :
    ∃ u : ℂ, Represents n (numerator n u) (holes n) ∧
      ∃ a : ℤ, a ≠ 0 ∧ (a:ℂ) = amount n * u / (polyC (xxzPoly n)).leadingCoeff := by
  obtain ⟨N,h,hN,_,hw,ha⟩ := calibrated n
  exact ⟨h,rep_of_action hN hw,ha⟩

theorem norm_identity {A B : ℂ[X]} (h : Represents n A B) :
    A * holes n = numerator n (A.leadingCoeff/B.leadingCoeff) * B ∧
    ∃ a : ℤ, a ≠ 0 ∧ (a:ℂ) = amount n * (A.leadingCoeff/B.leadingCoeff) /
      (polyC (xxzPoly n)).leadingCoeff := by
  obtain ⟨u,hu,hi⟩ := product_formula n
  have e := unique h hu
  have he := congrArg leadingCoeff e
  rw [leadingCoeff_mul,leadingCoeff_mul,lead_numerator,(holes_monic _).leadingCoeff,mul_one] at he
  rw [(div_eq_iff (leadingCoeff_ne_zero.mpr h.1)).mpr he]
  exact ⟨e,hi⟩

theorem num_ne {u : ℂ}
    (h0 : u ≠ 0) : numerator n u ≠ 0 := by
  exact leadingCoeff_ne_zero.mp (by rw [lead_numerator]; exact h0)

theorem endpoint_order (n : ℕ) {x : ℂ} (hx : x = 2 ∨ x = -2) :
    ((ends n).rootMultiplicity x : ℤ) = endpointPower n := by
  let d := (endpointPower n).toNat
  have he : ends n = (X - C x)^d * (X+C x)^d := by
    rw [←mul_pow]
    unfold ends
    congr 1
    rcases hx with hx|hx <;> rw [hx] <;> simp only [map_ofNat,map_neg] <;> ring
  have ha : (X + C x : ℂ[X]).eval x ≠ 0 := by
    rcases hx with hx|hx <;> rw [hx] <;> norm_num
  have hb : (X+C x:ℂ[X])^d ≠ 0 := pow_ne_zero _ fun e => ha (by rw [e,eval_zero])
  rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (monic_X_sub_C x).ne_zero) hb),
    rootMultiplicity_X_sub_C_pow,rootMultiplicity_eq_zero (show ¬((X+C x)^d).IsRoot x
      from by rw [IsRoot.def,eval_pow];exact pow_ne_zero _ ha),add_zero]
  exact Int.toNat_of_nonneg (end_nonneg n)

theorem isotropic {A B : ℂ[X]} (h : Represents n A B) {x : ℂ} (hx : x = 2 ∨ x = -2) :
    ((A.rootMultiplicity x:ℤ) - (B.rootMultiplicity x:ℤ) =
      ∑ j ∈ range (n+1), (Angle.dimension n j:ℤ)*contribution n j) ∧
    (∑ j ∈ range (n+1), (Angle.dimension n j:ℤ)*contribution n j) =
      ((n:ℤ)^2 -2*n-1)*((2*n).choose n:ℤ)+4^n := by
  rw [Ray.endpoint]
  refine ⟨?_,rfl⟩
  obtain ⟨u,hu,a,ha,hi⟩ := product_formula n
  have h0 : u ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_div] at hi
    exact ha (Int.cast_eq_zero.mp hi)
  have hu' := num_ne (n:=n) h0
  have hh : (holes n).eval x ≠ 0 := by
    rcases hx with hx|hx
    · simpa [hx] using holes_unit (not_node (n:=n) (x:=2) (.inr le_rfl))
    · simpa [hx] using holes_unit (not_node (n:=n) (x:=-2) (.inl le_rfl))
  have hp : (polyC (xxzPoly n)).eval x ≠ 0 := by
    rcases hx with hx|hx
    · simpa [hx] using Near.center_ne n 2
    · simpa [hx] using Near.center_ne n (-2)
  have he := unique h hu
  have eq := congrArg (fun p : ℂ[X] => p.rootMultiplicity x) he
  rw [rootMultiplicity_mul (he.symm ▸ mul_ne_zero hu' h.1 : A*holes n ≠ 0),
      rootMultiplicity_eq_zero (show ¬(holes n).IsRoot x from hh),add_zero,
      rootMultiplicity_mul (mul_ne_zero hu' h.1)] at eq
  rw [eq,Nat.cast_add,add_sub_cancel_right,numerator,rootMultiplicity_mul hu',
    rootMultiplicity_C_mul (div_ne_zero h0 (lead n)),
    rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot x from hp),zero_add]
  exact endpoint_order n hx

theorem integral_free {A B : ℂ[X]} (h : Represents n A B) :
    ∃ a : ℤ, a ≠ 0 ∧ (a:ℂ) = 4^((2*n).choose n * n^2) *
      (A.leadingCoeff/B.leadingCoeff) / ((xxzPoly n).leadingCoeff:ℂ) := by
  simpa only [amount,show Fintype.card (Word n) = (2*n).choose n from sector_card _ _,
    polyC,leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
    from Int.cast_injective), Int.coe_castRingHom] using (norm_identity h).2

theorem jacobian (n : ℕ) :
    (∃ A B, Represents n A B) ∧
    (∀ A B, Represents n A B →
      A * holes n = numerator n (A.leadingCoeff/B.leadingCoeff) * B) ∧
    (∀ s, 2 ≤ s → (kPole n s:ℤ) =
      -(-2 * ((s:ℤ)-2) * ∑ j ∈ range (n/s+1), (j:ℤ)*((2*n).choose (n-j*s):ℤ))) ∧
    (polyC (xxzPoly n)).comp (C (-1)*X+C 0) = polyC (xxzPoly n) := by
  obtain ⟨u,hu,_⟩ := product_formula n
  exact ⟨⟨_,_,hu⟩,fun _ _ h => (norm_identity h).1,fun _ hs => pole_cast hs, Step70.Reflect.even n⟩

theorem exists_integral_rep (n : ℕ) :
    ∃ A B : ℤ[X], Represents n (polyC A) (polyC B) := by
  obtain ⟨u,hu,a,_,ha⟩ := product_formula n
  have hh : ∃ H : ℤ[X], polyC H = holes n := by
    choose! f _ h using (fun s (_hs : s ∈ Icc 2 n) => Angle.integral (mem_Icc.mp _hs).1)
    refine ⟨∏ s ∈ Icc 2 n, f s ^ kPole n s,?_⟩
    rw [polyC,Polynomial.map_prod,holes]
    exact prod_congr rfl fun s hs => by rw [Polynomial.map_pow]; exact congrArg (· ^ kPole n s) (h s hs)
  obtain ⟨H,hH⟩ := hh
  let d : ℤ := 4 ^ (Fintype.card (Word n)*n^2)
  have hd : (d:ℂ) = amount n := by simp [d,amount]
  refine ⟨C a * xxzPoly n * (X^2-4)^((endpointPower n).toNat), C d * H, ?_⟩
  have hd' : polyC (C d * H) = C (amount n) * holes n := by
    rw [polyC,Polynomial.map_mul,Polynomial.map_C]
    change C (d:ℂ) * polyC H = _
    rw [hd,hH]
  rw [hd']
  refine ⟨mul_ne_zero (C_ne_zero.mpr (amount_ne n)) hu.1,?_⟩
  intro x hx p hp b hb
  have e := hu.2 x hx p hp b hb
  simp only [numerator,eval_mul,eval_C,polyC,ends,eval_pow,eval_sub,eval_X,eval_ofNat] at e
  simp only [polyC,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Int.coe_castRingHom,Polynomial.map_ofNat, eval_mul,eval_pow,eval_sub,
    eval_X,eval_ofNat,eval_C,ha]
  linear_combination amount n * e

end XXZ.Paper93B.Integrality
end
