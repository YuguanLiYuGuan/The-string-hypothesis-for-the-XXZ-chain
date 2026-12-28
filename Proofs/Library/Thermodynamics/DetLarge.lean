import XXZ.PhaseFourDetIsotropic

/-! Step 60 isotropic §1, large-scale equation (3). Work directly
with its polynomial differential equation. The coefficients at
degrees below S have nonzero diagonal entries (k-S)^2. -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic.Large
open Polynomial
variable {s : ℕ} {V R U P : ℂ[X]}

def E (s : ℕ) (P : ℂ[X]) := X * derivative P - C (s:ℂ) * P

def L (s : ℕ) (P : ℂ[X]) := E s (E s P) + E (2*s) (derivative P)

theorem E_coeff (s k : ℕ) (P : ℂ[X]) :
    (E s P).coeff k = (k-(s:ℂ)) * P.coeff k := by
  cases k with
  | zero => simp [E]
  | succ k =>
    rw [E,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_derivative]
    push_cast
    ring

theorem L_coeff (s k : ℕ) (P : ℂ[X]) :
    (L s P).coeff k = (k-(s:ℂ))^2 * P.coeff k +
      (k+1:ℂ) * (k-2*(s:ℂ)) * P.coeff (k+1) := by
  rw [L,coeff_add,E_coeff,E_coeff,E_coeff,coeff_derivative]
  push_cast
  ring

theorem L_formula (s : ℕ) (P : ℂ[X]) :
    L s P = X * (1+X) * derivative (derivative P) +
      (X - C (2*(s:ℂ))*(1+X)) * derivative P + C ((s:ℂ)^2) * P := by
  simp only [L,E,derivative_mul,map_sub,derivative_X,derivative_C,Nat.cast_mul,
    Nat.cast_ofNat,map_pow,map_mul,map_ofNat]
  ring

theorem E_small (h : P.natDegree ≤ s) : (E s P).degree < s := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [E_coeff]
  rcases hk.eq_or_lt with rfl|hk
  · simp
  rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hk),mul_zero]

theorem L_small (h : P.natDegree ≤ s) : (L s P).degree < s := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  have he := (degree_lt_iff_coeff_zero _ _).mp (E_small h) k hk
  rw [E_coeff] at he
  rw [L_coeff,pow_two,mul_assoc,he,mul_zero,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k+1)]
  simp

theorem L_zero (h : P.degree < s) (hz : L s P = 0) : P = 0 := by
  by_contra hn
  have hk : P.natDegree < s := by rw [degree_eq_natDegree hn] at h; exact_mod_cast h
  have hc : (P.natDegree:ℂ) ≠ s := by exact_mod_cast hk.ne
  have he := L_coeff s P.natDegree P
  rw [hz,coeff_zero,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self P.natDegree),
    mul_zero,add_zero] at he
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hc)) (show P.coeff P.natDegree ≠ 0 by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hn) he.symm

theorem E_X (s : ℕ) : E s (X^s) = 0 := by
  ext k
  rw [E_coeff,coeff_X_pow,coeff_zero]
  split
  · next h => simp [h]
  · simp

theorem E_only (hE : E s P = 0) : P = C (P.coeff s) * X^s := by
  ext k
  rw [coeff_C_mul,coeff_X_pow]
  split
  · next h => simp [h]
  · next h =>
    have he := E_coeff s k P
    rw [hE,coeff_zero] at he
    have hk : (k:ℂ) ≠ s := by exact_mod_cast h
    rw [mul_zero]
    exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hk)

theorem L_const (hs : V.coeff s = 1) (h : L s V = 0) : V.eval 0 ≠ 0 := by
  intro hz
  have hc : ∀ k ≤ s, V.coeff k = 0 := by
    intro k
    induction k with
    | zero => intro _; rw [coeff_zero_eq_eval_zero]; exact hz
    | succ k ih =>
      intro hk
      have he := L_coeff s k V
      rw [h,coeff_zero,ih (by omega),mul_zero,zero_add] at he
      have ha : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hb : (k:ℂ) ≠ 2*s := by exact_mod_cast (show k ≠ 2*s by omega)
      exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hb))
  exact one_ne_zero (hs.symm.trans (hc s le_rfl))

end XXZ.Step65.Det.Isotropic.Large

end

/-! Step 60 isotropic §1, elimination of the large-scale equation.
Taking X times its derivative and subtracting 2S times itself gives
the polynomial divisibility used in the residue calculation.
Differentiate this identity in an input direction to test simplicity. -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic.Large
open Polynomial
variable {s : ℕ} {V R U P : ℂ[X]}

def output (V R : ℂ[X]) := V^2+(1+X)*(derivative R*V-R*derivative V)
def second (s : ℕ) (V R : ℂ[X]) := L s R + 2*E s V
def variation (V R U P : ℂ[X]) :=
  2*V*U+(1+X)*(derivative P*V + derivative R*U - P*derivative V - R*derivative U)

theorem eliminate (s : ℕ) (V R : ℂ[X]) :
    E (2*s) (output V R) = V * second s V R - R * L s V := by
  simp only [second,L_formula,output,E,derivative_mul,derivative_X,derivative_one,
    map_add,map_sub,derivative_sq,Nat.cast_mul,Nat.cast_ofNat,map_pow,map_mul,map_ofNat]
  ring

theorem eliminate_variation (s : ℕ) (V R U P : ℂ[X]) :
    E (2*s) (variation V R U P) =
      U * second s V R + V * second s U P - P * L s V - R * L s U := by
  simp only [second,L_formula,variation,E,derivative_mul,derivative_X,derivative_one,
    map_add,map_sub,derivative_ofNat,Nat.cast_mul,Nat.cast_ofNat,map_pow,map_mul,map_ofNat]
  ring

theorem coprime (h : output V R = X^(2*s)) (h0 : V.eval 0 ≠ 0) : IsCoprime V R := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_contra! hx
  have hv : V.eval x = 0 := by simpa using hx.1
  have hr : R.eval x = 0 := by simpa using hx.2
  have he := congrArg (fun f : ℂ[X] => f.eval x) h
  simp only [output,eval_add,eval_mul,eval_sub,eval_pow,eval_X,hv,hr,mul_zero,zero_mul,
    sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at he
  exact h0 ((eq_zero_of_pow_eq_zero he.symm) ▸ hv)

theorem equations (hv : V.Monic) (hd : V.natDegree = s)
    (h : output V R = X^(2*s)) (h0 : V.eval 0 ≠ 0) : L s V = 0 ∧ second s V R = 0 := by
  have he := eliminate s V R
  rw [h,E_X] at he
  have hl : V ∣ R * L s V := ⟨second s V R,(sub_eq_zero.mp he.symm).symm⟩
  have hz : L s V = 0 :=
    eq_zero_of_dvd_of_degree_lt ((coprime h h0).dvd_of_dvd_mul_left hl)
      (by rw [degree_eq_natDegree hv.ne_zero,hd]; exact L_small hd.le)
  rw [hz,mul_zero,sub_zero] at he
  exact ⟨hz,(mul_eq_zero.mp he.symm).resolve_left hv.ne_zero⟩

theorem simple (hv : V.Monic) (hd : V.natDegree = s)
    (h : output V R = X^(2*s)) (h0 : V.eval 0 ≠ 0)
    (hu : U.degree < s) (hp : P.degree < s) (hh : variation V R U P = 0) :
    U = 0 ∧ P = 0 := by
  obtain ⟨hv',hr⟩ := equations hv hd h h0
  have he := eliminate_variation s V R U P
  have e : E (2*s) 0 = 0 := by simp [E]
  rw [hh,e,hv',hr,mul_zero,mul_zero,zero_add,sub_zero] at he
  have hl : V ∣ R * L s U := ⟨second s U P,(sub_eq_zero.mp he.symm).symm⟩
  have hz : L s U = 0 :=
    eq_zero_of_dvd_of_degree_lt ((coprime h h0).dvd_of_dvd_mul_left hl)
      (by rw [degree_eq_natDegree hv.ne_zero,hd]; exact L_small (natDegree_le_of_degree_le hu.le))
  have hu' := L_zero hu hz
  rw [hz,mul_zero,sub_zero] at he
  have hp' := (mul_eq_zero.mp he.symm).resolve_left hv.ne_zero
  simp only [second,hu',E,map_zero,mul_zero,sub_self,add_zero] at hp'
  exact ⟨hu',L_zero hp hp'⟩

end XXZ.Step65.Det.Isotropic.Large

end

/-! Step 60 isotropic §1. The two triangular equations determine
one monic V of degree S and one R of degree less than S,
including S = 0. -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic.Large
open Polynomial
variable {s : ℕ} {V R U P : ℂ[X]}

theorem L_add (s : ℕ) (P Q : ℂ[X]) : L s (P+Q) = L s P + L s Q := by
  ext k
  simp only [L_coeff,coeff_add]
  ring

theorem L_sub (s : ℕ) (P Q : ℂ[X]) : L s (P-Q) = L s P - L s Q := by
  ext k
  simp only [L_coeff,coeff_sub]
  ring

theorem L_smul (s : ℕ) (P : ℂ[X]) (c : ℂ) : L s (c • P) = c • L s P := by
  ext k
  simp only [L_coeff,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  ring

def lower (s : ℕ) : degreeLT ℂ s →ₗ[ℂ] degreeLT ℂ s where
  toFun x := ⟨L s x.val,mem_degreeLT.mpr
    (L_small (natDegree_le_of_degree_le (mem_degreeLT.mp x.property).le))⟩
  map_add' x y := Subtype.ext (L_add s x.val y.val)
  map_smul' c x := Subtype.ext (L_smul s x.val c)

theorem L_injective (hu : U.degree < s) (hp : P.degree < s) (h : L s U = L s P) :
    U = P := by
  have he : L s (U-P) = 0 := by rw [L_sub,h,sub_self]
  exact sub_eq_zero.mp (L_zero (degree_sub_le _ _ |>.trans_lt (max_lt hu hp)) he)

theorem L_onto (hp : P.degree < s) : ∃ U : ℂ[X], U.degree < s ∧ L s U = P := by
  let : FiniteDimensional ℂ (degreeLT ℂ s) := (degreeLTEquiv ℂ s).symm.finiteDimensional
  have hi : Function.Injective (lower s) := fun x y h => Subtype.ext
    (L_injective (mem_degreeLT.mp x.property) (mem_degreeLT.mp y.property) (congrArg Subtype.val h))
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi ⟨P,mem_degreeLT.mpr hp⟩
  exact ⟨x.val,mem_degreeLT.mp x.property,congrArg Subtype.val hx⟩

theorem triangular (s : ℕ) :
    ∃ V R : ℂ[X], V.Monic ∧ V.natDegree = s ∧ R.degree < s ∧
      V.eval 0 ≠ 0 ∧ L s V = 0 ∧ second s V R = 0 := by
  have hs : (-L s (X^s)).degree < s := by
    rw [degree_neg];exact L_small (natDegree_X_pow_le s)
  obtain ⟨U,hu,he⟩ := L_onto hs
  let V := X^s+U
  have hv : V.Monic := monic_X_pow_add hu
  have hd : V.natDegree = s := by
    apply natDegree_eq_of_degree_eq_some
    have h : U.degree < (X^s:ℂ[X]).degree := by rwa [degree_X_pow]
    rw [show V = X^s+U from rfl,degree_add_eq_left_of_degree_lt h,degree_X_pow]
  have hz : L s V = 0 := by unfold V;rw [L_add,he,add_neg_cancel]
  have h0 : V.eval 0 ≠ 0 := L_const (by rw [←hd,coeff_natDegree,hv.leadingCoeff]) hz
  have hp : (-(2*E s V)).degree < s := by
    rw [degree_neg,degree_lt_iff_coeff_zero]
    intro k hk
    have hm : (E s V).coeff k = 0 := (degree_lt_iff_coeff_zero _ _).mp (E_small hd.le) k hk
    rw [show (2:ℂ[X]) = C (2:ℂ) by rw [map_ofNat],coeff_C_mul,hm,mul_zero]
  obtain ⟨R,hr,hr'⟩ := L_onto hp
  exact ⟨V,R,hv,hd,hr,h0,hz,by rw [second,hr',neg_add_cancel]⟩

theorem unique (hv : V.Monic) (hd : V.natDegree = s) (hr : R.degree < s)
    (hv0 : V.eval 0 ≠ 0) (he : output V R = X^(2*s))
    (hu : U.Monic) (hl : U.natDegree = s) (hp : P.degree < s)
    (hu0 : U.eval 0 ≠ 0) (hf : output U P = X^(2*s)) :
    V = U ∧ R = P := by
  obtain ⟨hL,hR⟩ := equations hv hd he hv0
  obtain ⟨hL',hP⟩ := equations hu hl hf hu0
  have hdeg : (V-U).degree < s := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub]
    rcases hk.eq_or_lt with h|h
    · subst k
      rw [show V.coeff s = 1 by rw [←hd,coeff_natDegree,hv.leadingCoeff],
        show U.coeff s = 1 by rw [←hl,coeff_natDegree,hu.leadingCoeff],sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),coeff_eq_zero_of_natDegree_lt
      (hl.trans_lt h),sub_self]
  have hx := sub_eq_zero.mp (L_zero hdeg (by rw [L_sub,hL,hL',sub_self]))
  rw [second,hx] at hR
  rw [second] at hP
  exact ⟨hx,L_injective hr hp (add_right_cancel (hR.trans hP.symm))⟩

end XXZ.Step65.Det.Isotropic.Large

end

/-! Step 60 isotropic §1. Existence, uniqueness and simplicity of
the large-scale limit, prior to coupling to the rational equation. -/
noncomputable section
namespace XXZ.Step65.Det.Isotropic.Large
open Polynomial Finset
variable {s k : ℕ} {V R U P : ℂ[X]}

theorem high (hd : V.natDegree = s) (hr : R.degree < s) (hk : 2*s ≤ k+1) :
    (derivative R*V - R*derivative V).coeff k = 0 := by
  have hc := (degree_lt_iff_coeff_zero _ _).mp hr
  rw [coeff_sub,coeff_mul,coeff_mul]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  change (derivative R).coeff i * V.coeff j = R.coeff i * (derivative V).coeff j
  have he : i+j=k := mem_antidiagonal.mp hij
  rw [coeff_derivative,coeff_derivative]
  have h1 : R.coeff (i+1) * (i+1:ℂ) * V.coeff j = 0 := by
    rcases le_or_gt s (i+1) with h|h
    · rw [hc _ h,zero_mul,zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < j),mul_zero]
  rw [h1]
  rcases le_or_gt s i with h|h
  · rw [hc _ h,zero_mul]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < j+1),zero_mul,mul_zero]

theorem output_top (hv : V.Monic) (hd : V.natDegree = s) (hr : R.degree < s) :
    (output V R).coeff (2*s) = 1 := by
  let W := derivative R*V - R*derivative V
  have hl (k : ℕ) (hk : 2*s ≤ k) : (X * W).coeff k = 0 := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact high hd hr hk
  have ht : (V^2).natDegree = 2*s := by rw [natDegree_pow,hd]
  have he : (V^2).coeff (2*s) = 1 := by rw [←ht,coeff_natDegree,(hv.pow _).leadingCoeff]
  change (V^2+(1+X)*W).coeff (2*s) = 1
  have hz : W.coeff (2*s) = 0 := high hd hr (Nat.le_succ _)
  rw [add_mul,one_mul,coeff_add,he,coeff_add,hz,hl _ le_rfl,zero_add,add_zero]

structure Solution (s : ℕ) (V R : ℂ[X]) : Prop where
  monic : V.Monic
  degree : V.natDegree = s
  bound : R.degree < s
  constant : V.eval 0 ≠ 0
  equation : output V R = X^(2*s)

theorem exists_solution (s : ℕ) : ∃ V R, Solution s V R := by
  obtain ⟨V,R,hv,hd,hr,hc,hl,hq⟩ := triangular s
  refine ⟨V,R,hv,hd,hr,hc,?_⟩
  have he : E (2*s) (output V R) = 0 := by
    rw [eliminate,hq,hl,mul_zero,mul_zero,sub_zero]
  exact (E_only he).trans (by rw [output_top hv hd hr,map_one,one_mul])

theorem Solution.unique (h : Solution s V R) (h' : Solution s U P) :
    V = U ∧ R = P :=
  Large.unique h.monic h.degree h.bound h.constant h.equation
    h'.monic h'.degree h'.bound h'.constant h'.equation

theorem Solution.simple (h : Solution s V R)
    (hu : U.degree < s) (hp : P.degree < s) (hh : variation V R U P = 0) :
    U = 0 ∧ P = 0 := Large.simple h.monic h.degree h.equation h.constant hu hp hh

end XXZ.Step65.Det.Isotropic.Large

end
