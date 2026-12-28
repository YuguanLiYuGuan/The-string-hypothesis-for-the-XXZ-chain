import XXZ.PhaseThreeShapePairing
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! Step 40 §4.2. Scalarize the actual inversion relation of Step 14.
Write the result in Y=t/q, so the common low coefficients are those of
the product over y and 1+q²−y. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Step33 Step37 Step37.Reduce Polynomial Matrix Step61.Fixed.Comparison

private theorem coeff_scaled (p : ℂ[X]) (q : ℂ) (k : ℕ) :
    (p.comp (C q*X)).coeff k = q^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p t h g => rw [add_comp,coeff_add,h,g,coeff_add,mul_add]
  | monomial d t =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← C_pow,← mul_assoc,← C_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst_vars; ring
    · ring

private theorem coeff_read {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ[X])
    (k : ℕ) (c : ℂ) (hc : M.map (fun p => p.coeff k) = c • 1)
    (v : I → ℂ) (hv : v ≠ 0) (q : ℂ) (P : ℂ[X])
    (he : ∀ᶠ z in cofinite, M.map (evalRingHom (q*z)) *ᵥ v = P.eval z • v) :
    P.coeff k = q^k * c := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hv
  change v s ≠ 0 at hs
  have hp : P*C (v s) = ∑ j, (M s j).comp (C q*X) * C (v j) := by
    apply eq_of_infinite_eval_eq
    suffices h : ∀ᶠ z in cofinite, (P*C (v s)).eval z =
        (∑ j, (M s j).comp (C q*X) * C (v j)).eval z by
      simpa using (mem_cofinite.mp h).infinite_compl
    filter_upwards [he] with z hz
    simpa only [eval_mul,eval_C,eval_X,eval_finsetSum,eval_comp,Matrix.mulVec,
      dotProduct,Matrix.map_apply,coe_evalRingHom,Pi.smul_apply,smul_eq_mul]
      using (congrFun hz s).symm
  apply mul_right_cancel₀ hs
  rw [← coeff_mul_C,hp,finsetSum_coeff]
  simp only [coeff_mul_C,coeff_scaled,mul_assoc,← mul_sum]
  change q^k * (M.map (fun p => p.coeff k) *ᵥ v) s = _
  rw [hc,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]

private theorem reflect_eval {I : Type} [Fintype I] [DecidableEq I] (L : ℕ)
    (x : ℂ) (B : ℕ → Matrix I I ℂ) (z : ℂ) (hz : 1-x*z ≠ 0) :
    (backward L x B).map (evalRingHom z) =
      (1-x*z)^(2*L) • (forward L x B).map (evalRingHom (-z/(1-x*z))) := by
  let g := 1-x*z
  have h : g ≠ 0 := hz
  have hk : 1-x*(-z/g)+(-z/g)^2 = (1-x*z+z^2)/g^2 := by
    field_simp
    unfold g
    ring
  ext a b
  simp only [backward,forward,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,coe_evalRingHom,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_neg,
    eval_C,Reduce.kappa,eval_add,eval_sub,eval_one,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  change (-z*g)^j * (1-x*z+z^2)^(L-j) * B j a b =
    g^(2*L) * ((-z/g)^j * (1-x*(-z/g)+(-z/g)^2)^(L-j) * B j a b)
  have he : g^(2*L) = (g^j)^2 * (g^2)^(L-j) := by
    have hj' := mem_range.mp hj
    rw [← pow_mul,← pow_mul,← pow_add,show j*2 + 2*(L-j) = 2*L by omega]
  rw [hk,he,mul_pow,div_pow,div_pow]
  field_simp

variable {n H : ℕ} {q : ℂ}

/-- One common matrix expression for all eigenvalues at q. -/
private theorem inversion_matrix (n : ℕ) (hp : (‖q‖:ℂ) = q) (hne : q ≠ 0) (hs : ‖q‖ < 1) :
    ∃ B : ℕ → Sq n ℂ, IsInversion (2*n) (q+q⁻¹) B ∧
      ∀ z, (forward (2*n) (q+q⁻¹) B).map (evalRingHom z) =
        (transferPoly n).map (tr_ev (q+q⁻¹) z) := by
  let η := -Real.log ‖q‖
  have hη : 0 < η := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hne) hs)
  obtain ⟨B,hI,hB⟩ := exists_inversion (2*n) n hη
  have hq : Complex.exp (-(η:ℂ)) = q := by
    simp only [η,Complex.ofReal_neg,neg_neg,← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr hne),hp]
  have hx : 2 * Complex.cosh η = q + q⁻¹ := by
    rw [Complex.two_cosh,← hq,← Complex.exp_neg,neg_neg,add_comm]
  have hf := Matches.poly_eq (n:=n) (B:=B) hB hη
  rw [hx] at hf hI
  refine ⟨B,hI,fun z => ?_⟩
  rw [hf]
  ext a b
  simp only [sitePoly,Matrix.map_apply,coe_evalRingHom,eval_map,tr_ev_apply]

namespace Roots
variable (r : Roots n H) (w : Word n)

def mirror (i : ℕ) : ℂ[X] :=
  (∏ j, (1-C (r.all w j i)*X)) * ∏ j, (1-C (1+r.q.q i^2-r.all w j i)*X)

private theorem mirror_eval (hc : r.a w + r.b w = 2*(2*n)) (i : ℕ) (Y : ℂ)
    (hg : 1-(r.q.q i+(r.q.q i)⁻¹)*(r.q.q i*Y) ≠ 0) :
    let g := 1-(r.q.q i+(r.q.q i)⁻¹)*(r.q.q i*Y)
    scalar (r.τ i) w (r.q.q i * Y) * (g^(2*(2*n)) * scalar (r.τ i) w (-(r.q.q i * Y)/g)) =
      (C 4 * r.mirror w i).eval Y := by
  let g := 1-(r.q.q i+(r.q.q i)⁻¹)*(r.q.q i*Y)
  have he : g = 1-(1+r.q.q i^2)*Y := by
    have := r.q.ne i
    unfold g
    field_simp
    ring
  have hz : -(r.q.q i * Y)/g = r.q.q i * (-Y/g) := by ring
  have ht : g^(2*(2*n)) = ∏ _j : r.Index w, g := by simp [Index,hc]
  have hf : g^(2*(2*n)) * (∏ j, (1-r.all w j i*(-Y/g))) =
      ∏ j, (1-(1+r.q.q i^2-r.all w j i)*Y) := by
    rw [ht,← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have h : g ≠ 0 := hg
    field_simp
    rw [he]
    ring
  dsimp only
  change scalar _ _ _ * (g^_ * scalar _ _ (-(r.q.q i * Y)/g)) = _
  rw [hz,r.all_factor,r.all_factor,mul_left_comm (g^_) 2,hf]
  simp only [mirror,eval_mul,eval_C,eval_prod,eval_sub,eval_X,eval_one]
  ring

theorem mirror_coeff (hq : ∀ i, ‖r.q.q i‖ < 1)
    (hc : ∀ w, r.a w + r.b w = 2*(2*n)) (i k : ℕ) (hk : k < 2*(2*n))
    (v : Word n) : (r.mirror w i).coeff k = (r.mirror v i).coeff k := by
  obtain ⟨B,hB,hf⟩ := inversion_matrix n (r.positive i) (r.q.ne i) (hq i)
  obtain ⟨c,hc'⟩ := hB k hk
  let x := r.q.q i+(r.q.q i)⁻¹
  let M := backward (2*n) x B * forward (2*n) x B
  obtain ⟨V,hV⟩ := r.joint i
  have hv (s : Word n) (z : ℂ) :
      (forward (2*n) x B).map (evalRingHom z) *ᵥ V s =
      scalar (r.τ i) s z • V s := by
    rw [hf]
    simp only [← opC_sum,sum_mulVec,smul_mulVec,hV,smul_smul,← Finset.sum_smul,scalar]
  have he (s : Word n) : (C 4 * r.mirror s i).coeff k = r.q.q i ^ k * c := by
    apply coeff_read M k c hc' (V s) (V.ne_zero s)
    filter_upwards [eventually_cofinite_ne (x * r.q.q i)⁻¹] with Y hY
    have h : 1-x*(r.q.q i*Y) ≠ 0 := by
      intro h
      rw [← mul_assoc] at h
      exact hY (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
    unfold M
    rw [Matrix.map_mul,reflect_eval _ _ _ _ h,← mulVec_mulVec,
      hv,Matrix.mulVec_smul,Matrix.smul_mulVec,hv,smul_smul,smul_smul,mul_assoc]
    exact congrArg (· • V s) (r.mirror_eval s (hc s) i Y h)
  have hu := (he w).trans (he v).symm
  rw [coeff_C_mul,coeff_C_mul] at hu
  exact mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) hu

end Roots
end XXZ.Step42.Shape

/-! Step 40 (3) via Mathlib's Newton identities. Comparing two rows
avoids choosing a particular formula for the common right hand side. -/
namespace XXZ.Step42.Shape

open Step33 Polynomial
variable {I J : Type} [Fintype I] [Fintype J]

def generating (f : I → ℂ) : ℂ[X] := ∏ i, (1+C (f i)*X)

theorem coeff_generating (f : I → ℂ) (k : ℕ) :
    (generating f).coeff k = MvPolynomial.eval f (MvPolynomial.esymm I ℂ k) := by
  classical
  simp only [generating,prod_one_add,finsetSum_coeff,prod_mul_distrib,prod_const,
    MvPolynomial.esymm,map_sum,map_prod,MvPolynomial.eval_X]
  rw [powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [← map_prod,coeff_C_mul_X_pow]
  simp [eq_comm]

private theorem newton (f : I → ℂ) (k : ℕ) (hk : 0 < k) :
    (∑ i, f i^k) = (-1:ℂ)^(k+1) * k * (generating f).coeff k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1:ℂ)^a.1 * (generating f).coeff a.1 * ∑ i, f i^a.2 := by
  have h := congrArg (MvPolynomial.eval f) (MvPolynomial.psum_eq_mul_esymm_sub_sum I ℂ k hk)
  simpa only [MvPolynomial.psum,map_sub,map_neg,map_mul,map_pow,map_one,map_natCast,
    map_sum,MvPolynomial.eval_X,coeff_generating] using h

theorem sums_eq (f : I → ℂ) (g : J → ℂ) (hc : Fintype.card I = Fintype.card J)
    (k : ℕ) (he : ∀ j ≤ k, (generating f).coeff j = (generating g).coeff j) :
    (∑ i, f i^k) = ∑ i, g i^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp [hc]
    rw [newton f k hk,newton g k hk,he k le_rfl]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
    have hs : a.1+a.2 = k := mem_antidiagonal.mp h₁
    have hp : 0 < a.1 := h₂.1
    rw [he _ (by omega),ih a.2 (by omega) (fun j hj => he j (by omega))]

theorem translate_sums (f : I → ℂ) (g : J → ℂ) (k : ℕ) (c : ℂ)
    (h : ∀ j ≤ k, (∑ i, f i^j) = ∑ i, g i^j) :
    (∑ i, (f i+c)^k) = ∑ i, (g i+c)^k := by
  simp only [add_pow]
  rw [sum_comm,sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul,← sum_mul,← sum_mul,← sum_mul,h _ (Nat.lt_succ_iff.mp (mem_range.mp hj))]

namespace Roots
variable {n H : ℕ} (r : Roots n H)

def reflected (w : Word n) (i : ℕ) : r.Index w ⊕ r.Index w → ℂ :=
  Sum.elim (fun j => -r.all w j i) (fun j => -(1+r.q.q i^2-r.all w j i))

theorem reflected_eq (w : Word n) (i : ℕ) :
    generating (r.reflected w i) = r.mirror w i := by
  rw [generating,Fintype.prod_sum_type,mirror]
  simp only [reflected,Sum.elim_inl,Sum.elim_inr,map_neg,neg_mul,sub_eq_add_neg]

def beta (q : ℂ) := (1+q^2)/2

theorem reflected_sum (w : Word n) (i k : ℕ) :
    (∑ j, (r.reflected w i j + beta (r.q.q i))^(2*k)) =
      2 * ∑ j, (r.all w j i - beta (r.q.q i))^(2*k) := by
  rw [Fintype.sum_sum_type]
  conv_rhs => rw [two_mul]
  simp only [reflected,Sum.elim_inl,Sum.elim_inr]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [show -r.all w j i + beta (r.q.q i) = -(r.all w j i - beta (r.q.q i)) by ring,
      pow_mul,neg_sq,pow_mul]
  · refine sum_congr rfl fun j _ => ?_
    unfold beta
    congr 1
    ring

theorem centered_eq (hq : ∀ i, ‖r.q.q i‖ < 1)
    (hc : ∀ w, r.a w + r.b w = 2*(2*n)) (i k : ℕ) (hk : k < 2*n)
    (w v : Word n) :
    (∑ j, (r.all w j i - beta (r.q.q i))^(2*k)) =
      ∑ j, (r.all v j i - beta (r.q.q i))^(2*k) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← r.reflected_sum,← r.reflected_sum]
  apply translate_sums
  intro j hj
  apply sums_eq
  · simp [Index,hc]
  intro d hd
  rw [r.reflected_eq,r.reflected_eq]
  exact r.mirror_coeff w hq hc i d (by omega) v

end Roots
end XXZ.Step42.Shape

/-! The polynomial f_k(s,q) of Step 40 (3) and the endpoint variables
of Step 42 (6), on the actual three groups of roots. -/
namespace XXZ.Step42.Shape

open Step33 Polynomial Asymptotics

namespace Roots

def moment (q s : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => s - 2*beta q
  | k+2 => (s-2*beta q)*moment q s (k+1) - (q^2-beta q*s+beta q^2)*moment q s k

theorem moment_eval {q a b : ℂ} (h : a*b = q^2) (k : ℕ) :
    moment q (a+b) k = (a-beta q)^k + (b-beta q)^k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [moment]; ring
    | 1 => simp [moment]; ring
    | k+2 =>
      rw [moment,ih (k+1) (by omega),ih k (by omega),← h]
      simp only [pow_succ]
      ring

theorem moment_origin (s : ℂ) (k : ℕ) :
    moment 0 s (2*k) = (s-1/2)^(2*k) + (1/4)^k := by
  have h := moment_eval (q:=0) (a:=s) (b:=0) (by simp) (2*k)
  rw [add_zero,pow_mul (0-beta 0),show (0-beta 0)^2 = (1/4:ℂ) by norm_num [beta],
    show beta 0 = 1/2 by norm_num [beta]] at h
  exact h

private theorem paired_moment {I J : Type} [Fintype I] [Fintype J]
    (q : ℂ) (f : I → ℂ) (s : J → ℂ) (hc : Fintype.card I = Fintype.card J * 2)
    (he : ∀ Y, ∏ i, (1-f i*Y) = ∏ j, quad q (s j) Y) (k : ℕ) :
    (∑ j, moment q (s j) k) = ∑ i, (f i-beta q)^k := by
  choose d hd using fun j => IsAlgClosed.exists_pow_nat_eq (s j ^ 2 - 4*q^2) (by decide : 0 < 2)
  let g (j : J × Bool) := if j.2 then (s j.1+d j.1)/2 else (s j.1-d j.1)/2
  have hm (j) : g (j,true) * g (j,false) = q^2 := by
    simp only [g,ite_true,Bool.false_eq_true,ite_false]
    linear_combination -hd j / 4
  have hs (j) : g (j,true) + g (j,false) = s j := by
    simp only [g,ite_true,Bool.false_eq_true,ite_false]
    ring
  obtain ⟨e,he'⟩ := match_products f g
    (by rw [Fintype.card_prod,Fintype.card_bool]; exact hc) (fun Y => by
      rw [he,Fintype.prod_prod_type]
      refine prod_congr rfl fun j _ => ?_
      rw [Fintype.prod_bool,quad,← hm j,← hs j]
      ring)
  calc
    _ = ∑ x : J × Bool, (g x-beta q)^k := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool,← hs j,moment_eval (hm j)]
    _ = _ := by
      rw [← Equiv.sum_comp e (fun x => (g x-beta q)^k)]
      exact sum_congr rfl fun i _ => by rw [he']

namespace Groups
variable {n H : ℕ} {r : Roots n H} {w : Word n} (G : r.Groups w)

abbrev Indices := r.Main w ⊕ Fin G.d

def vals (i : ℕ) : G.Indices → ℂ :=
  Sum.elim (Sum.elim (fun j => r.first w j i) (fun _ => r.center w G.m i)) (fun j => G.last j i)

theorem card_indices : Fintype.card G.Indices = 2*n := by
  simp only [Indices,Main,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  exact G.card

theorem factors : ∀ᶠ i in atTop, ∀ Y, scalar (r.τ i) w (r.q.q i * Y) =
    2 * ∏ j, quad (r.q.q i) (G.vals i j) Y := by
  filter_upwards [G.factor] with i h Y
  rw [h,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι:=Unit)]
  rfl

theorem sum_moments (hc : r.a w + r.b w = 2*(2*n)) :
    ∀ᶠ i in atTop, ∀ k : ℕ,
      (∑ j, moment (r.q.q i) (G.vals i j) k) =
        ∑ j, (r.all w j i-beta (r.q.q i))^k := by
  filter_upwards [G.factors] with i hi k
  apply paired_moment
  · simp only [G.card_indices,Index,Fintype.card_sum,Fintype.card_fin,hc]
    omega
  intro Y
  exact mul_left_cancel₀ two_ne_zero ((r.all_factor w i Y).symm.trans (hi Y))

theorem common_moments (hq : ∀ i, ‖r.q.q i‖ < 1)
    (hc : ∀ v, r.a v + r.b v = 2*(2*n)) {v : Word n} (K : r.Groups v) :
    ∀ᶠ i in atTop, ∀ k : ℕ, k < 2*n →
      (∑ j, moment (r.q.q i) (G.vals i j) (2*k)) =
        ∑ j, moment (r.q.q i) (K.vals i j) (2*k) := by
  filter_upwards [G.sum_moments (hc w),K.sum_moments (hc v)] with i h h' k hk
  rw [h,h']
  exact r.centered_eq hq hc i k hk w v

def middleOffset (i : ℕ) := r.center w G.m i - 1/2

def tail (j : Fin G.d) (i : ℕ) :=
  G.last j i * (G.last j i - 1 - r.q.q i^2)

def endpoint (i : ℕ) := (∏ j, r.x w j i) * ∏ j, G.tail j i

theorem middleOffset_bound (hn : 2 ≤ n) : Bound r.q G.middleOffset 1 :=
  r.center_bound w hn G.hm

theorem tail_bound (j : Fin G.d) : Bound r.q (G.tail j) 1 := by
  have h := G.last_bound j
  have hq : Bound r.q (fun i => r.q.q i ^ 2) 0 :=
    (Scaled.zero r.q (r.q.limit.pow 2)).bound
  have he : Bound r.q (fun i => G.last j i - 1 - r.q.q i ^ 2) 0 :=
    IsBigO.sub (IsBigO.sub (h.mono zero_le_one) (Bound.const _ 1)) hq
  simpa only [add_zero] using! h.mul he

theorem endpoint_bound (hn : 2 ≤ n) : Bound r.q G.endpoint 1 := by
  have h := Bound.prod univ (r.x w) (fun _ => (1:ℝ)) (fun j _ =>
    (r.scaled_x w j).bound.mono (r.one_le hn w j))
  have g := Bound.prod univ G.tail (fun _ => (1:ℝ)) (fun j _ => G.tail_bound j)
  apply (h.mul g).mono
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact_mod_cast (by have := G.card; omega : 1 ≤ r.a w + G.d)

end Groups
end Roots
end XXZ.Step42.Shape

/-! The normalized coefficient products used as the input columns of
step 42 are actual coefficients of the paired factors. -/
namespace XXZ.Step42.Shape

open Polynomial Step33 Step37 Step61.Fixed.Comparison

variable {n H : ℕ} {q : ℂ} {τ : Word n → ℕ → ℂ}

private theorem zero_above (h : Joint q τ) (w : Word n) {k : ℕ} (hk : 2*(2*n) < k) :
    τ w k = 0 := by
  have ho : opC n k q = 0 := by
    ext a b
    have he := coeff_eq_zero_of_natDegree_lt ((transfer_degree a b).trans_lt hk)
    simp [opC,transferCoeff,he]
  obtain ⟨v,hv⟩ := h
  have he := hv w k
  rw [ho,Matrix.zero_mulVec] at he
  exact (smul_eq_zero.mp he.symm).resolve_right (v.ne_zero w)

namespace Roots.Groups
variable {r : Roots n H} {w : Word n} (G : r.Groups w)

def normalized (i : ℕ) : ℂ[X] :=
  C 2 * ∏ j, (1-C (G.vals i j)*X+C (r.q.q i^2)*X^2)

theorem normalized_coeff : ∀ᶠ i in atTop, ∀ k,
    (G.normalized i).coeff k = r.q.q i ^ k * r.τ i w k := by
  filter_upwards [G.factors] with i hi
  have hp : G.normalized i = ∑ j ∈ Finset.range (2*(2*n)+1), C (r.q.q i^j*r.τ i w j) * X^j := by
    apply eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono ?_
    intro Y _
    change eval Y _ = eval Y _
    simp only [normalized,eval_mul,eval_C,eval_X,eval_prod,eval_one,eval_add,eval_sub,
      eval_pow,eval_finsetSum]
    rw [show (∏ j, (1-G.vals i j*Y+(r.q.q i)^2*Y^2)) =
          (∏ j, quad (r.q.q i) (G.vals i j) Y) from rfl,← hi,scalar]
    exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
  intro k
  rw [hp,finsetSum_coeff]
  by_cases hk : k ≤ 2*(2*n)
  · rw [sum_eq_single k]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]
    · exact fun h => (h (mem_range.mpr (Nat.lt_succ_iff.mpr hk))).elim
  · rw [zero_above (r.joint i) w (lt_of_not_ge hk),mul_zero]
    refine sum_eq_zero fun j hj => ?_
    rw [coeff_C_mul_X_pow]
    split
    · have := mem_range.mp hj
      omega
    · rfl

def observable (l : List ℕ) (i : ℕ) : ℂ := (l.map (G.normalized i).coeff).prod

theorem observable_eq : ∀ᶠ i in atTop, ∀ l : List ℕ, G.observable l i =
    r.q.q i ^ l.sum * (l.map (r.τ i w)).prod := by
  filter_upwards [G.normalized_coeff] with i hi l
  unfold observable
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,hi,ih,List.sum_cons,pow_add,List.map_cons,List.prod_cons]
    ring

end Roots.Groups
end XXZ.Step42.Shape

/-! The only algebraic spanning condition required from (6). A fixed
coefficient per column filling is enough, since taking the indicator
of weak row monotonicity gives the semistandard tableau expansion. -/
namespace XXZ.Step42.Shape

open Step33 Step37 Step22 Arithmetic Arithmetic.Near

abbrev Weights (L : ℕ) :=
  Finset (Fin L) → ∀ a : ℕ, (Fin L → Finset (Fin a)) → ℂ

variable {n H : ℕ} {r : Roots n H}

namespace Roots.Groups
variable {w : Word n} (G : r.Groups w)

def term (W : Weights (2*n)) (u : Label (2*n) H) (i : ℕ) : ℂ :=
  (∑ T ∈ fillings u.1 (r.a w), W u.1 (r.a w) T * ∏ j, r.x w j i ^ count T j) *
    G.endpoint i ^ u.2.1.val * G.middleOffset i ^ u.2.2.val

theorem term_entry (hn : 2 ≤ n) (W : Weights (2*n)) (u : Label (2*n) H) :
    Entry r.q u.1 (r.x w) (G.term W u) := by
  refine ⟨fun T i => W u.1 (r.a w) T * G.endpoint i ^ u.2.1.val *
    G.middleOffset i ^ u.2.2.val,fun T _ => ?_,?_⟩
  · have he := (G.endpoint_bound hn).pow u.2.1.val
    have hb := (G.middleOffset_bound hn).pow u.2.2.val
    exact (((Bound.const r.q _).mul he).mul hb).mono (by positivity)
  filter_upwards with i
  rw [term,sum_mul,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Roots.Groups

def Approximates (G : ∀ w, r.Groups w) (W : Weights (2*n)) (l : List ℕ) : Prop :=
  ∃ c : Label (2*n) H → ℕ → ℂ, (∀ u, Bound r.q (c u) 0) ∧
    ∀ w, Bound r.q (fun i => (G w).observable l i - ∑ u, c u i * (G w).term W u i)
      ((H+3:ℝ)*lengthR n^2)

theorem columns_of_approx (hn : 2 ≤ n) (G : ∀ w, r.Groups w) (W : Weights (2*n))
    (l : WordIndex n → List ℕ) (h : ∀ k, Approximates G W (l k)) :
    Nonempty (Columns r l) := by
  classical
  choose c hc he using fun k : Word n => h (number n k)
  let R (k w : Word n) (i : ℕ) :=
    (G w).observable (l (number n k)) i - ∑ u, c k u i * (G w).term W u i
  let F (t : Tag n H) (w : Word n) := Sum.elim
    (fun u => (G w).term W u) (fun k => R k w) t
  let A (k : Word n) (t : Tag n H) := Sum.elim
    (c k) (fun v _ => if v = k then (1:ℂ) else 0) t
  refine ⟨⟨F,fun u w => (G w).term_entry hn W u,he,A,?_,?_⟩⟩
  · rintro k (u|v)
    · exact hc k u
    · exact Bound.const _ _
  filter_upwards [eventually_all.mpr fun w => (G w).observable_eq] with i hi w k
  rw [Fintype.sum_sum_type]
  simp only [A,F,Sum.elim_inl,Sum.elim_inr,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  unfold R
  rw [hi,matrix,Matrix.of_apply]
  ring

/-- The column estimate needs one common coefficient family across rows
for each product. Arbitrary bounded coefficients are permitted. -/
def GroupInput : Prop :=
  ∀ H : ℕ, ∀ᶠ n in atTop, ∀ r : Roots n H,
    (∀ i, ‖r.q.q i‖ < 1) → (∀ w, r.a w + r.b w = 2*(2*n)) →
    ∀ G : ∀ w, r.Groups w, ∃ W : Weights (2*n),
      ∀ l : List ℕ, l.length ≤ 2*n → Approximates G W l

theorem GroupInput.columns (h : GroupInput) : ColumnInput := by
  intro H
  filter_upwards [h H,eventually_ge_atTop 2] with n hd hn
  intro r hq hr l hl
  let G (w : Word n) := Classical.choice (r.groups w hn hq (hr w))
  obtain ⟨W,hW⟩ := hd r hq hr G
  exact columns_of_approx hn G W l fun k => hW _ (hl.length k)

theorem GroupInput.loss (h : GroupInput) : Loss increment := h.columns.loss

end XXZ.Step42.Shape
