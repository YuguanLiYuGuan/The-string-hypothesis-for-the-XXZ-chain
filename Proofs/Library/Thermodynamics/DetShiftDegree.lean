import XXZ.PhaseFourDetShiftAnalytic

/-! Step 60 isotropic §2. Degree bounds on both residuals.
For a polynomial of degree d reduced modulo W² - s W + t,
the constant term has degree ≤ d and the coefficient of W
has degree at most d-1. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Det.Isotropic.Shift
open Step37.FcWronskian
variable {s t P Q U V R : ℂ[X]} {n m : ℕ}

structure Args (s t : ℂ[X]) : Prop where
  linear : s.degree ≤ 1
  quadratic : t.IsMonicOfDegree 2

def Bound (s t : ℂ[X]) (n : ℕ) (P : ℂ[X]) : Prop :=
  (atRoot s t P).re.degree ≤ n ∧ (atRoot s t P).im.degree + 1 ≤ n

theorem Bound.add (hp : Bound s t n P) (hq : Bound s t n Q) : Bound s t n (P+Q) := by
  simp only [Bound,map_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  exact ⟨(degree_add_le _ _).trans (max_le hp.1 hq.1),
    (add_le_add_left (degree_add_le _ _) _).trans (by rw [←max_add_add_right];exact max_le hp.2 hq.2)⟩

theorem Args.shift (h : Args s t) (hp : Bound s t n P) : Bound s t (n+1) (X*P) := by
  simp only [Bound,map_mul,atRoot_X,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    zero_mul,one_mul,mul_one,zero_add,neg_mul,degree_neg,Nat.cast_add,Nat.cast_one]
  have ht : t.degree = 2 := by rw [degree_eq_natDegree h.quadratic.2.ne_zero,h.quadratic.1];norm_num
  constructor
  · rw [degree_mul,ht,add_comm,show (2:WithBot ℕ) = 1+1 by norm_num,←add_assoc]
    exact add_le_add_left hp.2 _
  apply add_le_add_left
  refine (degree_add_le _ _).trans (max_le hp.1 ?_)
  rw [degree_mul,add_comm]
  exact (add_le_add_right h.linear _).trans hp.2

theorem Args.bound (h : Args s t) (hd : P.natDegree ≤ n) : Bound s t n P := by
  have hk : ∀ i : ℕ, Bound s t i (C (P.coeff i)*X^i) := by
    have he (i : ℕ) (a : ℂ) : Bound s t i (C a*X^i) := by
      induction i with
      | zero =>
        rw [pow_zero,mul_one]
        simp only [Bound,atRoot_C,Nat.cast_zero]
        exact ⟨degree_C_le,by simp⟩
      | succ i ih =>
        rw [pow_succ',mul_left_comm]
        exact h.shift ih
    exact fun i => he i _
  rw [P.as_sum_support_C_mul_X_pow]
  have hh : ∀ S : Finset ℕ, S ⊆ P.support → Bound s t n (∑ i ∈ S, C (P.coeff i)*X^i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [Bound]
    | @insert i S hi ih =>
      intro hs
      have he : (i:WithBot ℕ) ≤ n := by
        exact_mod_cast (le_natDegree_of_mem_supp i (hs (mem_insert_self _ _))).trans hd
      rw [sum_insert hi]
      exact Bound.add ⟨(hk i).1.trans he,(hk i).2.trans he⟩
        (ih (Subset.trans (subset_insert _ _) hs))
  exact hh _ (Subset.refl _)

theorem Args.diff_degree (h : Args s t) (hp : P.degree < m) (hu : U.natDegree ≤ m) :
    (diff s t P U).degree + 1 < ((2*m:ℕ):WithBot ℕ) := by
  by_cases hz : P = 0
  · simp only [diff,hz,map_zero,QuadraticAlgebra.im_zero,QuadraticAlgebra.re_zero,
      zero_mul,sub_zero,degree_zero,WithBot.bot_add]
    exact WithBot.bot_lt_coe _
  have hk := h.bound (le_refl P.natDegree)
  have ht := h.bound hu
  have hl : P.natDegree < m := by rw [degree_eq_natDegree hz] at hp;exact_mod_cast hp
  apply lt_of_le_of_lt _ (show (P.natDegree:WithBot ℕ)+m < ((2*m:ℕ):WithBot ℕ) by
    exact_mod_cast (by omega : P.natDegree+m < 2*m))
  unfold diff
  dsimp only
  apply (add_le_add_left (degree_sub_le _ _) _).trans
  rw [←max_add_add_right,degree_mul,degree_mul,add_right_comm]
  exact max_le (add_le_add hk.2 ht.1) (by rw [add_assoc];exact add_le_add hk.1 ht.2)

theorem monic_add (hp : P.IsMonicOfDegree n) (hq : Q.degree < n) :
    (P+Q).IsMonicOfDegree n := by
  have he : Q.degree < P.degree := by rwa [degree_eq_natDegree hp.2.ne_zero,hp.1]
  have hm := hp.2.add_of_left he
  exact ⟨natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt he).trans
      (by rw [degree_eq_natDegree hp.2.ne_zero,hp.1])),hm⟩

theorem Args.linear_norm (h : Args s t) (c : ℂ) :
    (norm s t (X-C c)).IsMonicOfDegree 2 := by
  have he : norm s t (X-C c) = t + (C c^2 - C c*s) := by
    simp only [norm,map_sub,atRoot_X,atRoot_C,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
    ring
  rw [he]
  apply monic_add h.quadratic
  apply (degree_sub_le _ _).trans_lt
  rw [←map_pow,degree_mul]
  apply max_lt
  · exact degree_C_le.trans_lt (by norm_num)
  have hl := add_le_add (degree_C_le (a:=c)) h.linear
  rw [zero_add] at hl
  exact hl.trans_lt (by norm_num)

theorem Args.monic_norm (h : Args s t) (hu : U.IsMonicOfDegree m) :
    (norm s t U).IsMonicOfDegree (2*m) := by
  have he : ∀ S : Multiset ℂ,
      (norm s t (S.map (fun a => X-C a)).prod).IsMonicOfDegree (2*S.card) := by
    intro S
    induction S using Multiset.induction_on with
    | empty =>
      simp [norm,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    | cons c S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,
        show 2*(S.card+1) = 2 + 2*S.card by omega]
      exact (h.linear_norm c).mul ih
  have hx := he U.roots
  rw [←(IsAlgClosed.splits _).eq_prod_roots_of_monic hu.2,
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm,hu.1] at hx
  exact hx

theorem args (z : ℂ) : Args (argSum z) (argProd z) := by
  constructor
  · apply degree_le_of_natDegree_le
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
      (by rw [natDegree_C];exact Nat.zero_le _)
  exact ⟨by rw [argProd,natDegree_pow,natDegree_X_sub_C,mul_one],
    (monic_X_sub_C _).pow _⟩

theorem scaled_args (z : ℂ) : Args (scaledSum z) (scaledProd z) := by
  constructor
  · apply degree_le_of_natDegree_le
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
      (by rw [natDegree_C];exact Nat.zero_le _)
  exact ⟨by rw [scaledProd,natDegree_pow,natDegree_X_sub_C,mul_one],
    (monic_X_sub_C _).pow _⟩

theorem A_monic (z : ℂ) (hv : V.IsMonicOfDegree n) (hr : R.degree < n) :
    (A z V R).IsMonicOfDegree (2*n) := by
  apply monic_add ((args _).monic_norm hv)
  rw [degree_mul,add_comm]
  have hl : (1+X : ℂ[X]).degree ≤ 1 :=
    (degree_add_le _ _).trans (max_le (by simp) degree_X.le)
  exact (add_le_add_right hl _).trans_lt ((args _).diff_degree hr hv.1.le)


theorem Args.norm_degree (h : Args s t) (hv : V.natDegree ≤ n) :
    (norm s t V).degree ≤ ((2*n:ℕ):WithBot ℕ) := by
  have he := h.bound hv
  have ht : t.degree = 1+1 := by rw [degree_eq_natDegree h.quadratic.2.ne_zero,h.quadratic.1];norm_num
  simp only [norm,sq]
  rw [two_mul,Nat.cast_add]
  apply (degree_add_le _ _).trans
  apply max_le
  · apply (degree_add_le _ _).trans
    rw [degree_mul,degree_mul,degree_mul,degree_mul,ht]
    apply max_le
    · have hh := add_le_add he.2 he.2
      convert hh using 1
      ac_rfl
    · apply add_le_add _ he.1
      rw [add_comm]
      exact (add_le_add_right h.linear _).trans he.2
  rw [degree_mul]
  exact add_le_add he.1 he.1

theorem K_degree (z : ℂ) (hm : m ≤ n) (hv : V.natDegree ≤ n-m)
    (hp : P.degree < m) (hu : U.natDegree ≤ m) :
    (K z U P V).degree < ((2*n:ℕ):WithBot ℕ) := by
  have hd : (down (z^2)).natDegree ≤ 1 := (natDegree_C_mul_le ..).trans natDegree_X_le
  have hs : (1+down (z^2)).degree ≤ 1 :=
    (degree_add_le _ _).trans (max_le (by simp) (degree_le_of_natDegree_le hd))
  have hg : (G z (V.comp (down (z^2)))).degree ≤ ((2*(n-m):ℕ):WithBot ℕ) := by
    apply (scaled_args z).norm_degree
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hv hd).trans (by simp)
  have ht := (scaled_args z).diff_degree hp hu
  rw [K,degree_mul,degree_mul,add_comm,←add_assoc,
    show 2*n = 2*m+2*(n-m) by omega,Nat.cast_add]
  have hh := ((add_le_add_right hs _).trans_lt ht)
  exact (add_le_add_right hg _).trans_lt
    (WithBot.add_lt_add_of_lt_of_le (WithBot.natCast_ne_bot _) hh le_rfl)

end XXZ.Step65.Det.Isotropic.Shift
