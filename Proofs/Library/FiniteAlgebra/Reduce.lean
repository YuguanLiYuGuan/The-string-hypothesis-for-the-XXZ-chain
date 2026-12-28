import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The upper degree bound of step14_degree.md and measure.tex, §A complementary
upper bound.  Write the crossing polynomial about cosh η.  After normalization
the j-th term has the factor t^j κ^(L-j).  At the opposite spectral parameter
the same coefficient occurs with (-t(1-xt))^j κ^(L-j).  In their product the
term with two copies of coefficient j is the unique term of largest weight at
degree 2j.  We only need a bound on the length of the spanning products. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step37.Reduce
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def kappa (x : ℂ) : ℂ[X] := 1 - C x * X + X ^ 2

def forward (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) : Matrix ι ι ℂ[X] :=
  ∑ j ∈ range (L+1), (X^j * kappa x ^ (L-j)) • (B j).map C

def backward (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) : Matrix ι ι ℂ[X] :=
  ∑ j ∈ range (L+1), ((-X * (1-C x*X))^j * kappa x ^ (L-j)) • (B j).map C

def IsInversion (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) : Prop :=
  ∀ k : ℕ, k < 2*L → ∃ c : ℂ,
    (backward L x B * forward L x B).map (fun p => p.coeff k) = c • (1 : Matrix ι ι ℂ)

def shortSpan (L d : ℕ) (A : ℕ → Matrix ι ι ℂ) : Submodule ℂ (Matrix ι ι ℂ) :=
  Submodule.span ℂ {P | ∃ l : List ℕ, l.length ≤ d ∧
    (∀ i ∈ l, i ≤ L) ∧ P = (l.map A).prod}

variable {L : ℕ} {x : ℂ} {B A : ℕ → Matrix ι ι ℂ}

theorem isInversion_of_dvd (q : ℂ[X])
    (h : ∀ s t, X^(2*L) ∣ ((backward L x B * forward L x B) - q • 1) s t) :
    IsInversion L x B := by
  intro k hk
  refine ⟨q.coeff k, ?_⟩
  ext s t
  obtain ⟨p,hp⟩ := h s t
  have he := congrArg (fun r : ℂ[X] => r.coeff k) hp
  simp only [Matrix.sub_apply, coeff_sub, coeff_X_pow_mul', ite_eq_right (not_le.mpr hk),
    sub_eq_zero] at he
  rw [Matrix.map_apply, he]
  by_cases hs : s = t <;> simp [hs]

private def factor (L : ℕ) (x : ℂ) (i j : ℕ) : ℂ[X] :=
  ((-X * (1-C x*X))^i * kappa x ^ (L-i)) * (X^j * kappa x ^ (L-j))

private theorem factor_eq (L : ℕ) (x : ℂ) (i j : ℕ) :
    factor L x i j = X^(i+j) *
      ((-(1-C x*X))^i * kappa x ^ (L-i) * kappa x ^ (L-j)) := by
  unfold factor
  rw [show (-X * (1-C x*X)) = X * (-(1-C x*X)) by ring, mul_pow, pow_add]
  ring

private theorem factor_self (L : ℕ) (x : ℂ) (j : ℕ) :
    (factor L x j j).coeff (2*j) = (-1:ℂ)^j := by
  rw [factor_eq, two_mul, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  simp [kappa]

omit [DecidableEq ι] in
private theorem coeff_product (L : ℕ) (x : ℂ) (B : ℕ → Matrix ι ι ℂ) (k : ℕ) :
    (backward L x B * forward L x B).map (fun p => p.coeff k) =
      ∑ ij ∈ (range (L+1)) ×ˢ (range (L+1)),
        (factor L x ij.1 ij.2).coeff k • (B ij.1 * B ij.2) := by
  rw [Finset.sum_product]
  unfold backward forward
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.map_mul, smul_smul]
  ext s t
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    finsetSum_coeff, coeff_mul_C, factor]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (X^j * kappa x ^ (L-j))]

/-- A use of the inversion relation inside a product. It suffices to check
the other pairs with indices summing to at most twice j. -/
theorem IsInversion.square_mem (h : IsInversion L x B)
    {j : ℕ} (hj : j < L) (S : Submodule ℂ (Matrix ι ι ℂ))
    (P : Matrix ι ι ℂ) (hp : P ∈ S)
    (hm : ∀ i k, i ≤ L → k ≤ L → i+k ≤ 2*j → (i,k) ≠ (j,j) → B i * B k * P ∈ S) :
    B j * B j * P ∈ S := by
  let I := (range (L+1)) ×ˢ (range (L+1))
  let f := fun ik : ℕ × ℕ => (factor L x ik.1 ik.2).coeff (2*j) • (B ik.1 * B ik.2 * P)
  have hj' : (j,j) ∈ I := by simp [I, hj.le]
  have hsum : (∑ ik ∈ I, f ik) ∈ S := by
    obtain ⟨c,hc⟩ := h (2*j) (by omega)
    rw [coeff_product] at hc
    have he := congrArg (fun M => M * P) hc
    simp only [Matrix.sum_mul, Matrix.smul_mul, one_mul] at he
    exact he.symm ▸ S.smul_mem c hp
  have hother : (∑ ik ∈ I.erase (j,j), f ik) ∈ S := by
    apply S.sum_mem
    rintro ⟨i,k⟩ hik
    obtain ⟨hne,hik⟩ := mem_erase.mp hik
    simp only [I, mem_product, mem_range, Nat.lt_succ_iff] at hik
    by_cases ht : i+k ≤ 2*j
    · exact S.smul_mem _ (hm i k hik.1 hik.2 ht hne)
    · simp [f, factor_eq, coeff_X_pow_mul', ht]
  rw [← add_sum_erase _ _ hj'] at hsum
  have hmain : f (j,j) ∈ S := by simpa only [add_sub_cancel_right] using S.sub_mem hsum hother
  dsimp only [f] at hmain
  rw [factor_self] at hmain
  exact (S.smul_mem_iff (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).mp hmain

/-! Adding one to each weight lets the induction delete even an index zero.
The comparison between pairs is unchanged. -/
def weight (L i : ℕ) := i * (2*L-i) + 1

theorem weight_lt {i k j L : ℕ} (hj : j < L)
    (hi : i ≤ L) (hk : k ≤ L) (hs : i+k ≤ 2*j) (hne : (i,k) ≠ (j,j)) :
    weight L i + weight L k < weight L j + weight L j := by
  have hq : 0 < ((i:ℤ)-j)^2 + ((k:ℤ)-j)^2 := by
    by_cases he : i = j
    · have hne' : k ≠ j := fun eq => hne (Prod.ext he eq)
      have hk' : (k:ℤ) ≠ j := by omega
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk'))
    · have hi' : (i:ℤ) ≠ j := by omega
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hi')) (sq_nonneg _)
  have hp : 0 ≤ ((L:ℤ)-j)*(2*j-i-k) := mul_nonneg (by omega) (by omega)
  unfold weight
  have hL : L ≤ 2*L := by omega
  zify [hi.trans hL, hk.trans hL, hj.le.trans hL]
  linarith only [hq,hp]

theorem shortSpan_mono {d e : ℕ} (h : d ≤ e) : shortSpan L d A ≤ shortSpan L e A := by
  apply Submodule.span_mono
  rintro _ ⟨l,hl,hb,rfl⟩
  exact ⟨l,hl.trans h,hb,rfl⟩

theorem one_mem_shortSpan (L d : ℕ) (A : ℕ → Matrix ι ι ℂ) :
    (1 : Matrix ι ι ℂ) ∈ shortSpan L d A :=
  Submodule.subset_span ⟨[],Nat.zero_le _,by simp,by simp⟩

theorem mem_shortSpan_one {i : ℕ} (A : ℕ → Matrix ι ι ℂ) (hi : i ≤ L) :
    A i ∈ shortSpan L 1 A :=
  Submodule.subset_span ⟨[i], le_rfl, by simpa using hi, by simp⟩

theorem mul_mem_shortSpan {d e : ℕ} {P Q : Matrix ι ι ℂ}
    (hp : P ∈ shortSpan L d A) (hq : Q ∈ shortSpan L e A) :
    P * Q ∈ shortSpan L (d+e) A := by
  let S := shortSpan L (d+e) A
  refine Submodule.span_induction₂ (p := fun a b _ _ => a*b ∈ S) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp hq
  · rintro _ _ ⟨l,hl,hb,rfl⟩ ⟨m,hm,hc,rfl⟩
    apply Submodule.subset_span
    refine ⟨l++m, by simpa using Nat.add_le_add hl hm, ?_, by simp⟩
    intro i hi
    exact (List.mem_append.mp hi).elim (hb i) (hc i)
  · intros; simp
  · intros; simp
  · intro a b c _ _ _ h k; rw [add_mul]; exact S.add_mem h k
  · intro a b c _ _ _ h k; rw [mul_add]; exact S.add_mem h k
  · intro r a b _ _ h; rw [smul_mul_assoc]; exact S.smul_mem r h
  · intro r a b _ _ h; rw [mul_smul_comm]; exact S.smul_mem r h

private theorem short_of_nodup (hA : ∀ i, 1 ≤ i → i < L → B i ∈ shortSpan L 1 A)
    (l : List ℕ) (hl : ∀ i ∈ l, 1 ≤ i ∧ i < L) (hn : l.Nodup) :
    (l.map B).prod ∈ shortSpan L (L-1) A := by
  have sub : l.toFinset ⊆ Finset.Icc 1 (L-1) := by
    intro i hi
    obtain ⟨ha,hb⟩ := hl i (List.mem_toFinset.mp hi)
    exact mem_Icc.mpr ⟨ha,by omega⟩
  have bound : l.length ≤ L-1 := by
    have hc := card_le_card sub
    rw [List.toFinset_card_of_nodup hn, Nat.card_Icc] at hc
    omega
  apply shortSpan_mono bound
  clear bound sub hn
  induction l with
  | nil => exact one_mem_shortSpan _ _ A
  | cons i l ih =>
    obtain ⟨ha,hb⟩ := hl i (by simp)
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    exact mul_mem_shortSpan (hA i ha hb) (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem duplicate {l : List ℕ} (h : ¬l.Nodup) :
    ∃ (i : ℕ) (t : List ℕ), l.Perm (i :: i :: t) := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons a l ih =>
    by_cases ha : a ∈ l
    · exact ⟨a,_,(List.perm_cons_erase ha).cons a⟩
    obtain ⟨i,t,hp⟩ := ih (fun hl => h (List.nodup_cons.mpr ⟨ha,hl⟩))
    exact ⟨i,a::t,(hp.cons a).trans ((List.Perm.swap i a (i::t)).trans
      ((List.Perm.swap i a t).cons i))⟩

private theorem commute_all (h0 : ∃ c : ℂ, B 0 = c • (1 : Matrix ι ι ℂ))
    (hL : ∃ c : ℂ, B L = c • (1 : Matrix ι ι ℂ))
    (hc : ∀ i, 1 ≤ i → i < L → ∀ j, 1 ≤ j → j < L → Commute (B i) (B j))
    (i : ℕ) (hi : i ≤ L) (j : ℕ) (hj : j ≤ L) : Commute (B i) (B j) := by
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := hL
  by_cases hi0 : i = 0
  · rw [hi0, ha]; exact (Commute.one_left _).smul_left _
  by_cases hiL : i = L
  · rw [hiL, hb]; exact (Commute.one_left _).smul_left _
  by_cases hj0 : j = 0
  · rw [hj0, ha]; exact (Commute.one_right _).smul_right _
  by_cases hjL : j = L
  · rw [hjL, hb]; exact (Commute.one_right _).smul_right _
  exact hc i (by omega) (by omega) j (by omega) (by omega)

private theorem IsInversion.word_mem (h : IsInversion L x B)
    (h0 : ∃ c : ℂ, B 0 = c • (1 : Matrix ι ι ℂ))
    (hL : ∃ c : ℂ, B L = c • (1 : Matrix ι ι ℂ))
    (hc : ∀ i, 1 ≤ i → i < L → ∀ j, 1 ≤ j → j < L → Commute (B i) (B j))
    (hA : ∀ i, 1 ≤ i → i < L → B i ∈ shortSpan L 1 A)
    (l : List ℕ) (hl : ∀ i ∈ l, i ≤ L) : (l.map B).prod ∈ shortSpan L (L-1) A := by
  generalize hd : (l.map (weight L)).sum = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
    have hw : (l.map B).Pairwise Commute := by
      rw [List.pairwise_map]
      exact List.pairwise_of_forall_mem_list fun i hi j hj =>
        commute_all h0 hL hc i (hl i hi) j (hl j hj)
    have hwpos (i : ℕ) : 0 < weight L i := Nat.zero_lt_succ _
    by_cases hb : ∀ i ∈ l, 1 ≤ i ∧ i < L
    · by_cases hn : l.Nodup
      · exact short_of_nodup hA l hb hn
      obtain ⟨j,t,hp⟩ := duplicate hn
      have hs := (hp.map (weight L)).sum_eq.symm.trans hd
      simp only [List.map_cons, List.sum_cons] at hs
      have hj : j < L := (hb j (hp.mem_iff.mpr (by simp))).2
      have ht (i : ℕ) (hi : i ∈ t) := hl i (hp.mem_iff.mpr (by simp [hi]))
      rw [(hp.map B).prod_eq' hw, List.map_cons, List.map_cons,
          List.prod_cons, List.prod_cons, ← mul_assoc]
      apply h.square_mem hj
      · exact ih ((t.map (weight L)).sum) (by have := hwpos j; omega) t ht rfl
      · intro i k hi hk hik hne
        have hw' := weight_lt hj hi hk hik hne
        have hlt : ((i::k::t).map (weight L)).sum < d := by
          simp only [List.map_cons, List.sum_cons]
          omega
        have hall : ∀ a ∈ (i::k::t), a ≤ L := by
          simp only [List.forall_mem_cons]
          exact ⟨hi, hk, ht⟩
        simpa only [List.map_cons, List.prod_cons, mul_assoc] using ih _ hlt _ hall rfl
    · obtain ⟨i,hn⟩ := not_forall.mp hb
      obtain ⟨hi,he⟩ := not_forall.mp hn
      have hi' := hl i hi
      have endpt : i = 0 ∨ i = L := by omega
      obtain ⟨c,hc'⟩ : ∃ c : ℂ, B i = c • (1 : Matrix ι ι ℂ) := by
        rcases endpt with h' | h' <;> rw [h']
        · exact h0
        · exact hL
      have hp := List.perm_cons_erase hi
      have hs := (hp.map (weight L)).sum_eq.symm.trans hd
      simp only [List.map_cons, List.sum_cons] at hs
      have ht (j : ℕ) (hj : j ∈ l.erase i) := hl j (List.mem_of_mem_erase hj)
      have hlt : ((l.erase i).map (weight L)).sum < d := by have := hwpos i; omega
      rw [(hp.map B).prod_eq' hw, List.map_cons, List.prod_cons,
        hc', smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (ih _ hlt _ ht rfl)

/-- The spanning products can be written in any coordinates A whose span
together with the identity contains each interior coefficient of B. -/
theorem IsInversion.adjoin_le_shortSpan_of_mem (h : IsInversion L x B)
    (h0 : ∃ c : ℂ, B 0 = c • (1 : Matrix ι ι ℂ))
    (hL : ∃ c : ℂ, B L = c • (1 : Matrix ι ι ℂ))
    (hc : ∀ i, 1 ≤ i → i < L → ∀ j, 1 ≤ j → j < L → Commute (B i) (B j))
    (hA : ∀ i, 1 ≤ i → i < L → B i ∈ shortSpan L 1 A) :
    (Algebra.adjoin ℂ (B '' Set.Icc 1 (L-1))).toSubmodule ≤ shortSpan L (L-1) A := by
  let S := shortSpan L (L-1) A
  let stable := fun Q : Matrix ι ι ℂ => ∀ l : List ℕ, (∀ i ∈ l, i ≤ L) → (l.map B).prod * Q ∈ S
  have base : stable 1 := by
    intro l hl
    rw [mul_one]
    exact h.word_mem h0 hL hc hA l hl
  intro P hP
  change P ∈ Algebra.adjoin ℂ _ at hP
  have closed : ∀ Q, stable Q → stable (P*Q) := by
    induction hP using Algebra.adjoin_induction with
    | mem M hm =>
      obtain ⟨i,hi,rfl⟩ := hm
      have hi' : i ≤ L := hi.2.trans (Nat.sub_le _ _)
      intro Q hQ l hl
      have hs := hQ (l++[i]) (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hl a ha
        · simpa only [List.mem_singleton.mp ha] using hi')
      simpa [mul_assoc] using hs
    | algebraMap c =>
      intro Q hQ l hl
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
      exact S.smul_mem c (hQ l hl)
    | add M N _ _ hm hn =>
      intro Q hQ l hl
      rw [add_mul,mul_add]
      exact S.add_mem (hm Q hQ l hl) (hn Q hQ l hl)
    | mul M N _ _ hm hn =>
      intro Q hQ
      rw [mul_assoc]
      exact hm _ (hn Q hQ)
  simpa using closed 1 base [] (by simp)

/-- The original coordinates may in particular be used themselves. -/
theorem IsInversion.adjoin_le_shortSpan (h : IsInversion L x B)
    (h0 : ∃ c : ℂ, B 0 = c • (1 : Matrix ι ι ℂ))
    (hL : ∃ c : ℂ, B L = c • (1 : Matrix ι ι ℂ))
    (hc : ∀ i, 1 ≤ i → i < L → ∀ j, 1 ≤ j → j < L → Commute (B i) (B j)) :
    (Algebra.adjoin ℂ (B '' Set.Icc 1 (L-1))).toSubmodule ≤ shortSpan L (L-1) B :=
  h.adjoin_le_shortSpan_of_mem h0 hL hc fun _ _ hi => mem_shortSpan_one _ hi.le

end XXZ.Step37.Reduce
