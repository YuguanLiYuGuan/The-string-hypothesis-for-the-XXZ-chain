import XXZ.PhaseThreeKoszulIdeal
import XXZ.FcFiniteMap
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! Exactness for as many generators as variables with only the origin
in their common zero locus. The auxiliary sequence consists of powers
of the variables, with no assumption on the order of the generators. -/
noncomputable section
open Finset MvPolynomial
namespace XXZ.Step37.WeightedMap.Koszul
variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

def powerIdeal (e : σ → ℕ) (s : Finset σ) : Ideal (A) :=
  Ideal.span ((fun i => (X i : A) ^ e i) '' (s : Set σ))

theorem mem_powerIdeal {e : σ → ℕ} {s : Finset σ} {p : A} :
    p ∈ powerIdeal e s ↔ ∀ m ∈ p.support, ∃ i ∈ s, e i ≤ m i := by
  have h := @mem_ideal_span_monomial_image σ ℂ _ p
    ((fun i => Finsupp.single i (e i)) '' (s : Set σ))
  rw [Set.image_image] at h
  simpa [powerIdeal,X_pow_eq_monomial,Finsupp.single_le_iff] using h

theorem power_regular {e : σ → ℕ} {s : Finset σ} {i : σ} (h : i ∉ s)
    (p : A) (hp : X i ^ e i * p ∈ powerIdeal e s) : p ∈ powerIdeal e s := by
  classical
  rw [mem_powerIdeal] at hp ⊢
  intro m hm
  obtain ⟨j,hj,hje⟩ := hp (Finsupp.single i (e i) + m) (by
    rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hm)
  have hij : i ≠ j := fun he => h (he.symm ▸ hj)
  exact ⟨j,hj,by simpa [Finsupp.single_eq_of_ne hij.symm] using hje⟩

theorem power_insert [DecidableEq σ] (e : σ → ℕ) (s : Finset σ) (i : σ) :
    powerIdeal e (insert i s) = powerIdeal e s ⊔ Ideal.span {(X i : A) ^ e i} := by
  simp [powerIdeal,Ideal.span_insert,sup_comm]

theorem exact_power [LinearOrder σ] (q : σ → A)
    (e : σ → ℕ) (he : ∀ i, X i ^ e i ∈ Ideal.span (Set.range q))
    (k : ℕ) (s : Finset σ) (hk : s.card < k) :
    Exact q (powerIdeal e s) k := by
  induction h : Fintype.card σ - s.card using Nat.strong_induction_on generalizing s k with
  | ind n ih =>
    by_cases htop : Fintype.card σ < k
    · exact exact_top htop
    obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
      by_contra! hh
      have : s = univ := eq_univ_of_forall hh
      rw [this,card_univ] at hk
      exact htop hk
    refine exact_of_next (he i) (power_regular hi) k ?_
    rw [← power_insert]
    exact ih _ (by rw [card_insert_of_notMem hi]; omega) _ _
      (by rw [card_insert_of_notMem hi]; omega) rfl

theorem exact_first [LinearOrder σ] (q : σ → A)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0) : Exact q ⊥ 1 := by
  have hx (i : σ) : X i ∈ (Ideal.span (Set.range q)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro x he
    rw [zeroLocus_span] at he
    have he0 := hv x (fun j => by
      simpa only [aeval_eq_eval] using he (q j) (Set.mem_range_self j))
    rw [aeval_X,he0]; rfl
  choose e he using (show ∀ i, ∃ m : ℕ, (X i : A) ^ m ∈ Ideal.span (Set.range q) from hx)
  simpa [powerIdeal] using exact_power q e he 1 ∅ (by simp)

theorem syzygy (q : σ → A)
    (hv : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0)
    (c : σ → A) (hc : ∑ i, q i * c i = 0) :
    ∃ a : σ → σ → A, (∀ i j, a i j = -a j i) ∧ ∀ i, (∑ j, q j * a i j) = c i := by
  letI := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact first_syzygy (exact_first q hv) c hc

end XXZ.Step37.WeightedMap.Koszul
