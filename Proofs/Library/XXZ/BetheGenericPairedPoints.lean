import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Excluding finitely many coincidences separates the interpolation
nodes. Adapted from ../lean/XXZ/BetheGenericPairedPoints.lean, with
the site coordinates from BetheSiteInterpolation.lean and the two
separation conditions from BetheGenericRapidity.lean. -/

noncomputable section
open Complex Finset Function
namespace XXZ.Bethe

def siteAbscissa (a : ℂ) := (a+a⁻¹)/2

theorem siteAbscissa_eq_iff {a b : ℂ} (na : a≠0) (nb : b≠0) :
    siteAbscissa a=siteAbscissa b ↔ a=b ∨ a*b=1 := by
  constructor
  · intro eq
    have p : a+a⁻¹=b+b⁻¹ := by unfold siteAbscissa at eq; linear_combination 2*eq
    field_simp [na,nb] at p
    have h : (a-b)*(a*b-1)=0 := by linear_combination p
    exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (h|h)
    · rw [h]
    · have t : a=b⁻¹ := by rw [←one_div,eq_div_iff nb]; exact h
      simp [t,siteAbscissa,add_comm]

def siteNodes {M : ℕ} (q : ℂ) (a : Fin M → ℂ) : Fin M ⊕ Fin M → ℂ :=
  Sum.elim (fun i => siteAbscissa (a i)) (fun i => siteAbscissa (q^2*a i))

/-- Exclude a finite list of forbidden rapidities, products and ratios. -/
def SeparatedRapidities {m : ℕ} (B : Finset ℂ) (a : Fin m → ℂ) : Prop :=
  (∀ i, ∀ c∈B, a i≠c) ∧ (∀ i j, i≠j → ∀ c∈B, a i≠c*a j) ∧
    ∀ i j, ∀ c∈B, a i*a j≠c

def shiftedForbiddenPowers (q : ℂ) (K : ℕ) : Finset ℂ :=
  ((Finset.Icc (-(K:ℤ)) (K:ℤ)).image fun k => q^k) ∪
    ((Finset.Icc (-(K:ℤ)) (K:ℤ)).image fun k => -q^k)

theorem norm_exp_ne_one_of_one_lt_cosh {η : ℂ} (h : 1<‖cosh η‖) : ‖exp η‖≠1 := by
  intro eq
  have b := norm_add_le (exp η) (exp (-η))
  rw [exp_neg,norm_inv,eq,inv_one] at b
  rw [cosh,norm_div,Complex.norm_ofNat] at h
  rw [exp_neg] at h
  linarith

theorem shiftedForbiddenPowers_mem (q : ℂ) (k : ℤ) (hk : -8≤k ∧ k≤8) :
    q^k∈shiftedForbiddenPowers q 8 ∧ -q^k∈shiftedForbiddenPowers q 8 := by
  have h : k∈Finset.Icc (-(8:ℤ)) 8 := mem_Icc.mpr hk
  exact ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

theorem separated_shifted_abscissae_powers {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (na : ∀ i, a i≠0) (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a)
    (i j : Fin m) (k l : ℤ) (hk : -4≤k ∧ k≤4) (hl : -4≤l ∧ l≤4) :
    siteAbscissa (q^k*a i)=siteAbscissa (q^l*a j) ↔ i=j ∧ q^k=q^l := by
  constructor
  · intro he
    rcases (siteAbscissa_eq_iff (mul_ne_zero (zpow_ne_zero _ nq) (na i))
      (mul_ne_zero (zpow_ne_zero _ nq) (na j))).mp he with eq|eq
    · have ij : i=j := by
        by_contra ne
        apply h.2.1 i j ne (q^(l-k)) (shiftedForbiddenPowers_mem q (l-k) (by omega)).1
        apply mul_left_cancel₀ (zpow_ne_zero k nq)
        rw [←mul_assoc,←zpow_add₀ nq,show k+(l-k)=l by ring]
        exact eq
      subst j
      exact ⟨rfl,mul_right_cancel₀ (na i) eq⟩
    · apply False.elim
      apply h.2.2 i j (q^(-(k+l))) (shiftedForbiddenPowers_mem q (-(k+l)) (by omega)).1
      apply mul_right_cancel₀ (zpow_ne_zero (k+l) nq)
      rw [←zpow_add₀ nq,neg_add_cancel,zpow_zero,zpow_add₀ nq]
      linear_combination eq
  · rintro ⟨rfl,hp⟩; rw [hp]

theorem separated_shifted_abscissae {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (n1 : ‖q‖≠1) (na : ∀ i, a i≠0) (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a)
    (i j : Fin m) (k l : ℤ) (hk : -4≤k ∧ k≤4) (hl : -4≤l ∧ l≤4) :
    siteAbscissa (q^k*a i)=siteAbscissa (q^l*a j) ↔ i=j ∧ k=l := by
  rw [separated_shifted_abscissae_powers nq na h i j k l hk hl]
  refine and_congr_right fun _ => ⟨fun e => ?_,fun e => e ▸ rfl⟩
  have normeq := congrArg norm e
  simp only [norm_zpow] at normeq
  exact (zpow_right_injective₀ (norm_pos_iff.mpr nq) n1) normeq

theorem separated_anchor {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (na : ∀ i, a i≠0) (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a)
    (i : Fin m) (k : ℤ) (hk : -4≤k ∧ k≤4) : siteAbscissa (q^k*a i)≠siteAbscissa q := by
  intro he
  rcases (siteAbscissa_eq_iff (mul_ne_zero (zpow_ne_zero _ nq) (na i)) nq).mp he with e|e
  · apply h.1 i (q^(1-k)) (shiftedForbiddenPowers_mem q (1-k) (by omega)).1
    apply mul_left_cancel₀ (zpow_ne_zero k nq)
    rwa [←zpow_add₀ nq,show k+(1-k)=1 by ring,zpow_one]
  · apply h.1 i (q^(-(k+1))) (shiftedForbiddenPowers_mem q (-(k+1)) (by omega)).1
    apply mul_right_cancel₀ (zpow_ne_zero (k+1) nq)
    rw [←zpow_add₀ nq,neg_add_cancel,zpow_zero,zpow_add₀ nq,zpow_one]
    linear_combination e

def pairedAbscissae {m : ℕ} (q : ℂ) (a : Fin m → ℂ) :
    Option (Fin m × Bool) → ℂ
  | none => siteAbscissa q
  | some (i,b) => siteAbscissa (q^(if b then (3:ℤ) else -1)*a i)

theorem pairedAbscissae_injective {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (n1 : ‖q‖≠1) (na : ∀ i, a i≠0)
    (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a) : Injective (pairedAbscissae q a) := by
  rintro (_|⟨i,b⟩) (_|⟨j,c⟩) eq
  · rfl
  · have h := separated_anchor nq na h j (if c then 3 else -1) (by cases c <;> norm_num)
    exact (h eq.symm).elim
  · have h := separated_anchor nq na h i (if b then 3 else -1) (by cases b <;> norm_num)
    exact (h eq).elim
  · obtain ⟨rfl,k⟩ := (separated_shifted_abscissae nq n1 na h i j
      (if b then 3 else -1) (if c then 3 else -1)
      (by cases b <;> norm_num) (by cases c <;> norm_num)).mp eq
    cases b <;> cases c <;> norm_num at *

theorem center_ne_pairedAbscissa {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (n1 : ‖q‖≠1) (na : ∀ i, a i≠0)
    (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a)
    (i : Fin m) (j : Option (Fin m × Bool)) : siteAbscissa (q*a i)≠pairedAbscissae q a j := by
  cases j with
  | none => simpa [pairedAbscissae] using separated_anchor nq na h i 1 (by norm_num)
  | some p =>
    obtain ⟨j,c⟩ := p
    intro e
    obtain ⟨_,bad⟩ := (separated_shifted_abscissae nq n1 na h i j 1 (if c then 3 else -1)
      (by norm_num) (by cases c <;> norm_num)).mp (by simpa [pairedAbscissae] using e)
    cases c <;> norm_num at bad

theorem separated_shifted_not_sign {m : ℕ} {q : ℂ} {a : Fin m → ℂ}
    (nq : q≠0) (h : SeparatedRapidities (shiftedForbiddenPowers q 8) a)
    (i : Fin m) (k : ℤ) (hk : -8≤k ∧ k≤8) :
    (q^k*a i≠1 ∧ q^k*a i≠-1) ∧ (q^k*(a i)^2≠1 ∧ q^k*(a i)^2≠-1) := by
  have prop (z : ℂ) (p : z≠q^(-k)) (m : z≠-q^(-k)) : q^k*z≠1 ∧ q^k*z≠-1 := by
    constructor
    · intro eq; apply p; apply mul_left_cancel₀ (zpow_ne_zero k nq)
      rwa [←zpow_add₀ nq,add_neg_cancel,zpow_zero]
    · intro eq; apply m; apply mul_left_cancel₀ (zpow_ne_zero k nq)
      rwa [mul_neg,←zpow_add₀ nq,add_neg_cancel,zpow_zero]
  have inc := shiftedForbiddenPowers_mem q (-k) (by omega)
  exact ⟨prop _ (h.1 i _ inc.1) (h.1 i _ inc.2),
    prop _ (by simpa [pow_two] using h.2.2 i i _ inc.1) (by simpa [pow_two] using h.2.2 i i _ inc.2)⟩

end XXZ.Bethe
