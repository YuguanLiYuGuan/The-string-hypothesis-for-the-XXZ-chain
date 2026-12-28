import XXZ.PhaseThreeKoszulPower

/-! Lifting syzygies proves independence for any generating tuple that
is independent modulo the parameter ideal. The lifting map is chosen odd
by antisymmetrizing in characteristic zero. -/
noncomputable section
open Finset MvPolynomial
namespace XXZ.Step37.WeightedMap.Koszul
variable {σ ι : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

theorem skew_sum (u : σ → σ → A) (hu : ∀ i j, u i j = -u j i) :
    ∑ i, ∑ j, X i * (X j * u i j) = 0 := by
  have h : ∑ i, ∑ j, X i * (X j * u i j) = -(∑ i, ∑ j, X i * (X j * u i j)) := by
    conv_rhs => rw [sum_comm,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [hu i j];ring
  exact (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h))

theorem split_x (p : A) (hp : constantCoeff p = 0) :
    ∃ c : σ → A, ∑ i, X i * c i = p := by
  have he : p ∈ Ideal.span (Set.range (X (R := ℂ) (σ := σ))) := by
    rw [← Set.image_univ,mem_ideal_span_X_image]
    intro m hm
    by_contra! h
    have h0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
    rw [h0,mem_support_iff,← constantCoeff_eq] at hm
    exact hm hp
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  exact ⟨c,by simpa only [mul_comm] using hc⟩

variable (q : σ → MvPolynomial σ ℂ) (hv : ∀ x : σ → ℂ, (∀ i, eval x (q i) = 0) → x = 0)
  (Φ : (ι → MvPolynomial σ ℂ) →ₗ[ℂ] (MvPolynomial σ ℂ)) (hs : Function.Surjective Φ)
  (he : ∀ i v, Φ ((X i : MvPolynomial σ ℂ) • v) = q i * Φ v)
  (hz : ∀ v, Φ v = 0 → ∀ j, constantCoeff (v j) = 0)

set_option maxHeartbeats 800000 in
include hv hs he hz in
theorem split_kernel (v : ι → A) (h : Φ v = 0) :
    ∃ u : σ → ι → A, (∀ i, Φ (u i) = 0) ∧ ∀ j, ∑ i, X i * u i j = v j := by
  classical
  choose b hb using fun j => split_x (v j) (hz v h j)
  let w (i : σ) (j : ι) := b j i
  have hm : ∑ i, q i * Φ (w i) = 0 := by
    simp_rw [← he,← map_sum]
    have hv' : ∑ i, (X i : A) • w i = v := by
      funext j
      simpa [sum_apply,w] using hb j
    exact (congrArg Φ hv').trans h
  obtain ⟨a,ha,ha'⟩ := syzygy q hv _ hm
  choose c hc using fun i j => hs (a i j)
  let d (i j : σ) := (2 : ℂ)⁻¹ • (c i j - c j i)
  have hd (i j) : Φ (d i j) = a i j := by
    unfold d
    rw [map_smul,map_sub,hc,hc,ha j i]
    rw [sub_neg_eq_add,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  refine ⟨fun i => w i - ∑ j, (X j : A) • d i j,fun i => ?_,fun j => ?_⟩
  · simp only [map_sub,map_sum,he,hd,ha',sub_self]
  · have hh : ∀ i l, d i l j = -d l i j := by
      intro i l
      unfold d
      rw [← Pi.neg_apply,← smul_neg,neg_sub]
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
    rw [skew_sum _ hh,sub_zero]
    exact hb j

include hv hs he hz in
theorem injective : Function.Injective Φ := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro v hv'
  have hz' (n : ℕ) (m : σ →₀ ℕ) (h : Finsupp.degree m ≤ n) (a : ι → A) (ha : Φ a = 0) (j : ι) :
      (a j).coeff m = 0 := by
    induction n using Nat.strong_induction_on generalizing a m with
    | ind n ih =>
      obtain ⟨u,hu,hu'⟩ := split_kernel q hv Φ hs he hz a ha
      rw [← hu',coeff_sum]
      refine sum_eq_zero fun i _ => ?_
      rw [coeff_X_mul']
      split
      next hi =>
        refine ih (Finsupp.degree (m - Finsupp.single i 1)) ?_ _ le_rfl _ (hu i)
        have hle : Finsupp.single i 1 ≤ m :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
        have ht := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add,Finsupp.degree_single] at ht
        omega
      · rfl
  funext j
  apply MvPolynomial.ext
  intro m
  rw [hz' _ m le_rfl v hv' j];simp

end XXZ.Step37.WeightedMap.Koszul
