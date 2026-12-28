import XXZ.PhaseFourDetOrbitVector

/-! Step 65 orbit §2. Implement the degree restriction in (4)
using Fourier coefficients of the projection on the unit circle. -/
noncomputable section
open Complex Polynomial Finset
open scoped Real
namespace XXZ.Step65.Orbits.Annulus
variable {s a m N : ℕ} {z : ℂ} {R G : Rows s} {K H δ : ℝ} {W : Fin s → ℂ → ℂ}

theorem b_unit (hs : 0 < s) (hz : ‖z‖ = 1) : b s z ≤ 2 := by
  apply (le_self_pow₀ (one_b s z) hs.ne').trans
  rw [b_pow hs,hz,Real.sqrt_le_iff]
  norm_num

theorem scalar_plane (hs : 0 < s) (hN : N+1 = m+a*s) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (h : ∀ z, Estimate W R G z (fun i => b s z^i.val) (b s z^m) (b s z^N) K H δ) :
    Plane a (1/(s:ℝ)) ((s*K)^2*δ*2^a) (s*K*H*2^a) (scalar W R G) := by
  have hR (z) := (h z).nonzero
  have hK := (h 0).nonneg
  have h₀ (z : ℂ) {T : ℝ} (ht : b s z^N ≤ b s z^m * T) :
      ‖scalar W R G z‖ ≤ s*K*H*T ∧
      (1+‖z‖)*‖area (scalar W R G) z‖ ≤ (s*K)^2*δ*T := by
    have hb := pow_pos (b_pos s z) m
    constructor
    · apply le_of_mul_le_mul_left _ hb
      apply (h z).value.trans
      rw [←mul_assoc]
      apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s*K*H)).trans
      exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ hb
    rw [←mul_assoc]
    apply ((h z).derivative hW hR).trans
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (s*K)^2*δ)).trans
    exact le_of_eq (by ring)
  refine ⟨scalar_smooth hW hR _,by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast hs),by positivity,by positivity,?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := h₀ z (b_ratio_small hs hN hz)
    exact ⟨h₁,(le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right
      (norm_nonneg _))).trans h₂⟩
  intro z hz
  have hh := b_ratio_large hs hN hz
  rw [mul_assoc] at hh
  obtain ⟨h₁,h₂⟩ := h₀ z hh
  rw [←mul_assoc] at h₁
  rw [←mul_assoc] at h₂
  exact ⟨h₁,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _)).trans h₂⟩

theorem scalar_approx (hs : 0 < s) (hN : N+1 = m+a*s) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (h : ∀ z, Estimate W R G z (fun i => b s z^i.val) (b s z^m) (b s z^N) K H δ) :
    ∃ P : ℂ[X], P.degree < a ∧ ∀ i j, ‖(G i - P*R i).coeff j‖ ≤
      s*K*δ*2^N + (∑ l ∈ (R i).support, ‖(R i).coeff l‖) * ((s*K)^2*δ*2^a/(1/s)) := by
  obtain ⟨P,hP,he⟩ := (scalar_plane hs hN hH hδ hW h).approx
  refine ⟨P,hP,fun i => he (R i) (G i) ?_⟩
  intro z hz
  have hK := (h z).nonneg
  have hb := one_le_pow₀ (one_b s z) (n:=i.val)
  apply (le_mul_of_one_le_left (norm_nonneg _) hb).trans
  apply ((h z).residual i).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b_pos s z).le (b_unit hs hz) _)
    (by positivity)

def loss (s a N : ℕ) (K A : ℝ) :=
  let C := s * (10*K^2)
  C*2^N + A * (C^2*2^a/(1/s))

theorem row_approx (hs : 0 < s) (hN : N+1 = m+a*s) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (h : ∀ z, AtPoint R G z (b s z^m) (b s z^N) K H δ)
    {A : ℝ} (hA : ∀ i, ∑ l ∈ (R i).support, ‖(R i).coeff l‖ ≤ A) :
    ∃ P : ℂ[X], P.degree < a ∧ ∀ i j, ‖(G i-P*R i).coeff j‖ ≤ loss s a N K A * δ := by
  obtain ⟨P,hP,he⟩ := scalar_approx hs hN hH hδ (conjugated_smooth R)
    (fun z => (h z).estimate)
  refine ⟨P,hP,fun i j => (he i j).trans ?_⟩
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hA i) (by positivity))).trans
  exact le_of_eq (by unfold loss; ring)

end XXZ.Step65.Orbits.Annulus
