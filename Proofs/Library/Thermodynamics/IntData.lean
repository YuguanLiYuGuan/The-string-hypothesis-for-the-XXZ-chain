import XXZ.PhaseFourIntJ
import XXZ.PhaseFourIntOrder
import XXZ.PhaseFourMirrorNorm
/-! Normalization by an integer. No estimate of the Ising eigenvector basis is used. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Integral
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
open Arithmetic Ray


def den (n : ℕ) := (scale n)^Fintype.card (Word n)

theorem den_ne (n : ℕ) : den n ≠ 0 := pow_ne_zero _ scale_ne

theorem first_J :
    ∃ N : ℂ → FcMat n, RealAction jdet N ∧ (∀ i j, Ray.frac (fun z => N z i j)) ∧
      ∃ u, first (fun z => (N z).det) u ∧ 1 ≤ ‖den n‖*‖u‖ := by
  obtain ⟨N,hN,hf,h⟩ := int_jacobian_spin n
  obtain ⟨a,ha⟩ := first.frac_int h
  have he : first (fun z => (N z).det) ((den n)⁻¹*(a:ℂ)) := by
    convert (first.const (den n)⁻¹).mul ha using 1
    funext z
    exact (inv_mul_cancel_left₀ (den_ne n) (N z).det).symm
  refine ⟨N,hN,hf,_,he,?_⟩
  obtain ⟨A,_,hh,_,ha',_⟩ := he.continue (meromorphic_det hN.1) (finite_J hN)
  have hi : a ≠ 0 := fun h0 => trailingCoeff_ne_zero.mpr hh (by rw [ha',h0,Int.cast_zero,mul_zero])
  rw [norm_mul,norm_inv,←mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (den_ne n)),one_mul,
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

theorem orders {N : ℂ → FcMat n} (hN : RealAction jdet N) (hf : ∀ i j, Ray.frac (fun z => N z i j))
    (hp : AtPositive n)
    (hm : meromorphicOrderAt (fun z => (N z).det) (Real.pi*I) = eOrder n)
    : ∀ z, meromorphicOrderAt (lhs N) z = meromorphicOrderAt (Ray.rhs n) z := by
  have hperiod {z w : ℂ} := periodic_order (α:=z) (ζ:=w) (Ray.frac.det hf)
    (meromorphic_det hN.1) (finite_J hN)
  have ho (z : ℂ) : meromorphicOrderAt (lhs N) z = meromorphicOrderAt (Ray.rhs n) z := by
    by_cases h1 : 2*cosh z = 2
    · have h2 : exp (-z) = exp (-(0:ℂ)) := by
        simpa using lifts (ζ:=0) (α:=z) (by simpa using h1)
      exact at_end hN ((hperiod h2).trans (positive hN hp)) 2 (.inl rfl) (by simpa using h1)
    by_cases h2 : 2*cosh z = -2
    · have hv : exp (-z) = exp (-(Real.pi*I)) := by
        have he := lifts (ζ:=Real.pi*I) (α:=z) (by rw [h2,cosh_mul_I,←ofReal_cos,Real.cos_pi];norm_num)
        simpa [Complex.exp_neg,exp_pi_mul_I] using he
      exact at_end hN ((hperiod hv).trans hm) (-2) (.inr rfl) (by simpa using h2)
    by_cases hx : Node n (2*cosh z)
    · exact at_node_order hN hf hx h1 h2
    exact at_regular hN hx h1 h2
  exact ho

theorem calibrated_unit (hp : AtPositive n) :
    ∃ N : ℂ → FcMat n, RealAction jdet N ∧ ∃ b : ℝ, 0 < b ∧
      1 ≤ ‖den n‖*(b*‖(polyC (xxzPoly n)).leadingCoeff‖) ∧
      ∀ z : ℂ, z.re = 0 → ∀ a : ℂ,
      Tendsto (lhs N) (𝓝[≠] z) (𝓝 a) → ‖a‖ = b*‖Ray.rhs n z‖ := by
  obtain ⟨N,hN,hf,u,hu,hl⟩ := first_J (n:=n)
  have he : (ends n).Monic :=
    by
      apply Polynomial.Monic.pow
      have h := monic_X_pow_sub_C (4:ℂ) (by decide : 2 ≠ (0:ℕ))
      rw [show C (4:ℂ) = 4 by exact map_ofNat C 4] at h
      exact h
  obtain ⟨b,hb,hc,ht⟩ := first.unit_norm (f:=lhs N) (g:=Ray.rhs n)
    (hu.mul (first.val _)) ((first.val _).mul (first.val _))
    (fun z => (meromorphic_det hN.1 z).mul (val_an _ _).meromorphicAt)
    (fun z => (rhs_an _ _).meromorphicAt) (orders hN hf hp (Mirror.negative hN hp)) (rhs_nontop n)
  rw [(holes_monic _).leadingCoeff,he.leadingCoeff,mul_one,mul_one] at hc
  exact ⟨N,hN,b,hb,by rw [←hc];exact hl,fun z hz => ht z hz (rhs_an n z).continuousAt⟩

end XXZ.Step65.Integral
end
