import StringsIX.OpEnergy

/-! The open Hamiltonian on the common eigenvectors, in the spectral
coordinate of the manuscript. A double-row transfer matrix contributes
the factor [1]^(2L). Both regularity and the logarithmic derivative
are taken before any fusion or inversion limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open Matrix Complex Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy WithLp
open Ends (Bases Values)
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

variable {m : ℕ → ℕ} {L : ℕ}

namespace SineEnds

variable (e : SineEnds)

def regularTrace (L : ℕ) :=
  traced (List.finRange L) e.η (e.ratio e.plus) (e.ratio e.minus)

theorem regularTrace_eq (L : ℕ) (u : ℂ) :
    e.regularTrace L u = (sin (I*e.t))⁻¹ ^ (2*L) • e.sineMatrix L (sin (I*e.t)*u) := by
  rw [regularTrace,traced_eq,List.length_finRange,mul_comm I,sin_mul_I,
    mul_right_comm _ I u,e.sineMatrix_mul_I,smul_smul,mul_inv,mul_pow,inv_pow I,
    mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ I_ne_zero),mul_one]
  rfl

theorem regularTrace_jet (ht : 0 < e.t) (hL : 2 ≤ L) :
    e.regularTrace L 0 = (2*(Real.cosh e.t:ℂ)) • (1 : Product.Physical L) ∧
    HasDerivAt (e.regularTrace L)
      ((4*(L:ℂ)*(Real.cosh e.t:ℂ)^2-2) • (1 : Product.Physical L) +
        (-4*(Real.cosh e.t:ℂ)) • reduced (Real.cosh e.t) e.plus e.minus 0 false L) (0:ℂ) := by
  have hc : sinh e.η ≠ 0 := by
    rw [η,← ofReal_sinh,ofReal_ne_zero,Real.sinh_ne_zero]
    exact ht.ne'
  have hd : cosh e.η = Real.cosh e.t := (ofReal_cosh _).symm
  have hb (g : ℝ) : e.ratio g * sinh e.η = -(2*(g:ℂ)) := div_mul_cancel₀ _ hc
  obtain ⟨i,l,hl⟩ : ∃ (i : Fin L) (l : List (Fin L)), List.finRange L = i::l := by
    cases ha : List.finRange L with
    | nil =>
      have h := congrArg List.length ha
      simp at h
      omega
    | cons i l => exact ⟨i,l,rfl⟩
  have hn : (i::l).Nodup := by rw [← hl]; exact List.nodup_finRange L
  obtain ⟨h0,h1⟩ := traced_jet hc hd (hb e.minus) (hb e.plus) i l hn
  rw [sum_ascending hL _ e.minus e.plus i l hl] at h1
  rw [regularTrace,hl]
  refine ⟨h0,?_⟩
  convert! h1 using 1
  module

theorem energy_deriv {B : Bases m} {f : Values m} (hB : e.SineLines B f)
    (ht : 0 < e.t) (hL : 2 ≤ L) (i : Sector L (m L)) :
    let a := sin (I*e.t)
    let Δ := (Real.cosh e.t:ℂ)
    f L i 0 = 2*Δ*a^(2*L) ∧
      (e.meanEnergy (liftVector (B L i)) : ℂ) =
        L*Δ - 1/(2*Δ) - a/2 * (deriv (f L i) 0 / f L i 0) := by
  have ha : sin (I*e.t) ≠ 0 := by
    rw [mul_comm I,sin_mul_I,← ofReal_sinh]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr ht.ne')) I_ne_zero
  have hΔ := ofReal_ne_zero.mpr (Real.cosh_pos e.t).ne'
  have hw := lift_unit (B L) i
  have he := e.reduced_action ht hL hw ((e.lines_scale hB) L i).1
  obtain ⟨h0,h1⟩ := e.regularTrace_jet ht hL
  refine open_energy_deriv hw ha hΔ h0 h1 ?_ he ((hB L i).2.1 0)
  intro u
  rw [e.regularTrace_eq,smul_mulVec,(hB L i).1,smul_smul]

end SineEnds

namespace RatEnds

theorem energy_deriv (e : RatEnds) {B : Bases m} {τ : Values m} (hB : e.Lines B τ)
    (hL : 2 ≤ L) (i : Sector L (m L)) :
    τ L i 0 = 2*I^(2*L) ∧
      (e.meanEnergy (liftVector (B L i)) : ℂ) =
        L - 1/2 - I/2 * (deriv (τ L i) 0 / τ L i 0) := by
  have hw := lift_unit (B L) i
  have he := e.reduced_action hL hw (hB L i).1
  obtain ⟨h0,h1⟩ := e.regularTrace_jet hL
  have hx (u : ℂ) : e.regularTrace L u *ᵥ (liftVector (B L i)).ofLp =
      (I⁻¹^(2*L)*τ L i (I*u)) • (liftVector (B L i)).ofLp := by
    rw [e.regularTrace_eq,smul_mulVec,(hB L i).1,smul_smul]
  simpa only [mul_one] using open_energy_deriv hw I_ne_zero (one_ne_zero : (1:ℂ) ≠ 0)
    (by simpa only [mul_one] using h0 : e.regularTrace L 0 = _)
    (by simpa only [one_pow,mul_one] using h1) hx he ((hB L i).2.1 0)

end RatEnds

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.regularTrace_jet
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds.energy_deriv
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.RatEnds.energy_deriv

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
end
