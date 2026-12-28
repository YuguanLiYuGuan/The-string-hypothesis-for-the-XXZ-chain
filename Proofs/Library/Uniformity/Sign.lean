import Bridge.LinesThm
/-! The scalar sign in Lines.turned_true is common to the whole sector. -/
noncomputable section
open Filter
open scoped Topology Real Matrix
namespace XXZ.AnnalsGibbs.TBA.Bridge.Lines
open Main Gibbs.Bond.FlipIX
open Inversion.Reorder.Fusion
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Prescribed)
open Complex (I)
set_option autoImplicit false
set_option maxHeartbeats 1350000

theorem uniform_turn {L : ℕ} (rev : Bool) :
    ∃ a : ℂ, a * a = 1 ∧ ∀ ψ : Spins L → ℂ, a • (V L *ᵥ turned false rev ψ) = turned true rev ψ := by
  cases rev
  · exact ⟨1, one_mul 1, by intro ψ; rw [one_smul, turned_eq, turned_eq]; simp⟩
  · refine ⟨∏ j : Fin L, (-1:ℂ)^j.val, ?_, ?_⟩
    · rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => by rw [← mul_pow]; simp
    intro ψ
    funext σ
    rw [Pi.smul_apply, V_action, smul_eq_mul, ← mul_assoc]
    change (∏ j : Fin L, (-1:ℂ)^j.val) * (∏ j : Fin L, (if σ j then (-1:ℂ)^j.val else 1)) * (1 * ψ fun j => !σ j) =
      (∏ j : Fin L, (if (!σ j) then (-1:ℂ)^j.val else 1)) * ψ fun j => !σ j
    rw [one_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    cases h : σ j
    · simp
    · simp [← mul_pow]


theorem reduced_complement {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {p s : ℕ} (hc : p.Coprime s) (hα : 1-α = p / s) :
    p ≤ s ∧ (s-p).Coprime s ∧ α = ((s-p:ℕ):ℝ)/s := by
  have hs : (s:ℝ) ≠ 0 := by
    intro h
    rw [h, div_zero] at hα
    linarith
  have hs' : (0:ℝ) < s := lt_of_le_of_ne (Nat.cast_nonneg _) hs.symm
  have hps : p ≤ s := by
    have : (p:ℝ) / s ≤ 1 := by rw [← hα]; linarith
    exact_mod_cast show (p:ℝ) ≤ s from (div_le_one hs').mp this
  refine ⟨hps,(Nat.coprime_self_sub_left hps).mpr hc,?_⟩
  rw [Nat.cast_sub hps,sub_div,div_self hs,← hα]
  ring

#print axioms uniform_turn
#print axioms reduced_complement
end XXZ.AnnalsGibbs.TBA.Bridge.Lines
