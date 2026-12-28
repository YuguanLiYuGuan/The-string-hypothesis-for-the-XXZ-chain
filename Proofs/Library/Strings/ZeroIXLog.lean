import StringsIX.ZeroIXRatio
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace XXZ.StringsIX.FiniteDifference
open Finset Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000
variable {I : Type} [DecidableEq I] {i : I} {A B : Finset I}
  {F : Finset I → ℂ} {N : I → Finset I}

open Complex

theorem quotient (hc : Control N F) (hi : i ∉ B) :
    ‖F (insert i B) / F B - 1‖ ≤ 1/4 := by
  rw [div_sub_one (hc.nz B),norm_div,div_le_iff₀ (norm_pos_iff.mpr (hc.nz B)),
    norm_sub_rev]
  exact hc.ratio hi

theorem slit {z : ℂ} (h : ‖z-1‖ ≤ 1/4) : z ∈ slitPlane ∧ ‖log z‖ ≤ 1 := by
  have hx := abs_re_le_norm (z-1)
  rw [sub_re,one_re] at hx
  have ht := norm_log_one_add_half_le_self (show ‖z-1‖ ≤ 1/2 by linarith)
  rw [show 1+(z-1)=z by ring] at ht
  exact ⟨mem_slitPlane_iff.mpr (.inl (by linarith [le_abs_self (-(z.re-1)),abs_neg (z.re-1)])),
    by linarith⟩

theorem disk_log {Z : ℂ → Finset I → ℂ} {r : ℝ} (_hr : 0 < r)
    (hc : ∀ z ∈ ball (0:ℂ) r, Control N (Z z))
    (h₀ : ∀ B, Z 0 B = 1)
    (hd : ∀ B, Differentiable ℂ (fun z => Z z B)) (B : Finset I) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 r) ∧
    ∀ z ∈ ball (0:ℂ) r, exp (g z) = Z z B ∧ ‖g z‖ ≤ B.card := by
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,rfl,differentiableOn_const _,fun z hz => ?_⟩
    simp [(hc z hz).unit]
  | @insert i B hi ih =>
    obtain ⟨f,hf₀,hdf,hf⟩ := ih
    let q := fun z => Z z (insert i B) / Z z B
    have hq (z : ℂ) (hz : z ∈ ball 0 r) := slit (quotient (hc z hz) hi)
    have hqd : DifferentiableOn ℂ q (ball 0 r) :=
      (hd _).differentiableOn.div (hd _).differentiableOn fun z hz => (hc z hz).nz B
    refine ⟨fun z => f z + log (q z),by simp [q,hf₀,h₀],
      hdf.add (hqd.clog (fun z hz => (hq z hz).1)),fun z hz => ?_⟩
    constructor
    · unfold q
      rw [exp_add,(hf z hz).1,exp_log (div_ne_zero ((hc z hz).nz _) ((hc z hz).nz _)),
        mul_div_cancel₀ _ ((hc z hz).nz _)]
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans (add_le_add (hf z hz).2 (hq z hz).2)

#print axioms disk_log
end XXZ.StringsIX.FiniteDifference
end
