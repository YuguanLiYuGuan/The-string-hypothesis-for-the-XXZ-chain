import StringsIX.TrIXNumerator
import StringsIX.TrIXLower
import StringsIX.TrIXSize
import StringsIX.BandIXDisk
import StringsIX.TipIXCharged

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd

theorem Interval.side (h : Interval b z Δ ε d C)
    (hr : r ≤ 1/16) (hl : Lower b z Δ ε d r) (hp : Word ι k P) :
    Disk b (ε*r) (fun t n => mean (freeExponent t z Δ n) (P n))
      (base d (cost C d) ^ k) := by
  by_cases hk : k = 0
  · subst k
    rw [hp.zero,pow_zero]
    refine ⟨fun _ => 1,differentiableOn_const _,by simp,fun u _ => ?_⟩
    simp only [Pi.one_apply,mean,mul_one,mean_one (free_self ..)]
    exact tendsto_const_nhds
  have ht := h.num_fast hp (Nat.pos_of_ne_zero hk)
  let Z := part b z Δ ε
  let A := numerator b z Δ ε P
  obtain ⟨hs,hb⟩ := ht.limit h.pos hr hl (initial hp b z Δ ε)
    (diff_num b z Δ ε 1) (diff_num b z Δ ε P)
  have hmap := shift_ball h.small b r
  refine ⟨value Z A ∘ shift b ε,hs.comp (by unfold shift; fun_prop) hmap,fun u hu =>
    (hb _ (hmap hu)).trans (major_mul h.pos ?_ (Nat.pos_of_ne_zero hk)),fun u hu => ?_⟩
  · have hc : 0 < C := lt_of_lt_of_le (by norm_num) h.coeff
    unfold cost
    positivity
  have h₀ := hmap hu
  have hi := (ht.point h.pos ((mem_ball_zero_iff.mp h₀).le.trans hr)
    (hl _ h₀) (initial hp b z Δ ε _)).1
  refine hi.congr fun n => ?_
  have hn := norm_pos_iff.mp ((pow_pos (Real.exp_pos _) n).trans_le (hl _ h₀ n))
  have hR : shift b ε (u:ℂ) = (((u-b)/ε:ℝ) : ℂ) := by simp [shift]
  have he : b+ε*((u-b)/ε) = u := by
    rw [mul_div_cancel₀ _ h.small.ne']
    ring
  rw [ratios, hR, num_real,he,mul_div_cancel_right₀ _ (hR ▸ hn : part b z Δ ε n
    (((u-b)/ε:ℝ) : ℂ) ≠ 0)]

#print axioms Interval.side
end XXZ.StringsIX.TraceLimit
end
