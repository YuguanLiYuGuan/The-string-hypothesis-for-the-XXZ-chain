import StringsIX.MuIXFast
import StringsIX.MuIXSmall
import StringsIX.TrIXLower
import StringsIX.TrIXSize
import StringsIX.BandIXDisk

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
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}


theorem empty_mean (b z Δ ε : ℝ) (k : ℕ) (t : ℂ) :
    ratios (part b z Δ ε) (numerator b z Δ ε (middle U k)) 0 t = 0 := by
  simp [ratios,numerator,middle_short (Nat.zero_le k),mean]

theorem Interval.middle_disk (h : Interval b z Δ ε d C)
    (a : Centered.Returns (freeExponent b z Δ) (translates false U) B δ)
    (hB : 0 < B) (hδ : 64*d ≤ δ)
    (hr : r ≤ 1/16) (hl : Lower b z Δ ε d r) (k : ℕ) :
    Disk b (ε*r) (fun t n => mean (freeExponent t z Δ n) (middle U k n))
      (spend B C d * overhead d * Real.exp (-d*k)) := by
  have ht := h.middle_fast a hB hδ k
  let Z := part b z Δ ε
  let A := numerator b z Δ ε (middle U k)
  have h0 (t : ℂ) : ‖ratios Z A 0 t‖ ≤ 1 := by
    unfold Z A
    rw [empty_mean,norm_zero]
    norm_num
  obtain ⟨hs,_⟩ := ht.limit h.pos hr hl h0
    (diff_num b z Δ ε 1) (diff_num b z Δ ε (middle U k))
  have hmap := shift_ball h.small b r
  refine ⟨value Z A ∘ shift b ε,hs.comp (by unfold shift; fun_prop) hmap,fun u hu => ?_,
    fun u hu => ?_⟩
  · have ht' := hmap hu
    rw [mul_right_comm]
    exact ht.small h.pos ((mem_ball_zero_iff.mp ht').le.trans hr)
      (hl _ ht') (empty_mean ..)
  have h₀ := hmap hu
  have hi := (ht.point h.pos ((mem_ball_zero_iff.mp h₀).le.trans hr)
    (hl _ h₀) (h0 _)).1
  refine hi.congr fun n => ?_
  have hn := norm_pos_iff.mp ((pow_pos (Real.exp_pos _) n).trans_le (hl _ h₀ n))
  have hR : shift b ε (u:ℂ) = (((u-b)/ε:ℝ) : ℂ) := by simp [shift]
  have he : b+ε*((u-b)/ε) = u := by
    rw [mul_div_cancel₀ _ h.small.ne']
    ring
  rw [ratios, hR, num_real,he,mul_div_cancel_right₀ _ (hR ▸ hn : part b z Δ ε n
    (((u-b)/ε:ℝ) : ℂ) ≠ 0)]

#print axioms empty_mean
#print axioms Interval.middle_disk
end XXZ.StringsIX.TraceLimit
end
