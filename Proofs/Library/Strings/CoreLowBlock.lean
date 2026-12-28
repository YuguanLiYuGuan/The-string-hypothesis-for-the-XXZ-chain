import StringsIX.CoreLower
import StringsIX.CoreBlocks

/-! At the lower level all undifferentiated entries decay, for
both passes. The derivative needs only a uniform bound. We cut at a
fixed distance d from the initial site in physical order. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Filter hiding join
variable {S : Product.State} {B C K : ℝ}

open Centered
variable {b w Δ z D T ε g : ℝ} {d : ℕ}

theorem fixed_derivatives (c : Model) (d : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ l, l ≤ d → ∀ r i j, ‖c.lo₁ r i j l‖ ≤ D := by
  obtain ⟨D,hD,h₀,_⟩ := cover_pair
    (fun a : Fin (d+1) × Bool × c.Core × c.Core => ‖c.lo₁ a.2.1 a.2.2.1 a.2.2.2 a.1.val‖)
    (fun _ => 0)
  exact ⟨D,hD, fun l hl r i j => h₀ (⟨l,Nat.lt_succ_of_le hl⟩,r,i,j)⟩

theorem lo_recur (hd : 0 < d) (hD : 0 ≤ D) (hB : 0 ≤ B) (he : 0 ≤ ε)
    (hk : 0 ≤ K) (hcut : Cut (rootAt b w Δ) K)
    (hf : ∀ l, l ≤ d → ∀ r i j, ‖c.lo₁ r i j l‖ ≤ D)
    (hu : ∀ l r i j, fee (rootAt b w Δ) r (c.lo₀ r i j l) ≤ B)
    (hl : ∀ r i j, fee (rootAt b w Δ) r (c.lo₀ r i j d) ≤ ε)
    (hs : (Fintype.card c.Core:ℝ)*(√K * ε) ≤ 1/2) :
    ∀ l r i j, fee (rootAt b w Δ) r (c.lo₁ r i j l) ≤
      D+2*(Fintype.card c.Core:ℝ)*(√K*D*B) := by
  let T := D+2*(Fintype.card c.Core:ℝ)*(√K*D*B)
  have ht : 0 ≤ T := by unfold T; positivity
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro r i j
    by_cases ha : l ≤ d
    · exact (fee_of_norm r _).trans ((hf l ha r i j).trans (le_add_of_nonneg_right (by positivity)))
    obtain ⟨p,rfl⟩ := (show ∃ p, l = d+p from ⟨l-d,by omega⟩)
    rw [c.lo_cut₁]
    have hT : (Fintype.card c.Core:ℝ)*(√K*D*B + √K*ε*T) ≤ T := by
      have h₁ := mul_le_mul_of_nonneg_right hs ht
      have h₂ : T = D+2*(Fintype.card c.Core:ℝ)*(√K*D*B) := rfl
      linarith only [h₁,h₂,hD]
    refine le_trans ?_ hT
    refine fee_sum (by positivity) fun k => (fee_add _ _ _).trans (add_le_add
      (fee_join hk hcut ((fee_of_norm _ _).trans (hf d le_rfl r k j)) (hu p r i k))
      (fee_join hk hcut (hl r k j) (ih p (Nat.lt_add_of_pos_left hd) r i k)))

theorem lo_tests (h : c.strip) (b z Δ : ℝ) :
    ∀ r i j, testPass r (c.lo₀ r i j) b z Δ ∧ testPass r (c.lo₁ r i j) b z Δ := by
  obtain ⟨B,g,hB,hg,H⟩ := lower_cost h b z Δ
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  let K := cutConstant J
  have ht : Tendsto (fun l : ℕ =>
      (Fintype.card c.Core:ℝ) * (√K * (B * Real.exp (-g*l)))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hg)
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (((he.const_mul B).const_mul (√K)).const_mul (Fintype.card c.Core:ℝ))
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  obtain ⟨D,hD,hf⟩ := c.fixed_derivatives d
  have hG : ∀ᶠ w in 𝓝 z, ∀ l r i j, fee (rootAt b w Δ) r (c.lo₀ r i j l) ≤ B := by
    filter_upwards [H] with w hw l r i j
    exact (hw l r i j).trans (mul_le_of_le_one_right hB.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (Nat.cast_nonneg _))))
  intro r i j
  refine ⟨short_fee (B:=B) (hG.mono fun _ hw n => hw n r i j),
    short_fee (B:=D+2*(Fintype.card c.Core:ℝ)*(√K*D*B)) ?_⟩
  filter_upwards [H,hG,hJ] with w hw hw' hj l
  exact lo_recur hd (zero_le_one.trans hD) hB.le (by positivity : 0 ≤ B * Real.exp (-g*d))
    (cutConstant_pos J).le (xxz_cut hj) hf hw' (hw d) (le_of_lt hd') l r i j

#print axioms lo_recur
#print axioms lo_tests
end XXZ.StringsIX.Resonance.Model
end
