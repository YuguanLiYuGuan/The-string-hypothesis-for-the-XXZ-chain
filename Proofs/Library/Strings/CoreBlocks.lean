import StringsIX.CoreIteration

/-! A single block length suffices at all nearby tilts. The length can
depend on the spectral parameter. It never depends on the chain length. -/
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
variable {b z Δ : ℝ}

theorem cover_pair {ι : Type} [Finite ι] (f g : ι → ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ (∀ i, f i ≤ D) ∧ (∀ i, g i ≤ D) := by
  obtain ⟨U,hU⟩ := (Set.finite_range (fun i => max (f i) (g i))).bddAbove
  refine ⟨max U 1,le_max_right _ _,fun i => ?_, fun i => ?_⟩
  · exact (le_max_left (f i) (g i)).trans ((hU (Set.mem_range_self i)).trans (le_max_left U 1))
  exact (le_max_right (f i) (g i)).trans ((hU (Set.mem_range_self i)).trans (le_max_left U 1))

theorem initial_range (c : Model) (d : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧
      (∀ l, l ≤ d → ∀ r i j, ‖c.run₀ r i j l‖ ≤ D) ∧
      (∀ l, l ≤ d → ∀ r i j, ‖c.run₁ r i j l‖ ≤ D) := by
  obtain ⟨D,hD,h₀,h₁⟩ := cover_pair
    (fun a : Fin (d+1) × Bool × c.Height × c.Height => ‖c.run₀ a.2.1 a.2.2.1 a.2.2.2 a.1.val‖)
    (fun a => ‖c.run₁ a.2.1 a.2.2.1 a.2.2.2 a.1.val‖)
  refine ⟨D,hD,?_,?_⟩
  · intro l hl r i j
    exact h₀ (⟨l,Nat.lt_succ_of_le hl⟩,r,i,j)
  intro l hl r i j
  exact h₁ (⟨l,Nat.lt_succ_of_le hl⟩,r,i,j)

theorem strip.block (h : c.strip) (b z Δ : ℝ) :
    ∃ d D ε K, ∀ᶠ w in 𝓝 z, c.Block b w Δ d D ε K := by
  obtain ⟨B,g,hB,hg,H⟩ := full_interior_bounds h b z Δ
  obtain ⟨J,hJ⟩ := field_bound b z Δ
  let K := cutConstant J
  have ht : Tendsto (fun l : ℕ =>
      (Fintype.card c.Height:ℝ) * (√K * (B * Real.exp (-g*l)))) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hg)
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (((he.const_mul B).const_mul (√K)).const_mul (Fintype.card c.Height:ℝ))
  obtain ⟨d,hd,hd'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  obtain ⟨D,h₀,h₁,h₂⟩ := c.initial_range d
  refine ⟨d,D,B*Real.exp (-g*d),K,?_⟩
  filter_upwards [H,hJ] with w hw hj
  refine ⟨hd,h₀,by positivity,(cutConstant_pos _).le,xxz_cut hj,le_of_lt hd',?_,h₁,h₂⟩
  intro r i j hi hj'
  have ha := (hw d r i j hi hj').2
  unfold fee
  split
  · exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ha
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans ha

theorem short_fee {r : Bool} {A : Product.State}
    (h : ∀ᶠ w in 𝓝 z, ∀ n, fee (rootAt b w Δ) r (A n) ≤ B) :
    testPass r A b z Δ := by
  intro f hf
  refine ⟨B^2,?_⟩
  filter_upwards [hf.eventually h] with l hl
  exact (Real.sqrt_le_iff.mp (hl l)).2

theorem strip.passes (h : c.strip) (b z Δ : ℝ) : c.PassBounds b z Δ := by
  obtain ⟨d,D,ε,K,hK⟩ := h.block b z Δ
  constructor
  · intro r i j _ _
    exact short_fee (B:=c.allowance D K 1) (hK.mono fun _ hw => hw.zero_order r i j)
  intro r i j _ hj
  exact short_fee (B:=c.allowance D K (c.allowance D K 1))
    (hK.mono fun _ hw => hw.first_order r i j hj)

#print axioms strip.block
#print axioms strip.passes
end XXZ.StringsIX.Resonance.Model
end
