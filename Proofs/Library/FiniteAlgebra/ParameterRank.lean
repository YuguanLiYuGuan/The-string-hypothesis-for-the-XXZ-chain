import XXZ.PhaseThreeParameterChoose
import XXZ.PhaseThreeUniformSelect

/-! Uniformity of the rank in §6 of step61_fixed. The images need
only be independent at the point where the minor is selected. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

theorem choices {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (a : OrderBasis n) (x : ℝ),
      ∃ c : Choice a x, (c.Gᶜ.card:ℝ) ≤ δ * dimR n := by
  classical
  filter_upwards [eventually_uniform_select,eventually_central_rank hδ,eventually_ge_atTop 2]
    with n hs hr hn a x
  obtain ⟨T,hT,ht⟩ := window_rank hn _ (double_all (adjacentPairing n)) x
  obtain ⟨k,e,hk,he,ho⟩ := hs (Input.window n) (Input.window_initial n)
  let r : Fin (windowSize n k) ≃ WindowColumn n k :=
    (Fintype.equivFinOfCardEq (card_windowColumn n k)).symm
  obtain ⟨c,hc⟩ := choose_minor a hn x
    (fun i => combination (Input.window n (r i).1.1) (e (r i).1.1 (r i).2))
    (fun i => T (r i).1) (fun _ => ho _ _) (fun _ => hT _)
    ((ht.combinations e he).comp r r.injective)
  have hm : (1-δ)*dimR n ≤ (windowSize n k:ℝ) := by
    simpa only [windowSize,Nat.cast_sum,Nat.cast_mul] using hr k hk
  have hc' : (c.G.card:ℝ) + c.Gᶜ.card = dimR n := by
    rw [←Nat.cast_add,card_add_card_compl,show Fintype.card (Word n) = n.centralBinom from sector_card _ _]
    rfl
  exact ⟨c,by linarith only [hc',hm,show (windowSize n k:ℝ) ≤ c.G.card by exact_mod_cast hc]⟩

theorem basis_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ a : OrderBasis n, IntegralCoordinates a ∧
      Real.log |((orderGram a).leadingCoeff:ℝ)| ≤ δ*dimR n*n^2 := by
  obtain ⟨C, hC⟩ := Anchor.leading_bound
  have hL := length_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul (8*C)
  rw [mul_zero] at ht
  filter_upwards [hC, ht.eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with n hn ht' hn'
  obtain ⟨a, ha, hlog⟩ := hn
  refine ⟨a, ha,hlog.trans ?_⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < dimR n := states_pos _
  change 8*C * (Real.log (2 * lengthR n) / (2 * lengthR n)) < δ at ht'
  calc
    _ = (8*C * (Real.log (2 * lengthR n) / (2 * lengthR n))) * dimR n * n ^ 2 := by
      unfold lengthR
      field_simp
      ring
    _ ≤ _ := by gcongr

end XXZ.Step61.Fixed.Uniform

