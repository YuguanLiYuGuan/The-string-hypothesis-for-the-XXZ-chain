import XXZ.PhaseThreeFullColumns
import XXZ.PhaseThreeDoubleKernel
import XXZ.Step36SlaterData

/-! Section 1 of step61_rank.md. The algebra is generated directly
by the coefficient matrices evaluated at x, without saturation. -/
noncomputable section
open Matrix Finset Filter
namespace XXZ.Step61.Fixed
open Step33 Step34 Step36 Step37
variable {n : ℕ}

theorem double_all (p : Pairing n) : DoubleTest p :=
  fun b s => Double.kernel (Input.block_le b) _ _ (Chosen.hy p s) (Chosen.hyp p s)
    (Chosen.card (Input.block_le b) p s) (Chosen.hZp p s) (Chosen.hdis p s)

theorem rankAtOne_all (n : ℕ) (hn : 2 ≤ n) : RankAtOne n := by
  obtain ⟨U,hu,hr⟩ := window_rank hn _ (double_all (adjacentPairing n)) 1
  rw [directAt_one] at hu
  exact ⟨Input.window n,U,Input.window_initial n,hu,hr⟩

theorem rankAtOne_eventually : ∀ᶠ n in atTop, RankAtOne n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact rankAtOne_all _ hn

def selectedSpace (x : ℝ) (n r : ℕ) : Submodule ℝ (Word n → ℝ) :=
  Submodule.span ℝ {v | ∃ (s : Word n) (T : Mat n), T ∈ directAt n x ∧
    (∀ i ∈ s.valᶜ, n-2*r ≤ i.val) ∧ (∀ i ∈ s.val, i.val < n+r) ∧ v = T *ᵥ Pi.single s 1}

private abbrev Small (n r : ℕ) := Σ b : Fin (r+1), Input.Block n b.val

private def incl {r : ℕ} (hr : 2*r ≤ n) : Small n r ↪ Input.Column n where
  toFun c := ⟨⟨c.1.val,by have := c.1.isLt;omega⟩,c.2⟩
  inj' := by
    rintro ⟨b,u⟩ ⟨d,v⟩ e
    have hb : b = d := Fin.ext (congrArg (fun c : Input.Column n => c.1.val) e)
    subst d
    exact congrArg (Sigma.mk b) (eq_of_heq (Sigma.mk.inj e).2)

theorem rank_real (hn : 2 ≤ n) (x : ℝ) (r : ℕ) (hr : 2*r ≤ n) :
    ∑ b ∈ range (r+1), 2^(n-2*b) * n.choose (2*b) * (2*b).choose b ≤
      Module.finrank ℝ (selectedSpace x n r) := by
  classical
  obtain ⟨T,hT,hi⟩ := all_columns hn _ (double_all (adjacentPairing n)) x
  have hv (c : Small n r) : (imageMatrix T).col (incl hr c) ∈ selectedSpace x n r := by
    let j := incl hr c
    have hb : j.1.val ≤ r := Nat.le_of_lt_succ c.1.isLt
    refine Submodule.subset_span ⟨Wcol j,T j.1 j.2.1,hT _ _,?_,?_,?_⟩
    · intro i h
      exact le_of_not_gt (fun hk => mem_compl.mp h (Input.full _ _ _ (by omega)))
    · intro i h
      obtain ⟨k,_,rfl⟩ := mem_image.mp h
      have := Input.block_le j.1
      unfold Input.site
      split_ifs <;> dsimp <;> omega
    · rw [Matrix.mulVec_single_one]
      rfl
  let v : Small n r → selectedSpace x n r := fun c => ⟨_,hv c⟩
  have li : LinearIndependent ℝ v := LinearIndependent.of_comp (selectedSpace x n r).subtype
    (hi.comp (incl hr) (incl hr).injective)
  have hh := li.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  rw [Input.card_block,multiplicity,Nat.centralBinom_eq_two_mul_choose,
    Nat.choose_symm (show 2*b.val ≤ n by omega)]
end XXZ.Step61.Fixed

