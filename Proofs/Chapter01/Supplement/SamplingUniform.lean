import Bridge.SixChainGood

/-! Apply the uniform-law theorems for all lengths to the joint bases,
which are indexed by n = L − 2. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 850000

variable {J h' Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' Δ e n)

/-- Auxiliary lengths 0 and 1 are unused after the shift by two. -/
private def zeroBasis (L : ℕ) : Chain.EigBasis (0 : Matrix (Chain.Conf L) (Chain.Conf L) ℂ) :=
  Classical.choice (Chain.exists_eigBasis (by simp [Matrix.IsHermitian]) (fun _ _ _ => rfl))

private def allLengths : ∀ L : ℕ, Σ A : Matrix (Chain.Conf L) (Chain.Conf L) ℂ, Chain.EigBasis A
  | 0 => ⟨0,zeroBasis 0⟩
  | 1 => ⟨0,zeroBasis 1⟩
  | n+2 => ⟨_,(B n).toLib⟩

theorem uniform_two_down :
    Tendsto (fun n => ({i | (B n).M i = 2}.ncard : ℝ) / 2^(n+2)) atTop (𝓝 0) := by
  have h := (Chain.two_down (A:=fun L => (allLengths B L).1)
    (fun L => (allLengths B L).2)).2
  refine ((tendsto_add_atTop_iff_nat 2).2 h).congr fun n => ?_
  exact Chain.law_zero (B n).toLib _

def middleThird (B : ∀ n, JointBasis J h' Δ e n) (n : ℕ) : Set (Spins (n+2)) :=
  {i | ((n+2:ℕ):ℝ) / 3 ≤ (B n).minority i}

theorem outside_minority :
    Tendsto (fun n => ((B n).toLib.law 0 0).real (middleThird B n)ᶜ) atTop (𝓝 0) := by
  have h := Chain.minority (A:=fun L => (allLengths B L).1)
    (fun L => (allLengths B L).2)
  exact (tendsto_add_atTop_iff_nat 2).2 h

theorem uniform_minority :
    Tendsto (fun n => ((middleThird B n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 1) := by
  have h := (outside_minority B).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [← Chain.law_zero (B n).toLib]
  exact (sub_eq_of_eq_add (probReal_add_probReal_compl
    (μ:=(B n).toLib.law 0 0) (show MeasurableSet (middleThird B n) from .of_discrete)).symm)

theorem uniform_restrict (S : ∀ n, Set (Spins (n+2)))
    (h : Tendsto (fun n => ((S n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 1)) :
    Tendsto (fun n => ((S n ∩ middleThird B n).ncard : ℝ) / 2^(n+2)) atTop (𝓝 1) := by
  have hl := h.sub (outside_minority B)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl h (fun n => ?_) (fun n => ?_)
  · rw [← Chain.law_zero (B n).toLib,← Chain.law_zero (B n).toLib]
    refine sub_le_iff_le_add.mpr ((measureReal_mono ?_).trans
      (measureReal_union_le (S n ∩ middleThird B n) (middleThird B n)ᶜ))
    intro i hi
    by_cases hm : i ∈ middleThird B n
    · exact Or.inl ⟨hi,hm⟩
    · exact Or.inr hm
  · rw [← Chain.law_zero (B n).toLib,← Chain.law_zero (B n).toLib]
    exact measureReal_mono inter_subset_left

/-- The denominator is the number of minority spins, including the case
of open ends where a reflected pair is counted once. -/
theorem uniform_fraction {R : Regime} {d : Bdry} (hd : d.r = e.r)
    {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {n : ℕ} {i : Spins (n+2)}
    {w : Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} {ε : ℝ}
    (hε : 0 ≤ ε) (h : InG R d u θ (n+2) ε w) (hi : i ∈ middleThird B n) :
    0 < (B n).minority i ∧
    ∃ S : Choice u (e.r * (B n).minority i),
      Within R d θ w S (Real.exp (-Real.sqrt ((n+2:ℕ):ℝ))) ∧
      1 - 3 * ε ≤ (∑ s, (u (S.typ s) : ℝ)) / (B n).minority i := by
  have hr : (0:ℝ) < e.r := by exact_mod_cast rowNumber_pos e
  have hn : ((e.r * (B n).minority i : ℕ) : ℝ) / d.r = (B n).minority i := by
    rw [hd,Nat.cast_mul,mul_div_cancel_left₀ _ hr.ne']
  have hm : ((n+2:ℕ):ℝ)/3 ≤ (B n).minority i := hi
  have hx : (0:ℝ) < (B n).minority i := lt_of_lt_of_le (by positivity) hm
  obtain ⟨S,hw,hf⟩ := h.fraction hε (by rw [hn]; exact hm)
  rw [hn] at hf
  exact ⟨Nat.cast_pos.mp hx,S,hw,(le_div_iff₀ hx).mpr hf⟩

#print axioms number_binomial
#print axioms InG.fraction
#print axioms uniform_two_down
#print axioms uniform_minority
#print axioms uniform_restrict
#print axioms uniform_fraction
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
