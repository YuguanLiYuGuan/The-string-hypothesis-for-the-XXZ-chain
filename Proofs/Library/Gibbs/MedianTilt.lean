import AnnalsGibbs.MedianTiltBound

/-! At fields -Z and Z the weight of one extreme configuration
dominates the opposite tail. The difference of the two inclusive
tail probabilities is continuous, and therefore vanishes at some
field in the same bounded interval for every admissible length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bethe
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

theorem tilt_tail_continuous (b Δ : ℝ) {n : ℕ} (P : Bits n → Prop) [DecidablePred P] :
    Continuous fun z : ℝ => ∑ x : Bits n,
      if P x then (state (freeExponent b z Δ n) x x).re else 0 := by
  have hc : Continuous fun z : ℝ => state (freeExponent b z Δ n) :=
    state_continuous (free_continuous continuous_const continuous_id continuous_const n)
      (fun z => free_self b z Δ n)
  apply continuous_finsetSum
  intro x _
  by_cases hp : P x
  · simp only [hp,ite_true]
    exact Complex.continuous_re.comp (hc.matrix_elem x x)
  · simp only [hp,ite_false]
    exact continuous_const

theorem median_tilt (b Δ ε : ℝ) (hε : 0 < ε) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (n m : ℕ), ε*n ≤ (m:ℝ) → (m:ℝ) ≤ (1-ε)*n →
      ∃ z : Set.Icc (-Z) Z,
        (∑ x : Bits n, if Bethe.numberDown x ≤ m then
          (state (freeExponent b z.val Δ n) x x).re else 0) =
        ∑ x : Bits n, if m ≤ Bethe.numberDown x then
          (state (freeExponent b z.val Δ n) x x).re else 0 := by
  obtain ⟨A,hA,h⟩ := free_diagonal b Δ
  let Z := (2*A+1)/ε
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hze : Z*ε = 2*A+1 := div_mul_cancel₀ _ hε.ne'
  refine ⟨Z,hz,?_⟩
  intro n m hm hm'
  let L (z : ℝ) := ∑ x : Bits n, if numberDown x ≤ m then
    (state (freeExponent b z Δ n) x x).re else 0
  let R (z : ℝ) := ∑ x : Bits n, if m ≤ numberDown x then
    (state (freeExponent b z Δ n) x x).re else 0
  have hlo : R (-Z) ≤ L (-Z) := by
    refine tilt_tail (free_self b (-Z) Δ n) (fun x => h n x (-Z))
      (fun x => m ≤ numberDown x) (fun x => numberDown x ≤ m)
      (fun _ => false) (by simp [numberDown]) ?_
    intro x hx
    have he : numberDown (fun _ : Fin n => false) = 0 := by simp [numberDown]
    have hn : ε*n ≤ (numberDown x:ℝ) := hm.trans (by exact_mod_cast hx)
    rw [he,Nat.cast_zero,zero_sub,neg_mul_neg,← hze,mul_assoc]
    exact mul_le_mul_of_nonneg_left hn hz
  have hhi : L Z ≤ R Z := by
    have he : numberDown (fun _ : Fin n => true) = n := by simp [numberDown]
    have hmn : m ≤ n := by
      have hmn' : (m:ℝ) ≤ n := by linarith [mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) n)]
      exact_mod_cast hmn'
    refine tilt_tail (free_self b Z Δ n) (fun x => h n x Z)
      (fun x => numberDown x ≤ m) (fun x => m ≤ numberDown x)
      (fun _ => true) (by rwa [he]) ?_
    intro x hx
    have hn : (numberDown x:ℝ) ≤ m := by exact_mod_cast hx
    rw [he,← hze,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm',hn]) hz
  have hc : Continuous (fun z => L z - R z) :=
    (tilt_tail_continuous b Δ (fun x : Bits n => numberDown x ≤ m)).sub
      (tilt_tail_continuous b Δ (fun x : Bits n => m ≤ numberDown x))
  obtain ⟨z,hz',he⟩ := intermediate_value_Icc' (neg_le_self hz) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (L Z - R Z) (L (-Z) - R (-Z))
      from ⟨sub_nonpos.mpr hhi,sub_nonneg.mpr hlo⟩)
  exact ⟨⟨z,hz'⟩,sub_eq_zero.mp he⟩

#print axioms tilt_tail_continuous
#print axioms median_tilt
end XXZ.AnnalsGibbs.Gibbs.Bond
end
