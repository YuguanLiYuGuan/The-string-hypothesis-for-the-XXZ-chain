import Bridge.SixState
import AnnalsGibbs.ClaudeTBAMainI8

/-!
The physical count for Theorem A(ii). For open chains the list has two
lifts per root. We use m/r itself in the estimate, so that dividing lines
and losses of degree count once per physical root. The approximation by
finitely many types uses the centre measures of the given assignment.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Main.Regime

/-- Pass the minority count from the sectors to either law. -/
theorem rootNumber_laws {J h Δ : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h Δ e n)
    {b z ν : ℝ} (neg : Bool) (h0 : 0 < ν) (h1 : ν ≤ 1/2)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs b z
        {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
    {P : ∀ n, Measure (Spins (n+2))} (hP : P ∈ Laws B b z ν) :
    RootNumber P (e.conv J neg 0) (fun n i => e.r * (B n).minority i) ν := by
  have sector : ∀ M : ℕ → ℕ, (∀ n, M n ≤ n+2) → Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν) →
      RootNumber (fun n => (B n).sector b z (M n)) (e.conv J neg 0)
        (fun n i => e.r * (B n).minority i) ν := by
    intro M hM ht
    cases e <;> exact rootNumber_sector B J neg hM h1 ht
  rcases hP with ⟨M, hM, ht, rfl⟩ | rfl
  · exact sector M hM ht
  intro ε hε
  obtain ⟨_, hk⟩ := full_of_sectors B hc h0.le (by linarith)
    (G := fun _ n => {i | ε ≤ |((e.r * (B n).minority i : ℕ) : ℝ) /
      ((e.conv J neg 0).r * (n+2) : ℕ) - ν|})
    fun M hM ht => ⟨0, sector M hM ht ε hε⟩
  exact hk

/-- Each member contributes one to the sum because `Choice.inj` forbids
reusing a root. We use the same centre tests and finite truncation as in
`Regime.fraction_covered`, retaining all the strings in S. -/
theorem physical_count {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E}
    {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {S : ∀ n ω, Choice u (m n ω)} {ν : ℝ} (D : R.InnerData e u ρ ν) (hN : RootNumber P e m ν)
    (hS : R.StringsCover P e w u θ ρ S) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P n {ω | ¬ (m n ω : ℝ) / e.r ≤
      (∑ s, (u ((S n ω).typ s) : ℝ)) + ε * (n+2 : ℕ)}) atTop (𝓝 0) := by
  classical
  obtain ⟨I, K, g, hI, _, _, g1, g2, g3, g4, hlow⟩ := D.choose (η := ε / 3) (by positivity)
  set W : ℝ := ∑ j ∈ I, (u j : ℝ) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set δ := ε / (3 * (W + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδW : W * δ ≤ ε / 3 := by
    rw [hδ, show W * (ε / (3 * (W + 1))) = ε / 3 * (W / (W + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)
  have hbad := (tendsto_finsetSum I fun i hi => hS.cen i (hI i hi) g g1 g2 g3 δ hδ0).add
    ((hS.dev 1 one_pos).add (hN (ε / 3) (by positivity)))
  simp only [Finset.sum_const_zero, add_zero] at hbad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ => zero_le) fun n =>
    (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add (measure_biUnion_finset_le I _) (measure_union_le _ _)))
  by_contra hn
  simp only [mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_not, not_le] at hn
  obtain ⟨htest, hphys, hnum⟩ := hn
  have hL : (0 : ℝ) < (n+2 : ℕ) := by positivity
  have hsum : ν - ε / 3 - W * δ ≤
      (∑ i ∈ I, (u i : ℝ) * (∑ s, if (S n ω).typ s = i then g ((S n ω).cen s) else 0)) / (n+2 : ℕ) := by
    calc ν - ε / 3 - W * δ ≤ ∑ i ∈ I, (u i : ℝ) * (e.r * ∫ x in R.centres e, g x * ρ i x) - W * δ :=
          sub_le_sub_right hlow.le _
      _ = ∑ i ∈ I, (u i : ℝ) * (e.r * (∫ x in R.centres e, g x * ρ i x) - δ) := by
          rw [hW, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ I, (u i : ℝ) * ((∑ s, if (S n ω).typ s = i then g ((S n ω).cen s) else 0) / (n+2 : ℕ)) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (by linarith [(abs_lt.1 (htest i hi)).1]) (Nat.cast_nonneg _)
      _ = _ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
  rw [le_div_iff₀ hL] at hsum
  have hall : (ν - ε / 3 - W * δ) * (n+2 : ℕ) ≤ ∑ s, (u ((S n ω).typ s) : ℝ) :=
    (hsum.trans (count_ge (S n ω) I (fun s => (hphys s).1) g4)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
  have hnum' : (m n ω : ℝ) / (e.r * (n+2) : ℕ) < ν + ε / 3 := by linarith [(abs_lt.1 hnum).2]
  rw [Nat.cast_mul, ← div_div, div_lt_iff₀ hL] at hnum'
  apply hω
  linarith [mul_le_mul_of_nonneg_right hδW hL.le]

#print axioms rootNumber_laws
#print axioms physical_count

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
