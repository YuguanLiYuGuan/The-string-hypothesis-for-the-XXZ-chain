import Paper117B.ProperArcs

/-! Uniform small-o hypotheses on moving boundaries, Lemma C.1.
The edge set is fixed. The order by distance may vary. -/
noncomputable section
open Filter Set
open scoped Topology
namespace XXZ.Paper117B.LocalCount
open Step70.Angles

variable {L R b e : ℕ} {H : ℕ → ℕ → ℝ} {ε : ℕ → ℝ}
    {K : ℕ → Set ℂ} (D : ∀ n, Data (K n) L R)

theorem first (g : ∀ᶠ n in atTop, Arcs (H n) L b e R) (hε : Tendsto ε atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, 0 ≤ ε n ∧ (D n).Dominates (H n) (ε n)) :
    ∀ᶠ n in atTop,
      (D n).q e - (D n).q (e+1) = (D n).q (b+1) - (D n).q b ∧
      (D n).q (e+1) ≤ (D n).q e ∧ (D n).q b ≤ (D n).q (b+1) ∧
      ∀ i, b < i → i ≤ e → (D n).q e ≤ (D n).q i := by
  have ht := hε.const_mul ((R:ℝ)+1)
  rw [mul_zero] at ht
  filter_upwards [g,he, ht.eventually_lt_const zero_lt_one] with n hg hn hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (D n).counts hg hn.2 hn.1 hs
  rw [h₁,h₂]
  exact ⟨rfl,h₃,h₃,h₄⟩

theorem second (g : ∀ᶠ n in atTop, Arcs (H n) L b e R) (hε : Tendsto ε atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, 0 ≤ ε n ∧ (D n).Dominates (H n) (ε n))
    (P : ℕ → ℂ → ℂ) (hp : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (P n) (K n))
    (rel : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ z ∈ frontier (K n),
      ‖P n z - (D n).Y b z/(D n).Y e z‖ ≤ C * ε n * ‖(D n).Y b z/(D n).Y e z‖)
    (tiny : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ z ∈ frontier (K n),
      ε n * max 1 ‖P n z‖ ≤ c * ‖1+P n z‖)
    (nz : ∀ᶠ n in atTop, ∀ z ∈ frontier (K n), 1+P n z ≠ 0) :
    ∀ᶠ n in atTop, let m := (D n).q e - (D n).q (e+1)
      Rouche.count ((D n).T b (e+1)) (K n) + (m:ℤ) =
        Rouche.count (fun z => 1+P n z) (K n) ∧
      (m:ℤ) ≤ Rouche.count (fun z => 1+P n z) (K n) := by
  obtain ⟨C,hC,hr⟩ := rel
  let A := (R:ℝ)+1+2*C
  have ha : 0 < A := by unfold A; positivity
  have ht := hε.const_mul ((R:ℝ)+1)
  have hu := hε.const_mul C
  rw [mul_zero] at ht hu
  filter_upwards [g,he,hp,hr,nz,ht.eventually_lt_const zero_lt_one,
    hu.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    tiny (1/(2*A)) (by positivity)] with n hg hn han hrel hnz hs hd hsmall
  apply (D n).zeros hg hn.2 hn.1 hs hd.le han hrel
  intro z hz
  have hpz := norm_pos_iff.mpr (hnz z hz)
  calc
    _ = A * (ε n * max 1 ‖P n z‖) := by unfold A; ring
    _ ≤ A * (1/(2*A) * ‖1+P n z‖) := mul_le_mul_of_nonneg_left (hsmall z hz) ha.le
    _ = ‖1+P n z‖/2 := by field_simp
    _ < _ := by linarith

end XXZ.Paper117B.LocalCount
