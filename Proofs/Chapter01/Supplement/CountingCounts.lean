import AFYPairs

set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
open Main Lines Lim Axis Inv Seg LinesAxis Six
open scoped LogQuad

variable {J f : ℝ} {e : Boundary} (B : ∀ n, JointBasis J f 1 e n)
  {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Unit}
  {P : ∀ n, Measure (Spins (n+2))} {l T : ℕ → ℝ → ℝ}

/-- Each minority spin gives one physical root, independent of the number of reflected copies. -/
theorem root_number (hJ : J ≠ 0) (hp : P ∈ Laws B 0 0 (1/2)) :
    Regime.RootNumber P (e.conv J false 0) (fun n i => e.r * (B n).minority i) (1/2) := by
  rcases hp with ⟨M,hM,hm,rfl⟩ | rfl
  · simpa only [Regime.RootNumber, Boundary.conv_r] using
      rootNumber_sector (b:=0) (z:=0) B J false hM le_rfl hm
  · exact rootNumber_gibbs B le_rfl
      (number_limit (neg:=false) hJ B (half_filling 1 0)) (Boundary.conv_r ..)

theorem minority_limit_law (hJ : J ≠ 0) (hp : P ∈ Laws B 0 0 (1/2)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P n {i | ε ≤ |((B n).minority i : ℝ) / (n+2 : ℕ) - 1/2|}) atTop (𝓝 0) := by
  have hr : (0:ℝ) < e.r := by cases e <;> norm_num [Boundary.r]
  have hn := root_number B hJ hp ε hε
  simpa only [Boundary.conv_r, Nat.cast_mul, mul_div_mul_left _ _ hr.ne'] using hn

theorem fraction_limit (hJ : J ≠ 0) (hp : P ∈ Laws B 0 0 (1/2))
    (he : Equilibrium l T) {S : ∀ n i, StringsAt (e.r * (B n).minority i)}
    (hs : rational.StringsCover P (e.conv J false 0) w (fun j : ℕ => j) angle (particle l T) S)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P n {i | ε ≤ |2 * (count (S n i) : ℝ) / (B n).minority i - 1/6|}) atTop (𝓝 0) := by
  have hf := fraction_every_isotropic he.nonlinear he.linear (ρ:=particle l T) (fun _ _ => rfl)
    hs (root_number B hJ hp) (j:=2) (by norm_num) hε
  simpa only [count, minority_div B, Nat.cast_ofNat, show (2:ℝ) / ((2+1) * (2+2)) = 1/6 by norm_num] using hf

#print axioms root_number
#print axioms minority_limit_law
#print axioms fraction_limit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.TwoStrings
end
