import XXZ.PhaseFourPhysicalData
import XXZ.PhaseFourReindex
import XXZ.PhaseFourFlip

/-! Identify the averaged quantity in step 70 using the eigenlines
of the actual saturated algebra, rather than generic inhomogeneous
solutions. The uniform bound and the window estimates remain inputs. -/
noncomputable section
open Set Filter Real
open scoped Topology
namespace XXZ.Step70.Termwise
open Step33 Step37 Step65 Step65.Ray Step65.Physical Angles Shift Relative
variable {u : ℕ → ℝ} {a c : ℝ}

def admissible (c : ℝ) (n : ℕ) (b : ℝ) := b ∈ Ioo (0:ℝ) (1/2) ∧ Irrational b ∧
  Avoids n (exp (-(c*n))) (2*point b)

def evaluation : Prop := ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
  scatteringIntegral p s = rationalDetValue p s

def estimates (a : ℝ) (s : ∀ n, Data n (u n)) : Prop :=
  ∃ (B C : ℝ) (count : WindowCounts Word),
    (∀ᶠ n in atTop, ∀ i, |(s n).logRate i| ≤ B) ∧
    Occupation a count ∧ FixedWindowEstimate a C count (fun n => (s n).logRate)

def windows : Prop := ∀ a ∈ Ioo (0:ℝ) (1/2), Irrational a →
  ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 a) →
  (∀ n, u n ∈ Ioo (0:ℝ) (1/2) ∧ Irrational (u n)) →
  (∃ c, 0 < c ∧ ∀ᶠ n in atTop, admissible c n (u n)) →
  ∀ s : ∀ n, Data n (u n), estimates a s

theorem mean_limit (he : evaluation) (ha : a ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational a)
    {s : ∀ n, Data n (u n)} (hs : estimates a s)
    (hu : ∀ n, u n ∈ Ioo (0:ℝ) (1/2) ∧ Irrational (u n)) :
    Tendsto (fun n => Jnorm n (u n)) atTop (𝓝 (G a + 2*log (sin (π*a)))) := by
  obtain ⟨B,C,count,h2,ho,h15⟩ := hs
  letI : ∀ n, Nonempty (Word n) := fun n => Fintype.card_pos_iff.mp (by
    rw [sector_card];exact Nat.choose_pos (by omega))
  have hh : Tendsto (fun n => Jnorm n (u n) -
      2*log (sin (π*a)) - (-2*log (sin (π*a)) + branchMean (s n).logRate)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [(s n).mean ⟨(hu n).1.1,by linarith [(hu n).1.2]⟩ (hu n).2]
    ring
  have ht := determinant_rate_of_occupation ha hi he
    (fun n => Jnorm n (u n) - 2*log (sin (π*a))) h2 hh ho h15
  simpa using ht.add_const (2*log (sin (π*a)))

theorem full_limit (he : evaluation) (hw : windows)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational a) (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 a)) (hu' : ∀ᶠ n in atTop, admissible c n (u n)) :
    Tendsto (fun n => Jnorm n (u n)) atTop (𝓝 (G a + 2*log (sin (π*a)))) := by
  classical
  let w (n : ℕ) := if admissible c n (u n) then u n else a
  have h (n) : w n ∈ Ioo (0:ℝ) (1/2) ∧ Irrational (w n) := by
    unfold w
    split
    · rename_i h'; exact ⟨h'.1,h'.2.1⟩
    exact ⟨ha,hi⟩
  have hwu : w =ᶠ[atTop] u := hu'.mono fun _ e => if_pos e
  have ha' : ∀ᶠ n in atTop, admissible c n (w n) := by
    filter_upwards [hu',hwu] with n h1 h2
    rwa [h2]
  let s (n : ℕ) := Classical.choice (exists_data n
    (a:=w n) ⟨(h n).1.1,by linarith [(h n).1.2]⟩ (h n).2)
  have hs := hw a ha hi w (hu.congr' hwu.symm) h ⟨c,hc,ha'⟩ s
  exact (mean_limit he ha hi hs h).congr' (hwu.mono fun n h => congrArg (Jnorm n) h)

end XXZ.Step70.Termwise
end
