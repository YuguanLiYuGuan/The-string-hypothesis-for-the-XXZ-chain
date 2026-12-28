import ReadReflect
import Bridge.LinesAxis

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.Reading
open Main Lim Bax Main.Regime
open scoped Real
open Q.Generic.ABA.Limit (s)

variable {L m k : ℕ} {vec : Spins L → ℂ} {a b u v : ℝ} {rev : ℕ → Bool}

theorem line_evenZ {z : ℂ} {R : Regime} {w : Fin m → ℂ ⊕ R.E}
    (hw : LinesAxis.IsLineZ z R L k (.fields a b) vec w) : ∀ x, R.Q w (-x) = R.Q w x := by
  obtain ⟨f,q,C,_,_,hn,h⟩ := hw
  intro x
  apply mul_left_cancel₀ hn
  rw [← h, ← h, LinesAxis.eval_eqZ, LinesAxis.eval_eqZ]
  change (∑ i : Fin (k+1), (s z (-x/2) ^ 2) ^ (i:ℕ) * q i) =
    ∑ i : Fin (k+1), (s z (x/2) ^ 2) ^ (i:ℕ) * q i
  simp [neg_div, LinesAxis.s_odd]

theorem line_split {α : ℝ} {w : Fin m → ℂ ⊕ Bool}
    (hw : Lines.IsLine L k (π * α) (.fields a b) vec w) :
    split (hyperbolic α) (.opened u v rev) w := by
  obtain ⟨f,q,C,_,_,hn,h⟩ := hw
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero] at h
  apply plane_split
  intro x
  apply mul_left_cancel₀ hn
  rw [← h, ← h, Lines.eval_eq, Lines.eval_eq]
  change (∑ i : Fin (k+1), (Complex.sinh (-x/2) ^ 2) ^ (i:ℕ) * q i) =
    ∑ i : Fin (k+1), (Complex.sinh (x/2) ^ 2) ^ (i:ℕ) * q i
  simp [neg_div,Complex.sinh_neg]

theorem line_split_axis {Δ : ℝ} {w : Fin m → ℂ ⊕ Bool}
    (hw : LinesAxis.IsLineZ Complex.I (trigonometric Δ) L k (.fields a b) vec w) :
    split (trigonometric Δ) (.opened u v rev) w := axis_split Δ w (line_evenZ hw)

theorem line_split_rat {w : Fin m → ℂ ⊕ Unit}
    (hw : LinesAxis.IsLineZ 0 rational L k (.fields a b) vec w) :
    split rational (.opened u v rev) w := rational_split w (line_evenZ hw)

theorem upper {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, MeasureTheory.Measure (Ω n)}
    {R : Regime} {e : Bdry} {M : ∀ n, Ω n → ℕ} {w : ∀ n i, Fin (e.r * M n i) → ℂ ⊕ R.E}
    {ι : Type*} {len : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ} {A : ∀ n, Ω n → ι → Set ℝ}
    {h : ℕ → ℝ} {S : ∀ n i, Choice len (e.r * M n i)}
    (H : DeterministicStrings R P e w len θ ρ A h S)
    (hs : e.r = 2 → ∀ n i, split R e (w n i)) (n : ℕ) (i : Ω n) :
    (∑ s, len ((S n i).typ s)) ≤ M n i := by
  by_cases ho : e.r = 2
  · have hh := member_bound (S n i) (hs ho n i) (fun j => (H.precision n i j).2.2.1)
    conv_rhs at hh => rw [ho]
    exact Nat.le_of_mul_le_mul_left hh (by decide)
  · have hr : e.r = 1 := by cases e <;> simp_all [Bdry.r]
    have hh := Fintype.card_le_of_injective _ (S n i).inj
    simpa [Fintype.card_sigma,hr] using hh

#print axioms line_evenZ
#print axioms line_split
#print axioms line_split_axis
#print axioms line_split_rat
#print axioms upper
end XXZ.AnnalsGibbs.TBA.Bridge.Six.Reading
end
