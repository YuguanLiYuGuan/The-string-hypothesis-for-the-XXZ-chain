import XXZ.PhaseFourFusionMean

/-! Step 70 §3.2. The enclosing segment depends on the point and the
finite block. The strips are only required for each fixed finite segment. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Fusion

def Geometry (x : ℤ → ℝ) : Prop :=
  Function.Injective x ∧ (∀ i, 0 < x i) ∧
    (∀ ε > (0:ℝ), ∃ i < (0:ℤ), x i < ε) ∧
    (∀ ε > (0:ℝ), ∀ j : ℤ, ∃ i > j, x i < ε)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
def exceptions (F : ℕ → α → Data) (x : α → ℤ → ℝ) (δ : ℕ → ℝ)
    (d : ℤ) (n b : ℕ) := {a | Bad (F n a) (x a) (δ n) d b}

theorem exception_area {x : α → ℤ → ℝ} {F : ℕ → α → Data} {δ : ℕ → ℝ}
    {d : ℤ} (hd : 0 < d)
    (hm : ∀ n b, MeasurableSet (exceptions F x δ d n b))
    (he : ∀ n b, μ (exceptions F x δ d n b) = μ (exceptions F x δ d n 0))
    (hg : ∀ᵐ a ∂μ, Geometry (x a))
    (hs : ∀ᵐ a ∂μ, ∀ i j, Allowed (x a) i j → ∀ᶠ n in atTop, Strip (F n a) (x a) (δ n) i j) :
    Tendsto (fun n => μ.real (exceptions F x δ d n 0)) atTop (𝓝 0) := by
  let f (n b : ℕ) := (exceptions F x δ d n b).indicator (fun _ => (1:ℝ))
  have hme (n b : ℕ) : Integrable (f n b) μ :=
    (integrable_const (1:ℝ)).indicator (hm n b)
  have hi (n b : ℕ) : (∫ a, f n b a ∂μ) = μ.real (exceptions F x δ d n b) := by
    unfold f
    rw [integral_indicator (hm n b)]
    simp
  simp_rw [←hi]
  apply average_zero (F:=f) hme
  · intro n b a
    unfold f
    rw [Set.indicator_apply]
    split <;> simp
  · intro n b
    rw [hi,hi,Measure.real,Measure.real,he n b]
  intro N
  filter_upwards [hg,hs] with a ha hb
  obtain ⟨inj,hp,hl,hr⟩ := ha
  obtain ⟨i,j,hi,hj,hij⟩ := enclose (x a) hp hl hr (b:=N+d) (by omega)
  filter_upwards [hb i j hij] with n hn
  have h := count_le_one inj hij hn (N:=N) (d:=d) hi (by omega)
  have hh : ∑ b ∈ Finset.range N, f n b a =
      (((Finset.range N).filter fun b : ℕ => Bad (F n a) (x a) (δ n) d b).card:ℝ) := by
    simp only [f,Set.indicator_apply,exceptions,Set.mem_setOf_eq,←Finset.sum_filter]
    simp
  rw [hh]
  exact_mod_cast h

end XXZ.Step70.Fusion
