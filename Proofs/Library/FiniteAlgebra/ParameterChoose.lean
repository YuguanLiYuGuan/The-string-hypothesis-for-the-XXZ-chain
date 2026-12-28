import XXZ.PhaseThreeParameterMinor
import XXZ.PhaseThreeUniformFrame
import XXZ.PhaseThreeUniformHigh

/-! Pick the minor only once. Its rows retain the uniform projection
estimates on the entire real line, even if its value vanishes elsewhere.
The row selection is the one in PhaseThreeWedgeRank, with the selected
output words kept fixed. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

def SmallRow (z : Word n → ℤ) := ∀ j, |realVector z j| ≤ 1

theorem select_word (U : Mat n) (hU : Uᵀ * U = 1) (i : Word n) :
    ∃ z : Word n → ℤ, (Uᵀ *ᵥ realVector z) i ≠ 0 ∧ SmallRow z := by
  have h : ∑ t, U t i * U t i = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrArg (fun M : Mat n => M i i) hU
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  refine ⟨Pi.single t 1, ?_, ?_⟩
  · have he : realVector (Pi.single t 1) = Pi.single t 1 := by
      ext s; by_cases hs : s = t <;> simp [realVector, hs]
    rw [he, mulVec_single_one]
    exact left_ne_zero_of_mul ht
  · intro s
    by_cases hs : s = t <;> simp [realVector, hs]

theorem to_integer {v : Word n → ℝ} (h : UniformInput v) :
    ∃ z : Word n → ℤ, realVector z = v ∧ SmallRow z := by
  have h₀ (s : Word n) : ∃ z : ℤ, (z : ℝ) = v s ∧ |(z : ℝ)| ≤ 1 := by
    have he := h.1 s
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he
    · exact ⟨-1, by norm_num [he]⟩
    · exact ⟨0, by norm_num [he]⟩
    · exact ⟨1, by norm_num [he]⟩
  choose z h₁ h₂ using h₀
  exact ⟨z, funext h₁, h₂⟩

structure Choice (a : OrderBasis n) (x : ℝ) where
  G : Finset (Word n)
  z : Word n → Word n → ℤ
  f : Word n → Word n
  small : ∀ i, SmallRow (z i)
  good : ∀ i ∈ G, UniformInput (realVector (z i))
  ne : Minor a f z x ≠ 0

theorem choose_minor (a : OrderBasis n) (hn : 2 ≤ n) (x : ℝ) {k : ℕ}
    (y : Fin k → Word n → ℝ) (T : Fin k → Mat n)
    (good : ∀ i, UniformInput (y i)) (ht : ∀ i, T i ∈ directAt n x)
    (hi : LinearIndependent ℝ (fun i => T i *ᵥ y i)) :
    ∃ c : Choice a x, k ≤ c.G.card := by
  classical
  obtain ⟨r,hr,eq⟩ := orderGram_multiple a
  obtain ⟨U,β,E,hU,hA,_,hd⟩ := orderAt_frame (by omega) x a (gram_ne hr eq x)
  choose d he using fun i => hd _ (ht i)
  choose z hz hsmall using fun i => to_integer (good i)
  let G := univ.filter fun j => ∃ i, (Uᵀ *ᵥ realVector (z i)) j ≠ 0
  have hli : LinearIndependent ℝ (fun i => (U * Matrix.diagonal (d i) * Uᵀ) *ᵥ realVector (z i)) := by
    simp_rw [←he,hz]
    exact hi
  have hc := active_card U z d hli G (fun i j h => mem_filter.mpr ⟨mem_univ j,i,h⟩)
  have hh (j : Word n) : ∃ b : Word n → ℤ, (Uᵀ *ᵥ realVector b) j ≠ 0 ∧
      SmallRow b ∧ (j ∈ G → UniformInput (realVector b)) := by
    by_cases hj : j ∈ G
    · obtain ⟨i,h⟩ := (mem_filter.mp hj).2
      exact ⟨_,h,hsmall i,fun _ => by rw [hz];exact good _⟩
    obtain ⟨b,ne,sm⟩ := select_word U hU j
    exact ⟨b,ne,sm,fun h => (hj h).elim⟩
  choose b hne hs hv using hh
  obtain ⟨f,hf⟩ := exists_word_rows U hU b hne
  have hb := obs_det_frame_ne_zero _ U β hU hA (gram_ne hr eq x)
  have non : Minor a f b x ≠ 0 := by
    rw [coordinate x U β hA]; exact mul_ne_zero hf hb
  exact ⟨⟨G,b,f,hs,hv,non⟩,by simpa only [Fintype.card_fin] using hc⟩

end XXZ.Step61.Fixed.Uniform

