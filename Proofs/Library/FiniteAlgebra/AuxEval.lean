import XXZ.PhaseThreeAuxPhysical

/-! Identification of the polynomial (5) by the symmetric identities
at its two arguments, also when those arguments coalesce. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Auxiliary
open Step37.FcWronskian
variable {p b : ℕ}

theorem pack_eval (n : ℕ) (v : Seq) (z : ℂ) :
    (pack n v).eval z = ∑ i ∈ range (n+1), v i * z^i := by
  simp [pack,eval_finsetSum]

theorem first_eval (x : Idx p b → ℂ) (z : ℂ) {d : ℕ} (hd : p ≤ d) :
    (first x).eval z = ∑ i ∈ range (d+1), (first x).coeff i * z^i := by
  have hh : (first x).eval z = ∑ i ∈ range (p+1), (first x).coeff i * z^i := by
    simp only [first_coeff]
    exact pack_eval _ _ _
  refine hh.trans (sum_subset (range_mono (by omega)) ?_)
  intro i _ hi
  rw [mem_range] at hi
  rw [first_high x i (by omega),zero_mul]

theorem second_eval (c : ℕ → ℕ → ℂ) (x : Idx p b → ℂ) (z : ℂ) :
    (second c x).eval z = ∑ i ∈ range (b+1), (second c x).coeff i * z^i := by
  simp only [second_coeff]
  exact pack_eval _ _ _

private theorem pair_part {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) (x : Idx p b → ℂ) (i j : ℕ) :
    (v-w) * (part (prodK z) (diffK z) x i j).eval y =
      (v-w)*scalar x/2 * ((first x).coeff i*v^i) * ((first x).coeff j*w^j) +
      (v-w)*scalar x/2 * ((first x).coeff i*w^i) * ((first x).coeff j*v^j) +
      (1+y) * ((second (diag (diffK z)) x).coeff i*v^i) * ((first x).coeff j*w^j) -
      (1+y) * ((second (diag (diffK z)) x).coeff i*w^i) * ((first x).coeff j*v^j) := by
  obtain ⟨ha,hb⟩ := kernels_eval hs hp i j
  simp only [part,eval_add,eval_mul,eval_C]
  linear_combination (v-w)*scalar x*(first x).coeff i*(first x).coeff j/2 * ha +
    (second (diag (diffK z)) x).coeff i*(first x).coeff j * hb

private theorem sep_sum (M N : ℕ) (c : ℂ) (u v : Seq) :
    ∑ i ∈ range M, ∑ j ∈ range N, c*u i * v j =
      c * (∑ i ∈ range M, u i) * ∑ j ∈ range N, v j := by
  simp only [mul_sum,sum_mul]
  rw [sum_comm]

theorem q_eval {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) (hpb : p ≤ b) (x : Idx p b → ℂ) :
    (v-w) * (full (prodK z) (diffK z) x).eval y =
      (v-w)*scalar x*(first x).eval v*(first x).eval w +
      (1+y)*((second (diag (diffK z)) x).eval v*(first x).eval w -
        (second (diag (diffK z)) x).eval w*(first x).eval v) := by
  have hz (i j : ℕ) (h : b < i ∨ p < j) :
      (v-w) * (part (prodK z) (diffK z) x i j).eval y = 0 := by
    rcases h with h|h
    · simp [part,first_high x i (by omega),second_high _ x i h]
    · simp [part,first_high x j h]
  simp only [full,eval_finsetSum,mul_sum]
  rw [sum_diagonal p b _ hz]
  let U (z' : ℂ) : Seq := fun i => (first x).coeff i * z'^i
  let V (z' : ℂ) : Seq := fun i => (second (diag (diffK z)) x).coeff i * z'^i
  simp only [pair_part hs hp x,sum_add_distrib,sum_sub_distrib]
  rw [sep_sum (b+1) (p+1) _ (U v) (U w),sep_sum (b+1) (p+1) _ (U w) (U v),
    sep_sum (b+1) (p+1) _ (V v) (U w),sep_sum (b+1) (p+1) _ (V w) (U v)]
  unfold U V
  rw [← first_eval x v hpb,← first_eval x w hpb,← first_eval x v le_rfl,← first_eval x w le_rfl,
    ← second_eval,← second_eval]
  ring

end XXZ.Step61.Auxiliary

