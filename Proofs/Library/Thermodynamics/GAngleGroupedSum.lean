import XXZ.PhaseFourGAngleScatteringSum
import XXZ.PhaseFourGAngleDetSubsequence

/-! Step 69, step69_sum_alt.md (5) to (10). In the terms not containing
derivatives, collect the diagonal once and the later rows twice. The
later rows contribute Tᵢ₊₁. The two last remainders agree. -/
noncomputable section
open Real
namespace XXZ.Step70.Angles

/-- The sign σ in front of the row cancels the σ in t and T.
Thus the signed expression can be evaluated with σ = 1. -/
def scatteringOrdinary (y : ℝ) (u v : ℕ) (A B : ℝ) :=
  let r := scatteringWeight u v A B
  sinh (y-A)/sinh y * r * (sinh A*r + 2*scatteringT ((u:ℝ)+v) v (A-B) B 1)

def scatteringLast (y : ℝ) (u v : ℕ) (A : ℝ) :=
  sinh (y-A)/sinh y * (2*adjCoeff u v - 2*adjCoeff v u)^2 * sinh A^3

theorem scatteringOrdinary_signed (y : ℝ) (u v : ℕ) (A B : ℝ)
    {σ : ℝ} (hσ : σ^2 = 1) :
    let r := scatteringWeight u v A B
    sinh (y-A)/sinh y * σ * r * (σ*sinh A*r +
      2*scatteringT ((u:ℝ)+v) v (A-B) B σ) = scatteringOrdinary y u v A B := by
  rcases sq_eq_one_iff.mp hσ with h|h <;> subst σ <;>
    simp only [scatteringOrdinary,scatteringT] <;> ring

private theorem coth_mul_sinh {y A : ℝ} (hy : 0 < y) (hA : 0 < A) :
    (angleCoth A - angleCoth y) * sinh A = sinh (y-A)/sinh y := by
  have hY := sinh_pos_iff.mpr hy
  have hX := sinh_pos_iff.mpr hA
  unfold angleCoth
  rw [sinh_sub]
  field_simp

theorem scatteringOrdinary_eq {y A : ℝ} {u v : ℕ} (hy : 0 < y) (hA : 0 < A)
    (hu : 0 < u) (hv : 0 < v) (B : ℝ) :
    scatteringOrdinary y u v A B =
    (angleCoth A - angleCoth y) * (adjSquare u v A B - adjSquare (u+v) v (A-B) B) := by
  have h1 := scatteringT_sq hu hv A B (σ:=1) (by norm_num)
  have h2 := scatteringT_sq (Nat.add_pos_left hu v) hv (A-B) B (σ:=1) (by norm_num)
  rw [Nat.cast_add] at h2
  have ht := scatteringT_sub (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr hv) A B 1
  have hs := eq_add_of_sub_eq ht
  simp only [scatteringOrdinary,← h1,← h2,hs,← coth_mul_sinh hy hA]
  ring

theorem scatteringLast_eq {y A : ℝ} (hy : 0 < y) (hA : 0 < A) (u v : ℕ) :
    scatteringLast y u v A = (angleCoth A - angleCoth y)*adjSquare u v A A := by
  rw [scatteringLast,← coth_mul_sinh hy hA,adjSquare]
  ring

def scatteringRemainderTail (y z : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,u,v,A,_ => scatteringLast y u v (A*z)
  | k+1,u,v,A,B =>
    if B < A then
      scatteringOrdinary y u v (A*z) (B*z) + scatteringRemainderTail y z k (u+v) v (A-B) B
    else if A < B then
      scatteringOrdinary y v u (B*z) (A*z) + scatteringRemainderTail y z k (v+u) u (B-A) A
    else scatteringLast y u v (A*z)

theorem scatteringRemainderTail_tie {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    {A : ℕ} (hA : 0 < A) (k u v : ℕ) :
    scatteringRemainderTail y z k u v A A =
      quadraticTail z k u v A A - angleCoth y * adjSquare u v (A*z) (A*z) := by
  have he : scatteringRemainderTail y z k u v A A = scatteringLast y u v (A*z) := by
    cases k <;> simp [scatteringRemainderTail]
  rw [he,scatteringLast_eq hy (by positivity),quadraticTail_tie,sub_mul]

theorem scatteringRemainderTail_eq {y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    {A B u v : ℕ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (k : ℕ) (hk : A+B ≤ k+2) :
    scatteringRemainderTail y z k u v A B =
      quadraticTail z k u v A B - angleCoth y * adjSquare u v (A*z) (B*z) := by
  induction k generalizing u v A B with
  | zero =>
    have he : B = A := by omega
    subst B
    exact scatteringRemainderTail_tie hy hz hA 0 u v
  | succ k ih =>
    rcases lt_trichotomy B A with h|h|h
    · have hi := ih (A:=A-B) (B:=B) (u:=u+v) (v:=v) (by omega) hB (by omega) hv (by omega)
      rw [scatteringRemainderTail,ite_eq_left h,quadraticTail,ite_eq_left h,
        scatteringOrdinary_eq hy (by positivity) hu hv,hi,Nat.cast_sub h.le,sub_mul (A:ℝ) B z]
      ring
    · subst B
      exact scatteringRemainderTail_tie hy hz hA (k+1) u v
    · have hi := ih (A:=B-A) (B:=A) (u:=v+u) (v:=u) (by omega) hA (by omega) hu (by omega)
      rw [scatteringRemainderTail,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,
        quadraticTail,ite_eq_right (not_lt.mpr h.le),ite_eq_left h,
        scatteringOrdinary_eq hy (by positivity) hv hu,hi,Nat.cast_sub h.le,sub_mul (B:ℝ) A z,
        adjSquare_swap u v]
      ring

def scatteringRemainder (p s : ℕ) (z : ℝ) :=
  scatteringRemainderTail (s*z) z (s-2) 1 1 (s-p) p

theorem scatteringRemainder_eq {p s : ℕ} (hp : 0 < p) (hs : p < s) {z : ℝ} (hz : 0 < z) :
    scatteringRemainder p s z = quadratic p s z := by
  have hs' := hp.trans hs
  exact scatteringRemainderTail_eq (A:=s-p) (B:=p) (u:=1) (v:=1)
    (show 0 < (s:ℝ)*z by positivity) hz (by omega) hp (by decide) (by decide)
    (s-2) (by omega)

end XXZ.Step70.Angles
end

/-! Step 69, step69_sum_alt.md (2),(5) to (1) after collecting terms.
The equivalence of the original angular sums to the grouped expression
and the Fourier calculation of Step 68 remain explicit hypotheses. -/
noncomputable section
open Real Set MeasureTheory
namespace XXZ.Step70.Angles

/-- The grouped form of Step 69 (2),(5). For each ordinary row this
includes the value and first derivative of the balance (8). -/
def GroupedNumerator (p s : ℕ) (z N : ℝ) : Prop :=
  let A := ((s-p:ℕ):ℝ)*z
  let B := (p:ℝ)*z
  ∃ (e : EndRows) (M : ℝ) (k : ℕ) (u : ℕ → PartialSums) (j : ℕ → ScatteringRow),
    e.Valid s (sinh z) (cosh z) (sinh (A+B)) ∧
    u 0 = initialSums A B ∧ u k = e.sums M (sinh z) (cosh z) ∧
    (∀ i < k, u (i+1) = (j i).next (u i)) ∧ (∀ i < k, (j i).Balanced (u i)) ∧
    N / sinh (s*z) = scatteringTerms A B (sinh z) (cosh z) s e M k u j + scatteringRemainder p s z

theorem GroupedNumerator.eval {p s : ℕ} (hp : 0 < p) (hs : p < s) {z N : ℝ} (hz : 0 < z)
    (h : GroupedNumerator p s z N) :
    N / sinh (s*z) = sinhSum s (bCoeff p s) z := by
  obtain ⟨e,M,k,u,j,he,h₀,hk,hn,hb,hN⟩ := h
  have h0 : 0 < ((s-p:ℕ):ℝ)*z + (p:ℝ)*z := by positivity
  rw [hN,scatteringTerms_eq_zero h0 he M k u j h₀ hk hn hb,zero_add,
    scatteringRemainder_eq hp hs hz,quadratic_eq_sinhSum hp hs hz]

theorem G_of_grouped_numerator {p s : ℕ} (hp : 0 < p) (hs : p < s) {N : ℝ → ℝ}
    (hN : ∀ z : ℝ, 0 < z → GroupedNumerator p s z (N z)) :
    IntegrableOn (fun z : ℝ => N z / sinh (s*z)^3 / z) (Ioi 0) ∧
      (∫ z in Ioi (0:ℝ), N z / sinh (s*z)^3 / z) = G ((p:ℝ)/s) :=
  G_of_numerator hp hs fun z hz => (hN z hz).eval hp hs hz

theorem detIntegral_G_of_grouped {α : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hi : Irrational α)
    (N : ℕ → ℕ → ℝ → ℝ)
    (hN : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      ∀ z : ℝ, 0 < z → GroupedNumerator p s z (N p s z))
    (hI : ∀ p s : ℕ, 0 < p → 2*p < s → Nat.Coprime p s →
      (∫ z in Ioi (0:ℝ), N p s z / sinh (s*z)^3 / z) = rationalDetValue p s) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α := by
  refine detIntegral_G_of_numerator hα hi N ?_ hI
  intro p s hp hs hr z hz
  exact (hN p s hp hs hr z hz).eval hp (by omega) hz

end XXZ.Step70.Angles
end
