import XXZ.PhaseFourGAngleWAngle

/-! Step 69, step69_sum_alt.md (2). The full ordered double sum
is equal to the sum with symmetric W. We retain the zero rows in
the rational list to use exactly the same index set as in step 70. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles
namespace StringAngles

section General
variable {R : ℕ → DetRow} {a Y : ℝ}

theorem weighted_pair_sum (h : ∀ i, (R i).Symmetric) (ha : 0 < a)
    (d : ℕ → ℝ → ℝ) (α : ℝ) (J : Finset ℕ) :
    (∑ i ∈ J, ∑ j ∈ J, pairAmplitude α (R i) (R j) (d i) (d j) a) =
      (∑ i ∈ J, ∑ j ∈ J, d i a * d j a * W (R i).len (R j).len
        (rowFactor α (R i) (R j) a))/2 := by
  let U (i j : ℕ) := pairAmplitude α (R i) (R j) (d i) (d j) a
  have he (i j : ℕ) : d i a * d j a * W (R i).len (R j).len
        (rowFactor α (R i) (R j) a) = U i j + U j i :=
    (pairAmplitude_symmetric (h i) (h j) ha α (d i) (d j)).symm
  have hc : (∑ i ∈ J, ∑ j ∈ J, U j i) = ∑ i ∈ J, ∑ j ∈ J, U i j := Finset.sum_comm
  simp only [he,Finset.sum_add_distrib,hc]
  unfold U
  ring

def linearRows (J : Finset ℕ) (R : ℕ → DetRow) (d : ℕ → ℝ → ℝ) (α a Y : ℝ) :=
  -2 * ∑ i ∈ J, (R i).len * (Y * d i a) * (Y * angleFactor ((R i).endpoint α) a)

def quadraticRows (J : Finset ℕ) (R : ℕ → DetRow) (d : ℕ → ℝ → ℝ) (α a Y : ℝ) :=
  (∑ i ∈ J, ∑ j ∈ J, (Y*d i a) * (Y*d j a) *
    (Y * W (R i).len (R j).len (rowFactor α (R i) (R j) a)))/(2*Y)

theorem linearRows_eq (J : Finset ℕ) (R : ℕ → DetRow) (d : ℕ → ℝ → ℝ) (α a Y : ℝ) :
    linearRows J R d α a Y = Y^2 * ∑ i ∈ J, singleAmplitude α (R i) (d i) a := by
  rw [linearRows,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singleAmplitude]
  ring

theorem quadraticRows_eq (h : ∀ i, (R i).Symmetric) (ha : 0 < a) (hY : 0 < Y)
    (d : ℕ → ℝ → ℝ) (α : ℝ) (J : Finset ℕ) :
    quadraticRows J R d α a Y =
      Y^2 * ∑ i ∈ J, ∑ j ∈ J, pairAmplitude α (R i) (R j) (d i) (d j) a := by
  rw [quadraticRows,weighted_pair_sum h ha]
  simp only [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

end General

def rowQuotient (p s : ℕ) (z : ℝ) :=
  let α := (p:ℝ)/s
  let J := Finset.range (s+2)
  let R := rationalRow α s
  let d := rationalTransform α s
  let a := (s:ℝ)/π*z
  let Y := sinh (s*z)
  2*Y*cosh (s*z-2*p*z) + linearRows J R d α a Y + quadraticRows J R d α a Y -
    2*sinh z*cosh z/s

theorem rationalRow_symm {p s : ℕ} (hp : 0 < p) (hs : p < s) (n : ℕ) :
    (rationalRow ((p:ℝ)/s) s n).Symmetric := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (hp.trans hs)
  have hα : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hs').mpr (by exact_mod_cast hs)⟩
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hα
  have h0 : R ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hR⟩
  exact rationalRow_symmetric (rationalRow_bounded hα h0 (by linarith) h2.le (by omega) n)

theorem directQuotient_eq_row {p s : ℕ} (hp : 0 < p) (hs : p < s) {z : ℝ} (hz : 0 < z) :
    directQuotient p s z = rowQuotient p s z := by
  have hY := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (hp.trans hs)) hz)
  have ha := mul_pos (div_pos (Nat.cast_pos.mpr (hp.trans hs)) pi_pos) hz
  simp only [directQuotient,axisAmplitude,rowQuotient,linearRows_eq,
    quadraticRows_eq (rationalRow_symm hp hs) ha hY]
  ring

theorem scatteringIntegral_eq_of_rows {p s : ℕ} (hp : 0 < p) (hs : p < s) (hr : Nat.Coprime p s)
    (h : ∀ z : ℝ, 0 < z → scatteringQuotient p s z = rowQuotient p s z) :
    scatteringIntegral p s = rationalDetValue p s :=
  scatteringIntegral_eq_of_direct hp hs hr fun z hz =>
    (h z hz).trans (directQuotient_eq_row hp hs hz).symm

end StringAngles
end XXZ.Step70.Angles
