import XXZ.PhaseThreeOrbitDistinct
import XXZ.PhaseThreeOrbitExpansion

/-! Step 60 finitebranch (2). Interpolating on a full orbit replaces
identification of the fixed field of the dihedral group. -/
noncomputable section
open Complex Polynomial Filter Finset
open scoped Real Topology
namespace XXZ.Step60.Fusion
open Step37 FcWronskian
variable {η : ℂ} {m d : ℕ} {q r : ℂ[X]}

theorem positive_ext {p b : ℂ[X]}
    (h : ∀ u : ℂ, 0 < u.re → p.eval (s u) = b.eval (s u)) : p = b := by
  by_contra he
  obtain ⟨u,hu,h0⟩ := dense_iff_inter_open.mp (dense_eval 0 (p-b) (sub_ne_zero.mpr he))
    {v : ℂ | 0 < v.re} (isOpen_lt continuous_const continuous_re)
    ⟨1,by simp⟩
  change (p-b).eval (s (u+(0:ℂ)/2)) ≠ 0 at h0
  rw [zero_div,add_zero,eval_sub,sub_eq_zero.mpr (h u hu)] at h0
  exact h0 rfl

set_option maxHeartbeats 500000 in
theorem EqualShifts.ratio (he : EqualShifts q r η) (hr : r ≠ 0)
    (hm : 0 < m) (hp : η.re = 0) (hd : (m:ℂ)*η=(d:ℂ)*π*I)
    (ho : ∀ k : ℕ, 0 < k → k < m → sinh ((k:ℂ)*η) ≠ 0) :
    ∃ A B : ℂ[X], B ≠ 0 ∧ q * B.comp (orbitZ m) = r * A.comp (orbitZ m) := by
  obtain ⟨hM,hD⟩ := orbitZ_monic hm
  obtain ⟨a,ha⟩ := expand_monic hM hD hm q
  obtain ⟨b,hb⟩ := expand_monic hM hD hm r
  obtain ⟨i,hi,hb'⟩ : ∃ i, i < m ∧ b i ≠ 0 := by
    by_contra! hn
    apply hr
    rw [hb]
    exact sum_eq_zero fun j hj => by rw [hn j (mem_range.mp hj),zero_comp,zero_mul]
  refine ⟨a i,b i,hb',positive_ext ?_⟩
  intro v hv
  let z := (orbitZ m).eval (s v)
  let c (k : ℕ) := q.eval (s v) * (b k).eval z - r.eval (s v) * (a k).eval z
  rw [eval_mul,eval_comp,eval_mul,eval_comp]
  apply sub_eq_zero.mp
  refine eval_separate hm (orbit_nodes hp ho hv) c ?_ i hi
  intro j
  let x := s (v + (j.val:ℂ)*η)
  have hh : r.eval x * q.eval (s v) - q.eval x * r.eval (s v) = 0 :=
    sub_eq_zero.mpr (he.iterate hr _ _).symm
  have ha' : q.eval x = ∑ k ∈ range m,(a k).eval z * x ^ k := by
    rw [ha]
    simp only [x,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_comp,orbitZ_shift hd,z]
  have hb'' : r.eval x = ∑ k ∈ range m,(b k).eval z * x ^ k := by
    rw [hb]
    simp only [x,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_comp,orbitZ_shift hd,z]
  rw [ha',hb'',mul_comm _ (q.eval _),mul_comm _ (r.eval _)] at hh
  simpa only [c,sub_mul,mul_assoc,sum_sub_distrib,← Finset.mul_sum] using hh

end XXZ.Step60.Fusion

