import XXZ.PhaseThreeTangentJet
import XXZ.PhaseThreeTangentMark

/-! Step 26. Use the polynomial transfer in the physical TQ identity.
The polynomial and degree estimate are adapted from PhaseThreeFrozenNested.
See also the earlier normalization in ../lean/XXZ/FusionPhysicalSecantTQ.lean,
transfer_row and transfer_jet. Here the exponent of the second summand may
vanish at the last active height. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}


open Polynomial
open FusionPhysicalFrozenShift (height order_height)

theorem Jet.add {a b c d : ℕ → ℂ} {v w u t : ℂ}
    (x : Jet atTop δ a b v w) (y : Jet atTop δ c d u t) :
    Jet atTop δ (fun i => a i + c i) (fun i => b i + d i) (v+u) (w+t) := by
  refine ⟨x.left.add y.left,x.right.add y.right,(x.slope.add y.slope).congr' ?_⟩
  filter_upwards with i
  ring

def transferPoly (f : Fin (2*n) → ℤ) (p : Line n) (r : ℕ) : ℂ[X] :=
  C (p.q^(height f (r+1))) *
    ∑ k ∈ range (2*(2*n)+2+1), (C (p.q^r) * X)^k * C (p.charge k)

theorem transferPoly_degree (f : Fin (2*n) → ℤ) (p : Line n) (r : ℕ) :
    (transferPoly f p r).natDegree ≤ 2*(2*n)+2 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_mul_le.trans
  rw [natDegree_pow,natDegree_C,add_zero]
  exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
    (by simpa using Nat.le_of_lt_succ (mem_range.mp hk))

theorem transferPoly_eval (f : Fin (2*n) → ℤ) (p : Line n) (r : ℕ) (z : ℂ) :
    (transferPoly f p r).eval z = p.q^(height f (r+1)) * p.transfer (p.q^r*z) := by
  simp only [transferPoly,Line.transfer,eval_mul,eval_finsetSum,eval_pow,eval_C,eval_X]

theorem transferPoly_end (f : Fin (2*n) → ℤ) (p : Line n) (r : ℕ) :
    (transferPoly f p r).eval (-1) = Fused.scaledT f p (r+1) := by
  rw [transferPoly_eval,Fused.scaledT,mul_neg_one,Nat.add_sub_cancel]

def advance (f : Fin (2*n) → ℤ) (r : ℕ) : ℤ :=
  order f (r+4:ℕ) - order f r

def extra (f : Fin (2*n) → ℤ) (r : ℕ) : ℂ := if advance f r = 0 then 1 else 0

private theorem advance_limit (h : Pair p p' f b δ D) (r : ℕ) :
    Tendsto (fun i => (p i).q^(advance f r)) atTop (𝓝 (extra f r)) := by
  have ha : 0 ≤ advance f r :=
    sub_nonneg.mpr (sum_le_sum fun k _ => min_le_min_right _ (by omega))
  rcases eq_or_lt_of_le ha with e|e
  · simp only [extra,← e,ite_true,zpow_zero]
    exact tendsto_const_nhds
  simpa [extra,e.ne'] using positive_pow h.small e

theorem extra_zero (f : Fin (2*n) → ℤ) (r : ℕ) (active : 0 < height f (r+1)) :
    extra f r = 0 := by
  obtain ⟨i, hi⟩ := (FusionPhysicalFrozenShift.height_iff _).mp active
  have ha : 0 < advance f r := by
    apply sub_pos.mpr
    apply sum_lt_sum (fun _ _ => min_le_min_right _ (by omega))
    exact ⟨i,mem_univ _,by omega⟩
  exact ite_eq_right ha.ne'

private theorem transfer_div {a b c d e l r t u : ℂ}
    (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hu : u ≠ 0) (ht : t*b = l*a+r*c) :
    (l*(a/d) + r*(u/d)*(c/u))/(b/e) = e/d*t := by
  field_simp
  linear_combination -ht

def tLeft (n r : ℕ) (q z : ℂ) := (leftFactor (2*n) q).eval (q^r*z)
def tRight (f : Fin (2*n) → ℤ) (r : ℕ) (q z : ℂ) :=
  (rightFactor (2*n) q).eval (q^r*z) * q^(advance f r)

theorem transferPoly_at (f : Fin (2*n) → ℤ) (a : Line n) (r : ℕ) (z : ℂ)
    (hb : atShift a f (r+2) z ≠ 0) :
    (transferPoly f a r).eval z =
      (tLeft n r a.q z * atShift a f r z + tRight f r a.q z * atShift a f (r+4) z)
        / atShift a f (r+2) z := by
  have ht := a.tq (a.q^r*z)
  have sh (k:ℕ) : a.q^k*(a.q^r*z) = a.q^(r+k)*z := by rw [pow_add]; ring
  rw [sh 2,sh 4] at ht
  have hw : (height f (r+1):ℤ) = order f (r+2:ℕ) - order f r := by
    rw [← order_height,show ((r+1:ℕ):ℤ)+1 = ((r+2:ℕ):ℤ) by omega,
      show ((r+1:ℕ):ℤ)-1 = r by omega]
  have hn : a.baxter (a.q^(r+2)*z) ≠ 0 := fun h => hb (by
    rw [atShift,zpow_natCast,h,zero_div])
  rw [transferPoly_eval,← zpow_natCast,hw,zpow_sub₀ a.q_ne]
  simp only [tLeft,tRight,advance,atShift,zpow_natCast,zpow_sub₀ a.q_ne]
  exact (transfer_div hn (zpow_ne_zero _ a.q_ne) (zpow_ne_zero _ a.q_ne)
    (zpow_ne_zero _ a.q_ne) ht).symm

theorem transferFactors (h : Pair p p' f b δ D) (r : ℕ) (z : ℂ) :
    Tendsto (fun i => tLeft n r (p i).q z) atTop (𝓝 1) ∧
    Tendsto (fun i => tRight f r (p i).q z) atTop (𝓝 (extra f r)) := by
  have yt := (h.small.pow r).mul_const z
  have l1 := h.small.mul yt
  have l3 := (h.small.pow 3).mul yt
  simp only [zero_mul] at l1
  simp only [zero_pow (by decide : (3:ℕ) ≠ 0),zero_mul] at l3
  have one := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1:ℂ))
  have hl := (one.add l1).mul ((one.sub l3).pow (2*(2*n)+1))
  have hr := ((one.add l3).mul ((one.sub l1).pow (2*(2*n)+1))).mul (advance_limit h r)
  simp only [add_zero,sub_zero,one_pow,one_mul] at hl hr
  simp only [tLeft,tRight,leftFactor,rightFactor,eval_mul,eval_C,eval_X,eval_add,
    eval_sub,eval_one,eval_pow]
  exact ⟨hl,hr⟩

end XXZ.Step61.Fixed.Anchor.RowDiff
