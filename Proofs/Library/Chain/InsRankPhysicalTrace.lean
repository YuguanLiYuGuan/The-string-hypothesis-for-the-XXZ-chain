import InsRankPhysicalIntegral

/-! Normalize the iterated insertion integrals by the free spin partition
function. The scalar is attached once, for the full chain of n+1 sites.
These formulas concern the transfer numerators; identifying them with
the corresponding matrix traces with insertions is a separate identity. -/
noncomputable section
open MeasureTheory
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Gibbs Gibbs.Bond
set_option maxHeartbeats 950000
variable {d e : ℕ} {F : H} {f : Triple → ℂ}

def pref (w : Params) (n : ℕ) : ℂ := Complex.exp (-w.2 * ((n+1:ℕ):ℂ) / 2)

theorem den_spin (Δ : ℝ) (w : Params) (n : ℕ) :
    matrixPairZ Δ (n+1) w = pref w n * den Δ w n := by
  rw [physical_pair_trace Δ (n+1) (by omega),pairTrace,Nat.add_sub_cancel]
  rfl

theorem den_spin_real (b Δ z : ℝ) (n : ℕ) :
    (partition (freeExponent b z Δ (n+1)) : ℂ) = pref (b,z) n * den Δ (b,z) n :=
  (matrixPairZ_partition b Δ z (n+1)).symm.trans (den_spin Δ (b,z) n)

theorem den_real_ne (b Δ z : ℝ) (n : ℕ) : den Δ (b,z) n ≠ 0 := by
  have h := Complex.ofReal_ne_zero.mpr (partition_pos (free_self b z Δ (n+1))).ne'
  rw [den_spin_real] at h
  exact (mul_ne_zero_iff.mp h).2

theorem normalize (Δ : ℝ) (w : Params) (n : ℕ) (a : ℂ) :
    a / den Δ w n = pref w n * a / matrixPairZ Δ (n+1) w := by
  rw [den_spin, mul_div_mul_left _ _ (show pref w n ≠ 0 from Complex.exp_ne_zero _)]

theorem one_spin_integral (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical d) :
    let n := p+(d+1)+q
    physicalOne Δ w p q X = pref w n *
      (∫ s, leftDensity Δ w p s * (∫ r, kernel (physical d) X w.1 w.2 Δ (s,r) *
        rightDensity Δ w q r ∂siteLaw) ∂siteLaw) / matrixPairZ Δ (n+1) w := by
  intro n
  rw [physicalOne,one,one_integral,normalize]

theorem two_spin_integral (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical d) (Y : Physical e) :
    let n := p+(d+1)+m+(e+1)+q
    physicalTwo Δ w p m q X Y = pref w n *
      (∫ s, leftDensity Δ w p s * (∫ r, kernel (physical d) X w.1 w.2 Δ (s,r) *
        afterBlock Δ w m q Y r ∂siteLaw) ∂siteLaw) / matrixPairZ Δ (n+1) w := by
  intro n
  rw [physicalTwo,two,two_integral,normalize]

/-- Equivalently, leave the p left links as row integrals, starting
with the atom at the empty record. -/
theorem left_rows (Δ : ℝ) (w : Params) (p : ℕ) (hf : ⇑F =ᵐ[siteLaw] f) :
    pairLeft w ((pairStep Δ w ^ p) F) =
      row w.1 0 w.2 (rows Δ w p f) (base false) := by
  rw [pairLeft,ContinuousLinearMap.comp_apply,readBase_apply]
  exact at_atom (mass_base false) ((oneStep_ae w.1 0 w.2 _).trans
    (row_congr _ _ _ (rows_ae Δ w p hf)))

theorem left_rows_real (b Δ z : ℝ) (p : ℕ) (hf : ⇑F =ᵐ[siteLaw] f) :
    pairLeft (b,z) ((pairStep Δ (b,z) ^ p) F) =
      ∫ s, (leftWeight b z s : ℂ) * rows Δ (b,z) p f s ∂siteLaw := by
  have hl : pairLeft (b,z) = leftEnd b z := by
    simp only [pairLeft,pairStep,left_read,complexLeft_real]
  rw [hl,leftEnd_apply]
  apply integral_congr_ae
  filter_upwards [rows_ae Δ (b,z) p hf] with s hs
  rw [hs]

theorem one_real_integral (b Δ z : ℝ) (p q : ℕ) (X : Physical d) :
    let n := p+(d+1)+q
    physicalOne Δ (b,z) p q X = pref (b,z) n *
      (∫ s, (leftWeight b z s : ℂ) *
        rows Δ (b,z) p (blockRow Δ (b,z) X (rightDensity Δ (b,z) q)) s ∂siteLaw) /
      (partition (freeExponent b z Δ (n+1)) : ℂ) := by
  intro n
  rw [physicalOne,one,left_rows_real b Δ z p
    (blockRow_ae Δ (b,z) X (rightDensity_ae Δ (b,z) q)),normalize,matrixPairZ_partition]

theorem two_real_integral (b Δ z : ℝ) (p m q : ℕ) (X : Physical d) (Y : Physical e) :
    let n := p+(d+1)+m+(e+1)+q
    physicalTwo Δ (b,z) p m q X Y = pref (b,z) n *
      (∫ s, (leftWeight b z s : ℂ) *
        rows Δ (b,z) p (blockRow Δ (b,z) X (afterBlock Δ (b,z) m q Y)) s ∂siteLaw) /
      (partition (freeExponent b z Δ (n+1)) : ℂ) := by
  intro n
  rw [physicalTwo,two,left_rows_real b Δ z p
    (blockRow_ae Δ (b,z) X (afterBlock_ae Δ (b,z) m q Y)),normalize,matrixPairZ_partition]

#print axioms den_real_ne
#print axioms one_spin_integral
#print axioms two_spin_integral
#print axioms left_rows
#print axioms one_real_integral
#print axioms two_real_integral
end XXZ.AnnalsGibbs.Original.Insertion
end
