import AnnalsGibbs.NormConjugate

/-! Inverse of the auxiliary metric in the original bases.
The flip carries the inverse of both diagonal weights. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Complex
variable {ρ : ℕ → ℝ} {w ε : ℂ}

def weight (ρ : ℕ → ℝ) (p : DoubleIndex m m) : ℂ :=
  (ρ p.1.val : ℂ)⁻¹ * (ρ p.2.val : ℂ)⁻¹

def flipD (m : ℕ) (ρ : ℕ → ℝ) : PairMatrix m m :=
  Matrix.of fun p q => if p.swap=q then weight ρ p else 0

theorem flip_left (A : WideMatrix m m) (b c : Bool) (p q : DoubleIndex m m) :
    (liftR (flipD m ρ) * A) (b,p) (c,q) = weight ρ p * A (b,p.swap) (c,q) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,liftR,flipD,ite_mul]

theorem flip_right (A : WideMatrix m m) (b c : Bool) (p q : DoubleIndex m m) :
    (A * liftR (flipD m ρ)) (b,p) (c,q) = A (b,p) (c,q.swap) * weight ρ q := by
  have hs (x : DoubleIndex m m) : flipD m ρ x q =
      if x=q.swap then weight ρ q else 0 := by
    by_cases e : x=q.swap
    · subst x; simp [flipD,weight,mul_comm]
    have hn : x.swap ≠ q := fun h => e (by rw [←h,Prod.swap_swap])
    simp [flipD,e,hn]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,liftR,hs,mul_ite]

theorem flipped_A (hb : Balance m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (liftA m (L m η (v+η)))ᴴ =
      ε • (liftB m (-L m η (-w-m*η)) * liftR (flipD m ρ)) := by
  ext ⟨b,p⟩ ⟨c,q⟩
  rw [flip_left,Matrix.smul_apply,flip_right,Matrix.conjTranspose_apply]
  by_cases e : q.2 = p.1
  · have h := congrArg (fun U : Local m => U (p.2,b) (q.1,c)) (adj_L hb hm)
    simp only [adj,Matrix.of_apply,weights,Matrix.smul_apply,smul_eq_mul] at h
    have hp := ofReal_ne_zero.mpr (hb.positive p.2.val (by omega)).ne'
    have hq := ofReal_ne_zero.mpr (hb.positive q.1.val (by omega)).ne'
    simp only [liftA,liftB,Matrix.of_apply,Prod.fst_swap,Prod.snd_swap,e,ite_true,
      smul_eq_mul,star_def,weight]
    rw [← mul_assoc ε,←h]
    field_simp
  simp [liftA,liftB,e,Ne.symm e]
theorem flipped_B (hb : Balance m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (liftB m (L m η (v+η)))ᴴ =
      ε • (liftA m (-L m η (-w-m*η)) * liftR (flipD m ρ)) := by
  ext ⟨b,p⟩ ⟨c,q⟩
  rw [flip_left,Matrix.smul_apply,flip_right,Matrix.conjTranspose_apply]
  by_cases e : q.1 = p.2
  · have h := congrArg (fun U : Local m => U (p.1,b) (q.2,c)) (adj_L hb hm)
    simp only [adj,Matrix.of_apply,weights,Matrix.smul_apply,smul_eq_mul] at h
    have hp := ofReal_ne_zero.mpr (hb.positive p.1.val (by omega)).ne'
    have hq := ofReal_ne_zero.mpr (hb.positive q.2.val (by omega)).ne'
    simp only [liftA,liftB,Matrix.of_apply,Prod.fst_swap,Prod.snd_swap,e,ite_true,
      smul_eq_mul,star_def,weight]
    rw [← mul_assoc ε,←h]
    field_simp
  simp [liftA,liftB,e,Ne.symm e]

#print axioms flipped_A
#print axioms flipped_B
end XXZ.AnnalsGibbs.Product.PassNorm
end
