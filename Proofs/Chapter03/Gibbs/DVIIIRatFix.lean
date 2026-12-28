import AnnalsGibbs.DVIIIRatV

/-! The inverse metric is invariant under the normalized rational product. Use RLL before any iteration, as in NormFlip and NormInvariant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
open PassNorm (flipD)
variable {m : ℕ} {w : ℂ} {t x : ℝ}

open PassNorm (weight flip_left flip_right)
open Step61.Site.Fusion
variable {R : PairMatrix m m} {ε : ℂ} {ρ : ℕ → ℝ}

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
      smul_eq_mul,star_def,PassNorm.weight]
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
      smul_eq_mul,star_def,PassNorm.weight]
    rw [← mul_assoc ε,←h]
    field_simp
  simp [liftA,liftB,e,Ne.symm e]

theorem flip_V (hb : Balance m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (V m η v w)ᴴ =
      liftB m (-L m η (-w-m*η)) * liftA m (-L m η (-v-m*η)) * liftR (flipD m ρ) := by
  rw [V,conjTranspose_mul,← Matrix.mul_assoc,flipped_A hb hm,smul_mul_assoc,
    Matrix.mul_assoc,flipped_B hb (hm.reverse hb),mul_smul_comm,smul_smul,hb.sign,one_smul,
    Matrix.mul_assoc]

theorem fixes_raw (hb : Balance m η ε ρ) (hm : Mirror m η ε v w)
    (hex : liftR R * liftA m (L m η (v+η)) * liftB m (L m η (w+η)) =
      liftB m (L m η (w+η)) * liftA m (L m η (v+η)) * liftR R)
    (hn : scalar m η w ≠ 0) : fixes m η v w (R * flipD m ρ) := by
  have hv : scalar m η v ≠ 0 := by
    rw [← hm.scalar hb] at hn
    exact fun h => hn (by rw [h,map_zero])
  have h₁ (z : ℂ) (hz : scalar m η z ≠ 0) :
      L m η (z+η) * (-L m η (-z-m*η)) = scalar m η z • 1 := by
    have hk : ((scalar m η z)⁻¹ • (-L m η (-z-m*η))) * L m η (z+η) = 1 := by
      rw [smul_mul_assoc,scalar_eq,inv_smul_smul₀ hz]
    have he := mul_eq_one_comm.mp hk
    rw [mul_smul_comm,inv_smul_eq_iff₀ hz] at he
    exact he
  have ha : liftA m (L m η (v+η)) * liftA m (-L m η (-v-m*η)) =
      scalar m η v • 1 := by rw [liftA_mul,h₁ v hv,liftA_scalar]
  have hb' : liftB m (L m η (w+η)) * liftB m (-L m η (-w-m*η)) =
      scalar m η w • 1 := by rw [liftB_mul,h₁ w hn,liftB_scalar]
  have he : V m η v w * liftR (R * flipD m ρ) * (V m η v w)ᴴ =
      scalar m η w • scalar m η v • liftR (R * flipD m ρ) := by
    rw [← liftR_mul,← Matrix.mul_assoc,Matrix.mul_assoc (V _ _ _ _ * _),flip_V hb hm]
    conv_lhs => lhs; unfold V; rw [←hex]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ (liftB _ (L _ _ _)) (liftB _ (-L _ _ _)),hb',
      mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.mul_assoc _ (liftA _ _) _,ha,
      mul_smul_comm,Matrix.mul_one,smul_mul_assoc,smul_mul_assoc]
  rw [fixes,scaled,conjTranspose_smul,star_def,map_inv₀,hm.scalar hb,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,he,inv_smul_smul₀ hn,inv_smul_smul₀ hv]

theorem pair_fixes (hx : x ≠ 0) : fixes m I (pt m x t) (pt m x (-t)) (metricPair m t) := by
  have hw : (pt m x (-t) + I).re ≠ 0 := by simp [pt,hx]
  have he := rll m (pt m x t + I) hw
  rw [add_sub_add_right_eq_sub,delta] at he
  exact (fixes_raw (balance m) (mirror_pt m x t) he ((pt_shifts m (-t) hx).scalar_ne m)).smul _

#print axioms flipped_A
#print axioms flipped_B
#print axioms flip_V
#print axioms fixes_raw
#print axioms pair_fixes
end XXZ.AnnalsGibbs.Product.Rational
end