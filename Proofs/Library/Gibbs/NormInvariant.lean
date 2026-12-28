import AnnalsGibbs.NormFlip

/-! The unnormalized inverse metric T satisfies V T V† = |g|² T. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Complex
variable {R : PairMatrix m m} {w ε : ℂ} {ρ : ℕ → ℝ}

def scaled (m : ℕ) (η v w : ℂ) := (scalar m η v)⁻¹ • V m η v w
def fixes (m : ℕ) (η v w : ℂ) (T : PairMatrix m m) : Prop :=
  scaled m η v w * liftR T * (scaled m η v w)ᴴ = liftR T

theorem flip_V (hb : Balance m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (V m η v w)ᴴ =
      liftB m (-L m η (-w-m*η)) * liftA m (-L m η (-v-m*η)) * liftR (flipD m ρ) := by
  rw [V,conjTranspose_mul,← Matrix.mul_assoc,flipped_A hb hm,smul_mul_assoc,
    Matrix.mul_assoc,flipped_B hb (hm.reverse hb),mul_smul_comm,smul_smul,hb.sign,one_smul,
    Matrix.mul_assoc]

theorem fixes_raw (hb : Balance m η ε ρ) (hm : Mirror m η ε v w)
    (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (hr : R = matrix m m η (v-w)) :
    fixes m η v w (R * flipD m ρ) := by
  have hex := lift_exchange (v:=v+η) (w:=w+η) m m hs hi (by simp [hi,hw])
  rw [add_sub_add_right_eq_sub,←hr] at hex
  have hn : scalar m η w ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hw])) (sinh_off hw)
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

theorem fixes.smul {T : PairMatrix m m} (h : fixes m η v w T) (c : ℂ) :
    fixes m η v w (c • T) := by
  have he : liftR (c • T) = c • liftR T := by
    ext x y; simp [liftR,mul_ite]
  rw [fixes,he,mul_smul_comm,smul_mul_assoc,h]

theorem lift_star (T : PairMatrix m m) : liftR Tᴴ = (liftR T)ᴴ := by
  ext x y
  by_cases he : x.1=y.1 <;> simp [liftR,he,Ne.symm]

theorem fixes.star {T : PairMatrix m m} (h : fixes m η v w T) :
    fixes m η v w Tᴴ := by
  have he := congrArg Matrix.conjTranspose (show _ = _ from h)
  simpa only [fixes,lift_star,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using he

#print axioms fixes_raw
#print axioms fixes.star
end XXZ.AnnalsGibbs.Product.PassNorm
end
