import AnnalsGibbs.NormExchange
import AnnalsGibbs.NormPass

/-! Section 3. Conjugate by a change of basis on the two auxiliary spaces.
The only metric input here is for one site, independent of the chain length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Complex
variable {R C : PairMatrix m m} {w ε : ℂ} {ρ : ℕ → ℝ}

def transport (C : PairMatrix m m) (X : WideMatrix m m) := liftR C * X * liftR C⁻¹
def lifted (C : PairMatrix m m) (η v w : ℂ) :=
  (scalar m η v)⁻¹ • transport C (V m η v w)

def J (C : PairMatrix m m) (ρ : ℕ → ℝ) (R : PairMatrix m m) (Z Y : EndSpace m) :=
  C * raw ρ R Z Y * C⁻¹

structure Metric (C : PairMatrix m m) (η v w : ℂ) : Prop where
  unit : IsUnit C
  isometry : lifted C η v w * (lifted C η v w)ᴴ = 1

theorem transport_mul (h : IsUnit C) (X Y : WideMatrix m m) :
    transport C X * transport C Y = transport C (X*Y) := by
  have hC : liftR C⁻¹ * liftR C = 1 := by
    rw [liftR_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),liftR_one]
  simp only [transport,Matrix.mul_assoc, ←Matrix.mul_assoc (liftR C⁻¹) (liftR C),hC,Matrix.one_mul]

theorem transport_part (C : PairMatrix m m) (X : WideMatrix m m) (b c : Bool) :
    part (transport C X) b c = C * part X b c * C⁻¹ := by
  have he (d : Bool) : part (liftR C) b d = if b=d then C else 0 := by
    ext i j; by_cases h : b=d <;> simp [part,liftR,h]
  rw [transport,part_mul_right,part_mul]
  simp [he,ite_mul]

theorem adj_part (X : WideMatrix m m) (b c : Bool) :
    part (Xᴴ) b c = (part X c b)ᴴ := rfl

theorem Metric.local_eq (hC : Metric C η v w) (hu : IsUnit R)
    (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0) (hv : scalar m η v ≠ 0) (hr : R = matrix m m η (v-w))
    (Z Y : EndSpace m) :
    (scalar m η v * scalar m η w)⁻¹ • transport C (obs R η v w ρ Z Y) =
      lifted C η v w * liftR (J C ρ R Z Y) * (lifted C η v w)ᴴ := by
  have hn : scalar m η w ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hw])) (sinh_off hw)

  have he := obs_exchange (ρ:=ρ) hu hs hi hw hr Z Y
  have he' : liftR (J C ρ R Z Y) = transport C (liftR (raw ρ R Z Y)) := by
    rw [transport,liftR_mul,liftR_mul,J]
  apply_fun (fun X => X * lifted C η v w) using
    (show Function.Injective (fun X : WideMatrix m m => X * lifted C η v w) from
      fun X Y h => by
        have h' := congrArg (· * (lifted C η v w)ᴴ) h
        simpa only [Matrix.mul_assoc,hC.isometry,Matrix.mul_one] using h')
  dsimp only
  conv_rhs => rw [Matrix.mul_assoc, mul_eq_one_comm.mp hC.isometry, Matrix.mul_one, he']
  rw [lifted,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,transport_mul hC.unit,
    transport_mul hC.unit,he]
  simp only [transport,smul_mul_assoc,mul_smul_comm]
  rw [smul_comm,inv_smul_smul₀ (mul_ne_zero hv hn)]


theorem Metric.identity (hC : Metric C η v w) (hu : IsUnit R)
    (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (hr : R = matrix m m η (v-w)) (hb : Balance m η ε ρ) (hm : Mirror m η ε v w) :
    Identity η v (J C ρ R) (part (lifted C η v w)) where
  unit b c := by
    have he := congrArg (fun X => part X b c) hC.isometry
    rw [part_mul] at he
    simp only [adj_part] at he
    refine he.trans ?_
    ext i j
    by_cases h : b=c <;> simp [part,Matrix.one_apply,Prod.ext_iff,h]
  intertwine Z Y b c := by
    have hv : scalar m η v ≠ 0 := by
      have hn : scalar m η w ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hw])) (sinh_off hw)
      rw [← hm.scalar hb] at hn
      exact fun h => hn (by rw [h,map_zero])
    have he := congrArg (fun X => part X b c) (hC.local_eq (ρ:=ρ) hu hs hi hw hv hr Z Y)
    have hx (s : ℂ) (X : WideMatrix m m) : part (s • X) b c = s • part X b c := rfl
    rw [hx,transport_part,part_mul] at he
    simp only [part_mul_right,adj_part] at he
    refine Eq.trans ?_ he
    change (∑ a, C * raw ρ R (K η v a b Z) (K η v a c Y) * C⁻¹) = _
    rw [← Finset.sum_mul,← Finset.mul_sum,obs_normalized hb hm,mul_smul_comm,smul_mul_assoc]

#print axioms Metric.identity
end XXZ.AnnalsGibbs.Product.PassNorm
end
