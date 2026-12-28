import AnnalsGibbs.NormStep

/-! The exchange identity in section 3 without tracing out the physical
spin. The mixed arguments Z,Y are independent. -/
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

theorem cancel_right {A B C D R S X Y : Mat I} {a b : ℂ}
    (h : R*A*B=B*A*R) (hi : S*R=1) (hg : C*B=b • (1:Mat I))
    (hd : D*A=a • (1:Mat I)) (hb : b ≠ 0) (hx : A*X=X*A) (hy : C*Y=Y*C) :
    (B*X*C * R * (A*Y*D) * S)*(B*A) = (a*b) • ((B*A)*(X*R*Y*S)) := by
  have he := reflected_exchange h hg hb
  have hh := inverse_exchange h hi
  have hk : X * C * R * A * Y = A * (X * R * Y * C) := by
    calc
      X * C * R * A * Y = X * (C * R * A) * Y := by simp only [Matrix.mul_assoc]
      _ = X * (A * R * C) * Y := by rw [he]
      _ = A * (X * R * Y * C) := by
        rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←hx,Matrix.mul_assoc _ C Y,hy]
        simp only [Matrix.mul_assoc]
  calc
    _ = B * (X*C*R*A*Y) * D * (S*B*A) := by simp only [Matrix.mul_assoc]
    _ = B*A * (X*R*Y*C*(D*A)*B*S) := by rw [hk,hh]; simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hd,mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.mul_assoc _ C B,hg,
        mul_smul_comm,Matrix.mul_one,smul_smul,smul_mul_assoc,mul_smul_comm]

def raw (ρ : ℕ → ℝ) (R : PairMatrix m m) (Z Y : EndSpace m) :=
  auxB m (auxAdj ρ Z) * R * auxA m Y * R⁻¹

def channel (η v : ℂ) (Z : EndSpace m) :=
  L m η (v+η) * spinLift Z * (-L m η (-v-m*η))

def obs (R : PairMatrix m m) (η v w : ℂ) (ρ : ℕ → ℝ) (Z Y : EndSpace m) :=
  liftB m (channel η w (auxAdj ρ Z)) * liftR R *
    (liftA m (channel η v Y) * liftR R⁻¹)

def V (m : ℕ) (η v w : ℂ) :=
  liftB m (L m η (w+η)) * liftA m (L m η (v+η))

theorem obs_exchange (hu : IsUnit R) (hs : sinh η ≠ 0) (hi : η.re=0) (hw : w.re≠0)
    (hr : R = matrix m m η (v-w)) (Z Y : EndSpace m) :
    obs R η v w ρ Z Y * V m η v w =
      (scalar m η v * scalar m η w) • (V m η v w * liftR (raw ρ R Z Y)) := by
  have hex := lift_exchange (v:=v+η) (w:=w+η) m m hs hi (by simp [hi,hw])
  rw [add_sub_add_right_eq_sub,←hr] at hex
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hr' : liftR R⁻¹ * liftR R = 1 := by
    rw [liftR_mul,Matrix.nonsing_inv_mul _ hd,liftR_one]
  have hg (x : ℂ) : liftB m (-L m η (-x-m*η)) * liftB m (L m η (x+η)) =
      scalar m η x • 1 := by rw [liftB_mul,scalar_eq,liftB_scalar]
  have hf (x : ℂ) : liftA m (-L m η (-x-m*η)) * liftA m (L m η (x+η)) =
      scalar m η x • 1 := by rw [liftA_mul,scalar_eq,liftA_scalar]
  have hn : scalar m η w ≠ 0 := mul_ne_zero (sinh_off (by simp [hi,hw])) (sinh_off hw)
  have he := cancel_right hex hr' (hg w) (hf v) hn
    (liftA_auxB _ (auxAdj ρ Z)) (liftB_auxA _ Y)
  conv_lhs at he =>
    rw [←liftB_spin,←liftA_spin,liftB_mul,liftB_mul,liftA_mul,liftA_mul,
      Matrix.mul_assoc _ (liftA _ _) _]
  conv_rhs at he => rw [liftR_mul,liftR_mul,liftR_mul]
  exact he

theorem obs_part (hb : Balance m η ε ρ) (hm : Mirror m η ε v w)
    (Z Y : EndSpace m) (b c : Bool) :
    part (obs R η v w ρ Z Y) b c =
      ∑ a, raw ρ R (localAction η v Z a b) (localAction η v Y a c) := by
  rw [obs,part_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [part_mul_right,part_mul_right,raw,adj_action hb hm,Matrix.mul_assoc (auxB _ _ * _) _ _]
  rfl

theorem obs_normalized (hb : Balance m η ε ρ) (hm : Mirror m η ε v w)
    (Z Y : EndSpace m) (b c : Bool) :
    (∑ a, raw ρ R (K η v a b Z) (K η v a c Y)) =
      (scalar m η v * scalar m η w)⁻¹ • part (obs R η v w ρ Z Y) b c := by
  rw [obs_part hb hm,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [K,raw,auxAdj,adj_smul,auxB_scalar,auxA_scalar,
    smul_mul_assoc,mul_smul_comm,smul_smul,_root_.mul_inv_rev]
  rw [map_inv₀,hm.scalar hb,mul_comm]

#print axioms obs_exchange
#print axioms obs_normalized
end XXZ.AnnalsGibbs.Product.PassNorm
end
