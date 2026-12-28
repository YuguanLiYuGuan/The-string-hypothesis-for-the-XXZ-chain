import AnnalsGibbs.DVIIIIdentity
import AnnalsGibbs.DVIIIRatV

/-! Mixed identity at one site for the linear weights. The algebra is
that of NormExchange, NormConjugate and NormMetric. The exchange
identity here is the one for the rescaled rational R matrix. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion
open Step61.Site.Fusion.Spin (spinLift EndSpace)
open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
open PassNorm (lift_star transport transport_mul transport_part adj_part raw cancel_right)
set_option maxHeartbeats 1100000

variable {m : ℕ} {η v w : ℂ} {R C : PairMatrix m m} {ε : ℂ} {ρ : ℕ → ℝ}

def channel (η v : ℂ) (Z : EndSpace m) :=
  L m η (v+η) * spinLift Z * (-L m η (-v-m*η))

def obs (R : PairMatrix m m) (η v w : ℂ) (ρ : ℕ → ℝ) (Z Y : EndSpace m) :=
  liftB m (channel η w (auxAdj ρ Z)) * liftR R *
    (liftA m (channel η v Y) * liftR R⁻¹)

theorem obs_exchange (hu : IsUnit R) (hn : scalar m η w ≠ 0)
    (hex : liftR R * liftA m (L m η (v+η)) * liftB m (L m η (w+η)) =
      V m η v w * liftR R) (Z Y : EndSpace m) :
    obs R η v w ρ Z Y * V m η v w =
      (scalar m η v * scalar m η w) • (V m η v w * liftR (raw ρ R Z Y)) := by
  unfold V at hex
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hr' : liftR R⁻¹ * liftR R = 1 := by
    rw [liftR_mul,Matrix.nonsing_inv_mul _ hd,liftR_one]
  have hg (x : ℂ) : liftB m (-L m η (-x-m*η)) * liftB m (L m η (x+η)) =
      scalar m η x • 1 := by rw [liftB_mul,scalar_eq,liftB_scalar]
  have hf (x : ℂ) : liftA m (-L m η (-x-m*η)) * liftA m (L m η (x+η)) =
      scalar m η x • 1 := by rw [liftA_mul,scalar_eq,liftA_scalar]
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

def lifted (C : PairMatrix m m) (η v w : ℂ) :=
  (scalar m η v)⁻¹ • transport C (V m η v w)

structure Metric (C : PairMatrix m m) (η v w : ℂ) : Prop where
  unit : IsUnit C
  isometry : lifted C η v w * (lifted C η v w)ᴴ = 1

theorem Metric.local_eq (hC : Metric C η v w) (hu : IsUnit R)
    (hn : scalar m η w ≠ 0)
    (hex : liftR R * liftA m (L m η (v+η)) * liftB m (L m η (w+η)) =
      V m η v w * liftR R) (hv : scalar m η v ≠ 0)
    (Z Y : EndSpace m) :
    (scalar m η v * scalar m η w)⁻¹ • transport C (obs R η v w ρ Z Y) =
      lifted C η v w * liftR (PassNorm.J C ρ R Z Y) * (lifted C η v w)ᴴ := by

  have he := obs_exchange (ρ:=ρ) hu hn hex Z Y
  have he' : liftR (PassNorm.J C ρ R Z Y) = transport C (liftR (raw ρ R Z Y)) := by
    rw [transport,liftR_mul,liftR_mul,PassNorm.J]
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
    (hn : scalar m η w ≠ 0)
    (hex : liftR R * liftA m (L m η (v+η)) * liftB m (L m η (w+η)) =
      V m η v w * liftR R) (hb : Balance m η ε ρ) (hm : Mirror m η ε v w) :
    Identity η v (PassNorm.J C ρ R) (part (lifted C η v w)) where
  unit b c := by
    have he := congrArg (fun X => part X b c) hC.isometry
    rw [part_mul] at he
    simp only [adj_part] at he
    refine he.trans ?_
    ext i j
    by_cases h : b=c <;> simp [part,Matrix.one_apply,Prod.ext_iff,h]
  intertwine Z Y b c := by
    have hv : scalar m η v ≠ 0 := by
      rw [← hm.scalar hb] at hn
      exact fun h => hn (by rw [h,map_zero])
    have he := congrArg (fun X => part X b c) (hC.local_eq (ρ:=ρ) hu hn hex hv Z Y)
    have hx (s : ℂ) (X : WideMatrix m m) : part (s • X) b c = s • part X b c := rfl
    rw [hx,transport_part,part_mul] at he
    simp only [part_mul_right,adj_part] at he
    refine Eq.trans ?_ he
    change (∑ a, C * raw ρ R (K η v a b Z) (K η v a c Y) * C⁻¹) = _
    rw [← Finset.sum_mul,← Finset.mul_sum,obs_normalized hb hm,mul_smul_comm,smul_mul_assoc]

theorem metric_of_fixes {A C : PairMatrix m m} {w : ℂ}
    (h : fixes m η v w A) (hu : IsUnit C) (he : C * A * Cᴴ = 1) :
    Metric C η v w := by
  have hi := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hc : A = C⁻¹ * (C⁻¹)ᴴ := by
    have he' := congrArg (fun X => C⁻¹ * X * (C⁻¹)ᴴ) he
    have hl : Cᴴ * (C⁻¹)ᴴ = 1 := by rw [←conjTranspose_mul,hi,conjTranspose_one]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_assoc,hl,
      Matrix.mul_one,Matrix.mul_one] at he'
    exact he'
  refine ⟨hu,?_⟩
  have ha : liftR A = liftR C⁻¹ * (liftR C⁻¹)ᴴ := by rw [← lift_star,liftR_mul,←hc]
  have hl : lifted C η v w = liftR C * scaled m η v w * liftR C⁻¹ := by
    rw [lifted,transport,scaled,mul_smul_comm,smul_mul_assoc]
  rw [hl,conjTranspose_mul,conjTranspose_mul]
  calc
    _ = liftR C * (scaled m η v w * liftR A * (scaled m η v w)ᴴ) * (liftR C)ᴴ := by
      rw [ha];simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h,←lift_star,liftR_mul,liftR_mul,he,liftR_one]

#print axioms obs_exchange
#print axioms obs_normalized
#print axioms Metric.identity
#print axioms metric_of_fixes
end XXZ.AnnalsGibbs.Product.Rational
end
