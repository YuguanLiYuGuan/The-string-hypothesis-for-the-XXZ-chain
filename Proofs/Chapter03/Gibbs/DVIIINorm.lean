import AnnalsGibbs.DVIIIModel

/-! Specialize NormExchange, NormConjugate, NormFlip and NormInvariant to real anisotropy. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

open PassNorm Step61.Site.Fusion.Spin.Pass Paper117B.Periodic
variable {m : ℕ} {R C : PairMatrix m m} {ε : ℂ} {ρ : ℕ → ℝ}

theorem obs_exchange (hu : IsUnit R) (hs : sinh η ≠ 0) (hw : Shifts η w)
    (hr : R = matrix m m η (v-w)) (Z Y : EndSpace m) :
    obs R η v w ρ Z Y * V m η v w =
      (scalar m η v * scalar m η w) • (V m η v w * liftR (raw ρ R Z Y)) := by
  have hex := Sine.lift_exchange (v:=v+η) (w:=w+η) m m hs hw.next
  rw [add_sub_add_right_eq_sub,←hr] at hex
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hr' : liftR R⁻¹ * liftR R = 1 := by
    rw [liftR_mul,Matrix.nonsing_inv_mul _ hd,liftR_one]
  have hg (x : ℂ) : liftB m (-L m η (-x-m*η)) * liftB m (L m η (x+η)) =
      scalar m η x • 1 := by rw [liftB_mul,scalar_eq,liftB_scalar]
  have hf (x : ℂ) : liftA m (-L m η (-x-m*η)) * liftA m (L m η (x+η)) =
      scalar m η x • 1 := by rw [liftA_mul,scalar_eq,liftA_scalar]
  have hn : scalar m η w ≠ 0 := hw.scalar_ne m
  have he := cancel_right hex hr' (hg w) (hf v) hn
    (liftA_auxB _ (auxAdj ρ Z)) (liftB_auxA _ Y)
  conv_lhs at he =>
    rw [←liftB_spin,←liftA_spin,liftB_mul,liftB_mul,liftA_mul,liftA_mul,
      Matrix.mul_assoc _ (liftA _ _) _]
  conv_rhs at he => rw [liftR_mul,liftR_mul,liftR_mul]
  exact he

theorem obs_part (hb : Weights m η ε ρ) (hm : Mirror m η ε v w)
    (Z Y : EndSpace m) (b c : Bool) :
    part (obs R η v w ρ Z Y) b c =
      ∑ a, raw ρ R (localAction η v Z a b) (localAction η v Y a c) := by
  rw [obs,part_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [part_mul_right,part_mul_right,raw,Sine.adj_action hb hm,Matrix.mul_assoc (auxB _ _ * _) _ _]
  rfl

theorem obs_normalized (hb : Weights m η ε ρ) (hm : Mirror m η ε v w)
    (Z Y : EndSpace m) (b c : Bool) :
    (∑ a, raw ρ R (K η v a b Z) (K η v a c Y)) =
      (scalar m η v * scalar m η w)⁻¹ • part (obs R η v w ρ Z Y) b c := by
  rw [Sine.obs_part hb hm,Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [K,raw,auxAdj,adj_smul,auxB_scalar,auxA_scalar,
    smul_mul_assoc,mul_smul_comm,smul_smul,_root_.mul_inv_rev]
  rw [map_inv₀,mirror_scalar hm hb,mul_comm]

theorem site_eq (hC : Metric C η v w) (hu : IsUnit R)
    (hs : sinh η ≠ 0) (hw : Shifts η w) (hv : scalar m η v ≠ 0) (hr : R = matrix m m η (v-w))
    (Z Y : EndSpace m) :
    (scalar m η v * scalar m η w)⁻¹ • transport C (obs R η v w ρ Z Y) =
      lifted C η v w * liftR (PassNorm.J C ρ R Z Y) * (lifted C η v w)ᴴ := by
  have hn : scalar m η w ≠ 0 := hw.scalar_ne m

  have he := Sine.obs_exchange (ρ:=ρ) hu hs hw hr Z Y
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


theorem one_identity (hC : Metric C η v w) (hu : IsUnit R)
    (hs : sinh η ≠ 0) (hw : Shifts η w)
    (hr : R = matrix m m η (v-w)) (hb : Weights m η ε ρ) (hm : Mirror m η ε v w) :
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
      have hn : scalar m η w ≠ 0 := hw.scalar_ne m
      rw [← mirror_scalar hm hb] at hn
      exact fun h => hn (by rw [h,map_zero])
    have he := congrArg (fun X => part X b c) (site_eq (ρ:=ρ) hC hu hs hw hv hr Z Y)
    have hx (s : ℂ) (X : WideMatrix m m) : part (s • X) b c = s • part X b c := rfl
    rw [hx,transport_part,part_mul] at he
    simp only [part_mul_right,adj_part] at he
    refine Eq.trans ?_ he
    change (∑ a, C * raw ρ R (K η v a b Z) (K η v a c Y) * C⁻¹) = _
    rw [← Finset.sum_mul,← Finset.mul_sum,Sine.obs_normalized hb hm,mul_smul_comm,smul_mul_assoc]

theorem flipped_A (hb : Weights m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (liftA m (L m η (v+η)))ᴴ =
      ε • (liftB m (-L m η (-w-m*η)) * liftR (flipD m ρ)) := by
  ext ⟨b,p⟩ ⟨c,q⟩
  rw [flip_left,Matrix.smul_apply,flip_right,Matrix.conjTranspose_apply]
  by_cases e : q.2 = p.1
  · have h := congrArg (fun U : Local m => U (p.2,b) (q.1,c)) (Sine.adj_L hb hm)
    simp only [adj,Matrix.of_apply,weights,Matrix.smul_apply,smul_eq_mul] at h
    have hp := ofReal_ne_zero.mpr (hb.positive p.2.val (by omega)).ne'
    have hq := ofReal_ne_zero.mpr (hb.positive q.1.val (by omega)).ne'
    simp only [liftA,liftB,Matrix.of_apply,Prod.fst_swap,Prod.snd_swap,e,ite_true,
      smul_eq_mul,star_def,PassNorm.weight]
    rw [← mul_assoc ε,←h]
    field_simp
  simp [liftA,liftB,e,Ne.symm e]
theorem flipped_B (hb : Weights m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (liftB m (L m η (v+η)))ᴴ =
      ε • (liftA m (-L m η (-w-m*η)) * liftR (flipD m ρ)) := by
  ext ⟨b,p⟩ ⟨c,q⟩
  rw [flip_left,Matrix.smul_apply,flip_right,Matrix.conjTranspose_apply]
  by_cases e : q.1 = p.2
  · have h := congrArg (fun U : Local m => U (p.1,b) (q.2,c)) (Sine.adj_L hb hm)
    simp only [adj,Matrix.of_apply,weights,Matrix.smul_apply,smul_eq_mul] at h
    have hp := ofReal_ne_zero.mpr (hb.positive p.1.val (by omega)).ne'
    have hq := ofReal_ne_zero.mpr (hb.positive q.2.val (by omega)).ne'
    simp only [liftA,liftB,Matrix.of_apply,Prod.fst_swap,Prod.snd_swap,e,ite_true,
      smul_eq_mul,star_def,PassNorm.weight]
    rw [← mul_assoc ε,←h]
    field_simp
  simp [liftA,liftB,e,Ne.symm e]

theorem flip_V (hb : Weights m η ε ρ) (hm : Mirror m η ε v w) :
    liftR (flipD m ρ) * (V m η v w)ᴴ =
      liftB m (-L m η (-w-m*η)) * liftA m (-L m η (-v-m*η)) * liftR (flipD m ρ) := by
  rw [V,conjTranspose_mul,← Matrix.mul_assoc,Sine.flipped_A hb hm,smul_mul_assoc,
    Matrix.mul_assoc,Sine.flipped_B hb (reverse_mirror hm hb),mul_smul_comm,smul_smul,hb.sign,one_smul,
    Matrix.mul_assoc]

theorem fixes_raw (hb : Weights m η ε ρ) (hm : Mirror m η ε v w)
    (hs : sinh η ≠ 0) (hw : Shifts η w)
    (hr : R = matrix m m η (v-w)) :
    fixes m η v w (R * flipD m ρ) := by
  have hex := Sine.lift_exchange (v:=v+η) (w:=w+η) m m hs hw.next
  rw [add_sub_add_right_eq_sub,←hr] at hex
  have hn : scalar m η w ≠ 0 := hw.scalar_ne m
  have hv : scalar m η v ≠ 0 := by
    rw [← mirror_scalar hm hb] at hn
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
    rw [← liftR_mul,← Matrix.mul_assoc,Matrix.mul_assoc (V _ _ _ _ * _),Sine.flip_V hb hm]
    conv_lhs => lhs; unfold V; rw [←hex]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_assoc _ (liftB _ (L _ _ _)) (liftB _ (-L _ _ _)),hb',
      mul_smul_comm,Matrix.mul_one,smul_mul_assoc,Matrix.mul_assoc _ (liftA _ _) _,ha,
      mul_smul_comm,Matrix.mul_one,smul_mul_assoc,smul_mul_assoc]
  rw [fixes,scaled,conjTranspose_smul,star_def,map_inv₀,mirror_scalar hm hb,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,he,inv_smul_smul₀ hn,inv_smul_smul₀ hv]

#print axioms obs_exchange
#print axioms obs_part
#print axioms obs_normalized
#print axioms site_eq
#print axioms one_identity
#print axioms flipped_A
#print axioms flipped_B
#print axioms flip_V
#print axioms fixes_raw
end XXZ.AnnalsGibbs.Product.Sine
end