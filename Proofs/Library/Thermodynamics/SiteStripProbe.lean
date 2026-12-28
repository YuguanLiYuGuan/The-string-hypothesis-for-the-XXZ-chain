import XXZ.PhaseFourSiteStripRows
import XXZ.PhaseFourSiteStripPeriod

/-! Division by the two source factors cancels exactly the powers
of both hyperbolic sines in the physical sum. -/
noncomputable section
open Complex Matrix Finset Filter
open scoped Real Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Step33 Step37 Step37.FcWronskian Step65.Ray Step70.Fusion MetricForm.Line
variable {M N n : ℕ} {a : ℝ} {η u v : ℂ} {C r : ℝ}

def sourcePair (M n : ℕ) (η v : ℂ) := tanh v*s v^(2*n) *
    (tanh (shift η v (M+2))*s (shift η v (M+2))^(2*n))

def hyperbolic (M : ℕ) (η v : ℂ) := ‖tanh v * tanh (shift η v (M+2))‖

def prefactor (M : ℕ) (η v : ℂ) :=
  weightsSum M (M+2) η (v+η) v / hyperbolic M η v

def divided (d : Step65.Physical.Data n a) (M : ℕ) (v : ℂ) (i : Word n) :=
  probe d i (M+2) v * probe d i M (v+atAngle a) / sourcePair M n (atAngle a) v

theorem tanh_off (hv : v.re ≠ 0) : tanh v ≠ 0 := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_ne_zero (sinh_off hv) (cosh_off hv)

theorem hyperbolic_pos (M : ℕ) (hi : η.re=0) (hv : v.re≠0) :
    0 < hyperbolic M η v := norm_pos_iff.mpr
  (mul_ne_zero (tanh_off hv) (tanh_off (shift_off hi hv _)))

theorem sourcePair_norm (M n : ℕ) (η v : ℂ) :
    ‖sourcePair M n η v‖ = hyperbolic M η v * (‖scalar (M+1) η v‖^2)^(2*n) := by
  simp only [sourcePair,hyperbolic,s,scalar,S,shift,norm_mul,norm_pow,mul_pow]
  ring

theorem prefactor_nonneg (M : ℕ) (η v : ℂ) : 0 ≤ prefactor M η v := by
  unfold prefactor weightsSum hyperbolic
  positivity

theorem normalized (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (hv : v.re≠0)
    (hb : ∀ (p : Equiv.Perm (Fin (2*n))) (i j : Fin (M+1)) (k l : Fin (M+3)),
      square (row M (atAngle a) (v+atAngle a) p i j * row (M+2) (atAngle a) v p k l) ≤
      C*r^(2*n/(3*(M+1))) * factor (M+1) (atAngle a) v^(2*n)) :
    (∑ i, ‖divided d M v i‖) ≤
      prefactor M (atAngle a) v * C * r^(2*n/(3*(M+1))) * 2^(2*n) := by
  have he := probe_bound d ha hi hv hb
  have h₁ := (hyperbolic_pos M (Step65.Ray.pure a) hv).ne'
  have h₂ : scalar (M+1) (atAngle a) v ≠ 0 :=
    mul_ne_zero (sinh_off (shift_off (Step65.Ray.pure a) hv _)) (sinh_off hv)
  have h₃ := norm_ne_zero_iff.mpr h₂
  simp only [divided,norm_div,mul_comm (probe d _ (M+2) v),←Finset.sum_div]
  apply (div_le_div_of_nonneg_right he (norm_nonneg _)).trans_eq
  rw [sourcePair_norm,prefactor,factor,mul_pow]
  field_simp

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! The finite sum of auxiliary weights is continuous off
the imaginary axis and independent of the length of the chain. -/
noncomputable section
open Complex Matrix Finset Filter
open scoped Real Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Exchange MetricForm Step33 Step37 Step37.FcWronskian Step65.Ray MetricForm.Line
variable {M N n : ℕ} {a : ℝ} {T : Type} [TopologicalSpace T] {α v w : T → ℂ}

theorem pass_continuous (M : ℕ) (hα : Continuous α) (hr : Continuous w) (a : List (Fin N))
    (f : Aux (Fin N)) (k : ℕ) (x : Fin N → Bool) :
    Continuous (fun t => pass M (α t) (descending (α t) (w t)) a f k x) := by
  induction a generalizing k x with
  | nil => exact continuous_const
  | cons i a ih =>
    simp only [pass,gate,descending]
    by_cases e : x i = true
    · simp only [ite_eq_left e]
      by_cases h : k < M <;> simp only [h,ite_false,ite_true] <;> fun_prop
    simp only [ite_eq_right e]
    by_cases h : 0 < k <;> simp only [h,ite_false,ite_true] <;> fun_prop

theorem matrix_continuous (M N : ℕ) (hα : Continuous α) (hr : Continuous w) :
    Continuous (fun t => matrix M N (α t) (w t)) := by
  apply continuous_matrix
  intro i j
  simp only [matrix,LinearMap.toMatrix'_apply,exchange,LinearMap.coe_mk,AddHom.coe_mk,swapPass]
  exact pass_continuous M hα hr _ _ _ _

theorem coefficient_continuous {R : T → PairMatrix M N}
    (hr : Continuous R) (hu : ∀ t, IsUnit (transposeA (R t)))
    (i : Fin (M+1)) (l : Fin (N+1)) (u q p : DoubleIndex M N) :
    Continuous (fun t => coefficient (R t) i l u q p) := by
  have hT : Continuous (fun t => transposeA (R t)) := by
    apply continuous_matrix
    intro j k
    exact hr.matrix_elem (k.1,j.2) (j.1,k.2)
  have hi : Continuous (fun t => (transposeA (R t))⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine ContinuousAt.comp (f:=fun t => transposeA (R t)) (g:=Inv.inv) ?_ hT.continuousAt
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (hu t)).ne_zero
  exact (hi.matrix_elem u q).mul (hr.matrix_elem _ _)

set_option maxHeartbeats 500000 in
theorem boundary_continuous (hα : Continuous α) (hv : Continuous v)
    (hi : ∀ t, (α t).re=0) (hx : ∀ t, (v t).re ≠ 0) (i j : Fin (M+1)) :
    Continuous (fun t => boundary (α t) (v t) i j) := by
  have hc (l : ℕ) : Continuous (fun t => cshift (α t) (v t) l) := by
    unfold cshift shift;fun_prop
  have h (l k : ℕ) : Continuous (fun t => cshift (α t) (v t) l / cshift (α t) (v t) k) :=
    (hc l).div (hc k) (fun t => in_domain (hi t) (hx t) k)
  have hf : Continuous (fun t => sinh (2*v t+M*α t)) := by fun_prop
  have hg : Continuous (fun t => 2*cosh (v t)*cshift (α t) (v t) M) :=
    (continuous_const.mul (continuous_cosh.comp hv)).mul (hc M)
  exact (hf.div hg (fun t => mul_ne_zero (mul_ne_zero two_ne_zero (cosh_off (hx t)))
    (in_domain (hi t) (hx t) M))).mul
    ((continuous_finsetProd (range j.val) fun l _ => h l (M-1-l)).mul
      (continuous_finsetProd (range i.val) fun k _ => h (M-k) (k+1)))

theorem prefactor_continuous (M : ℕ) (hα : Continuous α) (hv : Continuous v)
    (hi : ∀ t, (α t).re = 0) (hs : ∀ t, sinh (α t) ≠ 0) (hx : ∀ t, (v t).re ≠ 0) :
    Continuous (fun t => prefactor M (α t) (v t)) := by
  have h₀ : ∀ t, (v t + α t).re ≠ 0 := by intro; simp [hi,hx]
  have h₁ (w : T → ℂ) (h : Continuous w) (hw : ∀ t, (w t).re ≠ 0) :
      Continuous (fun t => tanh (w t)) := by
    simp only [tanh_eq_sinh_div_cosh]
    exact (continuous_sinh.comp h).div (continuous_cosh.comp h) (fun t => cosh_off (hw t))
  have h₂ : Continuous (fun t => hyperbolic M (α t) (v t)) :=
    ((h₁ v hv hx).mul (h₁ _ (hv.add (continuous_const.mul hα))
      (fun t => shift_off (hi t) (hx t) _))).norm
  have h₃ (t : T) : IsUnit (transposeA (crossed M (M+2) (α t) (v t+α t) (v t))) := by
    apply Exchange.transpose_unit _ _ (hs t) (hi t)
    simp [reflected,hi]
    exact fun e => hx t (by linarith)
  have h₄ : Continuous (fun t => crossed M (M+2) (α t) (v t+α t) (v t)) := by
    apply matrix_continuous _ _ hα
    unfold reflected;fun_prop
  have h₅ : Continuous (fun t => weightsSum M (M+2) (α t) (v t+α t) (v t)) := by
    unfold weightsSum
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun p _ => ?_
    exact (((boundary_continuous hα (hv.add hα) hi h₀ i j).mul
      (boundary_continuous hα hv hi hx k l)).mul (coefficient_continuous h₄ h₃ j l (i,k) q p)).norm
  exact h₅.div h₂ (fun t => (hyperbolic_pos M (hi t) (hx t)).ne')

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 69 (18) before division by binom(2n,n). The constants
are uniform on an open neighborhood in an arbitrary family of
parameters satisfying the inequalities of the open strip. -/
noncomputable section
open Complex Filter Finset
open scoped Real Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open Step33 Step37 Step65.Ray MetricForm.Line
variable {M : ℕ} {b : Bool} {T : Type} [TopologicalSpace T] {a x t : T → ℝ}

def start (M : ℕ) (b : Bool) (a x t : ℝ) := point (M+1) b (π*a) x t

theorem product (ha : Continuous a) (hx : Continuous x) (ht : Continuous t)
    (h : ∀ z, Valid (M+1) b (π*a z) (t z)) (hu : ∀ z, x z ≠ 0) (s : T) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ z in 𝓝 s, a z ∈ Set.Ioo (0:ℝ) 1 →
      Irrational (a z) → ∀ n (d : Step65.Physical.Data n (a z)),
      (∑ i, ‖divided d M (start M b (a z) (x z) (t z)) i‖) ≤
        C * r^(2*n/(3*(M+1))) * 2^(2*n) := by
  let α := fun z => π*a z
  let v := fun z => start M b (a z) (x z) (t z)
  have hα : Continuous α := continuous_const.mul ha
  have he := strip hα hx ht h hu
  have hp : Continuous (fun z => prefactor M (atAngle (a z)) (v z)) :=
    prefactor_continuous M he.angle he.first he.pure he.nonzero he.first_ne
  let D := prefactor M (atAngle (a s)) (v s) + 1
  have hD : 0 ≤ D := add_nonneg (prefactor_nonneg _ _ _) zero_le_one
  have hb : ∀ᶠ z in 𝓝 s, prefactor M (atAngle (a z)) (v z) < D :=
    hp.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨C,r,hC,hr,hr',hw⟩ := estimate hα hx ht h hu s
  refine ⟨D*C,r,mul_nonneg hD hC,hr,hr',(hb.and hw).mono ?_⟩
  rintro z ⟨hz,hz'⟩ hz₁ hz₂ n d
  exact (normalized (M:=M) (C:=C) (r:=r) (v:=v z) d hz₁ hz₂ (he.first_ne z) (hz' _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hz.le hC) (by positivity)) (by positivity))

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! The two angular conditions give all the sine inequalities
in the strip, and remain valid on every shorter normal segment. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Fusion.Band
open Angles Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
attribute [local instance] period
variable {a θ t m : ℝ} {i j : ℤ} {M : ℕ} {b : Bool}

structure Region (M : ℕ) (b : Bool) (a t : ℝ) : Prop where
  angle : |t| < π/2
  regular : ∀ k : ℕ, 0<k → k≤M+2 → sin (k*(π*a)) ≠ 0
  link : ∀ k : ℕ, 0<k → k≤M+1 → 0 < sign b * sin (k*(π*a)) * sin ((M+2-k:ℕ)*(π*a))
  side : ∀ k : ℕ, 0<k → k≤M+1 → sin t^2 < sin (k*(π*a))^2

def InStrip (M : ℕ) (b : Bool) (i j : ℤ) (a θ : ℝ) : Prop :=
  Region M b a (offset M b i j a θ)

theorem Region.valid (h : Region M b a t) : Valid (M+1) b (π*a) t where
  regular := h.regular
  positive k hk := by
    have he := h.link (k+1) (by omega) (by omega)
    rw [show M+2-(k+1)=M+1-k by omega,Nat.cast_add,Nat.cast_one] at he
    exact he
  shifted k hk hd _ hy := sin_smaller hy h.angle.le (h.side k hk hd)

theorem representative (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a)
    (h : Allowed (score a θ) i (i+↑(M+2:ℕ))) : ∃ b j, InStrip M b i j a θ := by
  obtain ⟨b,j,hj⟩ := nearest (middle (M+2) i a θ)
  have ht := strict_offset (interior_of_allowed h) hj
  refine ⟨b,j,ht,?_,?_,fun k hk hd => (inequalities (interior_of_allowed h) b j hk hd).2⟩
  · intro k hk hd he
    apply regular_angle ha hi (M+1) k hk hd
    rw [show Step65.Ray.atAngle a = anisotropy (π*a) from rfl,p_value,he]
    simp
  intro k hk hd
  exact pos_of_mul_pos_left (by convert (inequalities (interior_of_allowed h) b j hk hd).1 using 1; ring)
    (cos_pos_of_mem_Ioo (abs_lt.mp ht)).le

set_option maxHeartbeats 500000 in
theorem Region.near (h : Region M b a t) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,t), Region M b p.1 p.2 := by
  have h₁ : Continuous (fun p : ℝ × ℝ => |p.2|) := continuous_snd.abs
  have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,t), ∀ k ∈ Finset.Icc 1 (M+2),
      sin (k*(π*p.1)) ≠ 0 := by
    apply (Finset.Icc 1 (M+2)).eventually_all.mpr
    intro k hk
    exact (show Continuous (fun p : ℝ × ℝ => sin (k*(π*p.1))) by fun_prop).continuousAt.eventually_ne
      (h.regular k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  have h₃ : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,t), ∀ k ∈ Finset.Icc 1 (M+1),
      0 < sign b * sin (k*(π*p.1))*sin ((M+2-k:ℕ)*(π*p.1)) ∧ sin p.2^2 < sin (k*(π*p.1))^2 := by
    apply (Finset.Icc 1 (M+1)).eventually_all.mpr
    intro k hk
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    have hc : Continuous (fun p : ℝ × ℝ =>
        sign b * sin (k*(π*p.1))*sin ((M+2-k:ℕ)*(π*p.1))) := by fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => sin (k*(π*p.1))^2-sin p.2^2) := by fun_prop
    exact ((hc.tendsto (a,t)).eventually (lt_mem_nhds (h.link k hl hr))).and
      (((hd.tendsto (a,t)).eventually (lt_mem_nhds (sub_pos.mpr (h.side k hl hr)))).mono
        (fun _ e => sub_pos.mp e))
  filter_upwards [(h₁.tendsto (a,t)).eventually (gt_mem_nhds h.angle),h₂,h₃] with p hp hp' hp''
  exact ⟨hp,fun k hk hd => hp' k (Finset.mem_Icc.mpr ⟨hk,hd⟩),
    fun k hk hd => (hp'' k (Finset.mem_Icc.mpr ⟨hk,hd⟩)).1,
    fun k hk hd => (hp'' k (Finset.mem_Icc.mpr ⟨hk,hd⟩)).2⟩

theorem InStrip.eventually (h : InStrip M b i j a θ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,θ), InStrip M b i j p.1 p.2 := by
  have h₁ : Continuous (fun p : ℝ × ℝ => (p.1,offset M b i j p.1 p.2)) := by
    unfold offset middle azimuth;fun_prop
  exact (h₁.tendsto (a,θ)).eventually (Region.near h)

end XXZ.Step70.Fusion.Band
end

/-! Transfer the locally uniform bound to any representative of
the real angle and to the actual homogeneous eigenbasis. -/
noncomputable section
open Complex Filter Finset
open scoped Real Topology
namespace XXZ.Step70.Fusion.Band
open Angles Step33 Step37 Step37.FcWronskian Step65.Ray Step61.Site
open Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm.Line
open Step61.Site.Fusion.Spin.Pass
attribute [local instance] period
variable {a x θ : ℝ} {i j : ℤ} {M n : ℕ} {b : Bool} {v : ℂ}

theorem sourcePair_periodic (M n : ℕ) (η : ℂ) :
    Function.Periodic (sourcePair M n η) (π*I) := by
  intro w
  simp only [sourcePair,Step61.Site.Fusion.shift_add_pi,Step61.Site.Fusion.source_periodic n _]

theorem divided_period (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) (hv : v.re ≠ 0) (j : ℤ) :
    divided d M (v+j*(π*I)) r = divided d M v r := by
  have h : (v+atAngle a).re ≠ 0 := by simp [Step65.Ray.pure,hv]
  rw [Pass.divided,Pass.divided,probe_period d ha hi r (M+2) hv j,
    add_right_comm v,probe_period d ha hi r M h j,(sourcePair_periodic _ _ _).int_mul j v]

theorem initial_eq_start (x a θ : ℝ) (b : Bool) (M : ℕ) (i j : ℤ) :
    initial x a θ i = start M b a x (offset M b i j a θ) + j*(π*I) := by
  unfold initial atAngle start MetricForm.Line.point anisotropy offset middle azimuth MetricForm.Line.phase base
  push_cast
  ring

theorem error_divided (d : Step65.Physical.Data n a) (M : ℕ) (i : ℤ) (z : ℂ) (r : Word n) :
    error d M i z r = divided d M (initial z.re a z.im i) r := by
  have h : initial z.re a z.im (i+1) = initial z.re a z.im i + atAngle a := by
    unfold initial;push_cast;ring
  simp only [error,Pass.divided,sourcePair,scale,h,←initial_shift,show i+↑(M+2:ℕ) = i+M+2 by omega]

theorem error_eq (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) (i j : ℤ) (b : Bool) {z : ℂ} (hz : z.re≠0) :
    error d M i z r = divided d M (start M b a z.re (offset M b i j a z.im)) r := by
  rw [error_divided,initial_eq_start _ _ _ b M i j]
  exact divided_period d ha hi r M (by rw [start,point_re];exact div_ne_zero hz two_ne_zero) j

theorem local_product {z : ℂ}
    (hx : z.re ≠ 0) (h : ∃ b j, InStrip M b i j a z.im) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ᶠ q : ℝ × ℂ in 𝓝 (a,z),
      q.1 ∈ Set.Ioo (0:ℝ) 1 → Irrational q.1 → ∀ n (d : Step65.Physical.Data n q.1),
      (∑ l, ‖error d M i q.2 l‖) ≤ C * r^(2*n/(3*(M+1))) * 2^(2*n) := by
  obtain ⟨b,j,hb⟩ := h
  let p := fun q : ℝ × ℂ => q.2.re≠0 ∧ InStrip M b i j q.1 q.2.im
  have hp : p (a,z) := ⟨hx,hb⟩
  have he : ∀ᶠ q in 𝓝 (a,z), p q :=
    (((continuous_re.comp continuous_snd).continuousAt (x:=(a,z))).eventually_ne hx).and
      (((continuous_fst.prodMk (continuous_im.comp continuous_snd)).tendsto (a,z)).eventually
        hb.eventually)
  let s : Subtype p := ⟨(a,z),hp⟩
  let α : Subtype p → ℝ := fun q => q.val.1
  let y : Subtype p → ℝ := fun q => q.val.2.re
  let t : Subtype p → ℝ := fun q => offset M b i j q.val.1 q.val.2.im
  have hα : Continuous α := continuous_subtype_val.fst
  have hy : Continuous y := continuous_re.comp continuous_subtype_val.snd
  have ht : Continuous t := by unfold t offset middle azimuth;fun_prop
  obtain ⟨C,r,hC,hr,hr',hw⟩ := Pass.product hα hy ht
    (fun q => Region.valid q.property.2) (fun q => q.property.1) s
  refine ⟨C,r,hC,hr,hr',?_⟩
  rw [←map_nhds_subtype_coe_eq_nhds hp he,eventually_map]
  apply hw.mono
  intro q hq ha' hi' n d
  simp_rw [fun r => error_eq d ha' hi' r M i j b q.property.1]
  exact hq ha' hi' n d

end XXZ.Step70.Fusion.Band
end


