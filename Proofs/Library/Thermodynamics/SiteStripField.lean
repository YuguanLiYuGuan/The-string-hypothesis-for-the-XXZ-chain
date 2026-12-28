import XXZ.PhaseFourSiteStripPhysical
import XXZ.PhaseFourFusionAe

/-! Step 70, §2. Source and nonvanishing on the angular sections
away from x = 0. No condition on the location of the Q roots. -/
noncomputable section
open Complex Polynomial Matrix MeasureTheory Filter
open scoped Real Topology ComplexConjugate
namespace XXZ.Step70.Fusion
open Angles Step33 Step37 Step37.FcWronskian Step65.Ray Step61.Site
attribute [local instance] period
variable {n : ℕ} {a x : ℝ} {i j : ℤ} {u : ℕ → ℝ}

theorem wave_injective (x : ℝ) : Function.Injective (wave x) := by
  intro θ ψ he
  apply AddCircle.injective_toCircle Real.two_pi_pos.ne'
  exact Subtype.ext (mul_left_cancel₀ (exp_ne_zero (x:ℂ)) he)

theorem wave_size (x : ℝ) (θ : CircleAngle) : ‖wave x θ‖ = Real.exp x := by
  simp [wave,norm_exp]

theorem cylinder_injective (hx : x ≠ 0) : Function.Injective (cylinder x) := by
  intro θ ψ he
  have hn (θ : CircleAngle) : wave x θ ≠ 0 := norm_ne_zero_iff.mp (by
    rw [wave_size];exact (Real.exp_pos _).ne')
  have hm : wave x θ*wave x ψ ≠ 1 := by
    intro h
    have hh := congrArg norm h
    rw [norm_mul,wave_size,wave_size,←Real.exp_add,norm_one,Real.exp_eq_one_iff] at hh
    exact hx (by linarith)
  apply wave_injective x
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ (sub_ne_zero.mpr hm)
  rw [zero_mul]
  rw [cylinder,cylinder,div_left_inj₀ (by norm_num : (4:ℂ) ≠ 0),sub_left_inj] at he
  have h1 := hn θ
  have h2 := hn ψ
  field_simp at he
  linear_combination he

theorem single_ne_ae (hx : x ≠ 0) {R : ℂ[X]} (hR : R ≠ 0) (δ : CircleAngle) :
    ∀ᵐ θ ∂(volume : Measure CircleAngle), single R x (θ+δ) ≠ 0 := by
  have hi : Function.Injective (fun θ => cylinder x (θ+δ)) :=
    fun _ _ h => add_right_cancel (cylinder_injective hx h)
  have hf := (finite_setOfPred_isRoot hR).preimage hi.injOn
  rw [ae_iff]
  simpa only [Set.preimage_ofPred_eq,not_not,single,IsRoot] using hf.countable.measure_zero volume

theorem source_ne (hx : x ≠ 0) (n : ℕ) (θ : CircleAngle) : source n x θ ≠ 0 := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [source_coe,tanh_eq_sinh_div_cosh,s]
  have hr : (((x:ℂ)+t*I)/2).re ≠ 0 := by simp [hx]
  have hs := Step61.Site.Fusion.sinh_off hr
  exact mul_ne_zero (div_ne_zero hs (Step61.Site.Fusion.cosh_off hr))
    (pow_ne_zero _ (pow_ne_zero _ hs))

theorem regular_ae (hx : x ≠ 0) (u : ℕ → ℝ) (P : ℕ → ℂ[X]) (h : ∀ n, P n ≠ 0) :
    ∀ᵐ θ ∂(volume : Measure CircleAngle), ∀ n i, (physical n (P n) x (u n) θ).Regular i := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro i
  filter_upwards [single_ne_ae hx (h n) (i • turn (u n) - ((π*u n:ℝ):CircleAngle)),
    single_ne_ae hx (h n) (i • turn (u n) + ((π*u n:ℝ):CircleAngle))] with θ hl hr
  rw [←add_sub_assoc] at hl
  rw [←add_assoc] at hr
  exact ⟨hl,hr,source_ne hx n _⟩

theorem cylinder_size (x t : ℝ) :
    ‖s (((x:ℂ)+t*I)/2)‖ = (Real.cosh x-Real.cos t)/2 := by
  let z := ((x:ℂ)+t*I)/2
  have h₁ : z + conj z = x := by simp [z,map_ofNat];ring
  have h₂ : z - conj z = t*I := by simp [z,map_ofNat];ring
  have h : cosh (z+conj z)-cosh (z-conj z)=2*(sinh z*conj (sinh z)) := by
    rw [cosh_add,cosh_sub,sinh_conj]
    ring
  rw [h₁,h₂,cosh_mul_I,mul_conj,normSq_eq_norm_sq] at h
  rw [s,norm_pow,←ofReal_inj,ofReal_div,ofReal_sub,ofReal_cosh,ofReal_cos,ofReal_ofNat,h]
  ring

theorem cylinder_field (x a t : ℝ) (i : ℤ) :
    Real.log ‖s (initial x a t i)‖ = field x a t i := by
  let b := t+i*(2*π*a)
  have he : initial x a t i=((x:ℂ)+(b:ℂ)*I)/2 := by
    unfold initial atAngle b
    push_cast
    ring
  have hh : Real.cos (score a t i) = -Real.cos b := by
    rw [score,turn,←AddCircle.coe_zsmul,←AddCircle.coe_sub,←AddCircle.coe_add,zsmul_eq_mul,
      show t-π+i*(2*π*a) = b-π by unfold b;ring,AddCircle.norm_eq,Real.cos_abs,
      Real.cos_sub_int_mul_two_pi,Real.cos_sub_pi]
  rw [he,cylinder_size,field,hh,sub_eq_add_neg]

theorem field_order (hx : x ≠ 0) (a : ℝ) (θ : CircleAngle) (i j : ℤ)
    (h : score a θ i < score a θ j) : field x a θ j < field x a θ i := by
  have hb : score a θ j ≤ π := by
    have hj := AddCircle.norm_le_half_period (x := ((θ-(π:CircleAngle))+j • turn a))
      (2*π) Real.two_pi_pos.ne'
    rw [abs_of_pos Real.two_pi_pos] at hj
    unfold score
    linarith
  have hc : Real.cos (score a θ j) < Real.cos (score a θ i) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) hb h
  exact Real.log_lt_log (by linarith [Real.one_lt_cosh.mpr hx,Real.neg_one_le_cos (score a θ j)])
    (by linarith)

theorem source_rate (hx : x ≠ 0) (hu : Tendsto u atTop (𝓝 a)) (P : ℕ → ℂ[X])
    (θ : CircleAngle) (i : ℤ) :
    Rate (fun n => (physical n (P n) x (u n) θ).h i) (field x a θ i) := by
  refine ⟨Eventually.of_forall (fun n => source_ne hx n _),?_⟩
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  change Tendsto (fun n => Real.log ‖(physical n (P n) x (u n) t).h i‖/(2*n))
    atTop (𝓝 (field x a t i))
  let z := fun b => initial x b t i
  have h : Tendsto (fun n => z (u n)) atTop (𝓝 (z a)) :=
    (show ContinuousAt z a by unfold z initial atAngle;fun_prop).tendsto.comp hu
  have hs (b : ℝ) : sinh (z b) ≠ 0 := Step61.Site.Fusion.sinh_off (initial_off hx b t i)
  have hc (b : ℝ) : cosh (z b) ≠ 0 := Step61.Site.Fusion.cosh_off (initial_off hx b t i)
  have hz (b : ℝ) : s (z b) ≠ 0 := pow_ne_zero _ (hs b)
  have ht (b : ℝ) : tanh (z b) ≠ 0 := by
    rw [tanh_eq_sinh_div_cosh];exact div_ne_zero (hs b) (hc b)
  have hy : Tendsto (fun n => tanh (z (u n))) atTop (𝓝 (tanh (z a))) := by
    simp_rw [tanh_eq_sinh_div_cosh]
    exact (continuous_sinh.continuousAt.tendsto.comp h).div
      (continuous_cosh.continuousAt.tendsto.comp h) (hc a)
  have h₁ := (hy.norm.log (norm_ne_zero_iff.mpr (ht a))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show (0:ℝ)<2 by norm_num))
  have h₂ : Tendsto (fun n => s (z (u n))) atTop (𝓝 (s (z a))) :=
    (continuous_sinh.continuousAt.tendsto.comp h).pow 2
  have h₃ := h₁.add (h₂.norm.log (norm_ne_zero_iff.mpr (hz a)))
  rw [zero_add,show z a = initial x a t i from rfl,cylinder_field] at h₃
  apply h₃.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [physical_h_coe,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (ht _))
    (norm_ne_zero_iff.mpr (pow_ne_zero _ (hz _))),norm_pow,Real.log_pow]
  push_cast
  unfold z
  field_simp

end XXZ.Step70.Fusion
end

/-! Only the normalized product and the left logarithm are needed.
The product also proves nonvanishing of both factors in the tail. -/
noncomputable section
open Complex Polynomial Matrix MeasureTheory Filter
open scoped Real Topology
namespace XXZ.Step70.Fusion
open Angles Step33 Step37 Step37.FcWronskian Step65.Ray
attribute [local instance] period
variable {n : ℕ} {a x : ℝ} {i j : ℤ} {u : ℕ → ℝ}

theorem Rate.congr {f g : ℕ → ℂ} {r : ℝ} (h : Rate f r) (e : ∀ n, f n = g n) :
    Rate g r := funext e ▸ h

theorem rate_both {F : ℕ → Data} {H : ℤ → ℝ} (hi : Rate (fun n => (F n).h i) (H i))
    (hj : Rate (fun n => (F n).h j) (H j)) (hp : Tendsto (fun n => (F n).p i j) atTop (𝓝 1))
    (hA : Tendsto (fun n => rlog n ((F n).A i j)) atTop (𝓝 (mainA H i j))) :
    Rate (fun n => (F n).A i j) (mainA H i j) ∧ Rate (fun n => (F n).B i j) (mainB H i j) := by
  have hpr : Rate (fun n => (F n).p i j) 0 :=
    ⟨hp.eventually_ne one_ne_zero,(hp.norm.log (by simp)).div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))⟩
  have ha : Rate (fun n => (F n).A i j) (mainA H i j) :=
    ⟨hpr.1.mono (fun _ h => left_ne_zero_of_mul (div_ne_zero_iff.mp h).1),hA⟩
  refine ⟨ha,?_⟩
  have h := (hpr.mul (hi.mul hj)).mul ha.inv
  rw [show 0+(H i+H j)+ -mainA H i j=mainB H i j by unfold mainA mainB;ring] at h
  have he : ∀ᶠ n in atTop, (F n).p i j * ((F n).h i * (F n).h j) *
      ((F n).A i j)⁻¹ = (F n).B i j := by
    filter_upwards [hi.1,hj.1,ha.1] with n hn hm ha'
    rw [Data.p,div_mul_cancel₀ _ (mul_ne_zero hn hm),mul_comm ((F n).A i j),
      mul_assoc,mul_inv_cancel₀ ha',mul_one]
  exact ⟨(h.1.and he).mono (fun _ hh => hh.2.symm.trans_ne hh.1),
    h.2.congr' (he.mono (fun n hn => congrArg (fun b : ℂ => Real.log ‖b‖/(2*n)) hn))⟩

theorem pair_adjacent (f : Data) (i : ℤ) (h : ∀ k, f.Regular k) (hr : ∀ k, f.r k = f.l (k+1)) :
    f.p i (i+1)=1 ∧ f.A i (i+1)=f.h i := by
  have hi : f.inside i (i+1)=0 := by
    rw [Data.inside,show Finset.Ioo i (i+1) = ∅ by ext k;simp,Finset.sum_empty]
  have hl : f.A i (i+1)=f.h i := by
    rw [Data.A,hi,add_zero,←hr i,f.clear_y (h i)]
  have hb : f.B i (i+1)=f.h (i+1) := by
    rw [Data.B,hi,zero_add,hr i,f.clear_y (h (i+1))]
  rw [Data.p,hl,hb,div_self (mul_ne_zero (h i).2.2 (h _).2.2)]
  exact ⟨rfl,rfl⟩

def line (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n) (x t : ℝ) (i : ℤ)
    (M n : ℕ) := probe (d n) (r n) M (initial x (u n) t i)

def scale (x a t : ℝ) (i : ℤ) (n : ℕ) :=
  tanh (initial x a t i) * s (initial x a t i)^(2*n)

def Strips (d : ∀ n, Step65.Physical.Data n (u n)) (r : ∀ n, Word n) (x a : ℝ) : Prop :=
  ∀ t : ℝ, Geometry (score a t) → ∀ (i : ℤ) (M : ℕ), 0 < M →
    Allowed (score a t) i (i+M+1) →
    Tendsto (fun n => line d r x t i M n * line d r x t (i+1) M n /
      (scale x (u n) t i n * scale x (u n) t (i+M+1) n)) atTop (𝓝 1) ∧
    Tendsto (fun n => rlog n (line d r x t i M n)) atTop (𝓝 (mainA (field x a t) i (i+M+1)))

theorem Strips.realizes {d : ∀ n, Step65.Physical.Data n (u n)} {r : ∀ n, Word n}
    (hx : x ≠ 0) (ha : Irrational a) (hu : Tendsto u atTop (𝓝 a))
    (hm : ∀ n, u n ∈ Set.Ioo (0:ℝ) 1) (hi : ∀ n, Irrational (u n)) (hs : Strips d r x a) :
    Realizes (fun n => physical n (Q n ((d n).w (r n))) x (u n)) x a := by
  let P := fun n => Q n ((d n).w (r n))
  have hn (n : ℕ) : P n ≠ 0 := (Q_leading n _).1.ne_zero
  filter_upwards [regular_ae hx u P hn,score_generic ha] with θ hθ hg
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective θ
  let F := fun n => physical n (P n) x (u n) t
  have hr : ∀ n k, (F n).Regular k := hθ
  have hh (i : ℤ) := source_rate hx hu P t i
  have he (i j : ℤ) (h : Allowed (score a t) i j) :
      Tendsto (fun n => (F n).p i j) atTop (𝓝 1) ∧
      Tendsto (fun n => rlog n ((F n).A i j)) atTop (𝓝 (mainA (field x a t) i j)) := by
    have hij := h.1
    by_cases h' : j=i+1
    · subst j
      have hp (n : ℕ) := pair_adjacent (F n) i (hr n) (physical_next n (P n) x (u n) t)
      have hA : mainA (field x a t) i (i+1)=field x a t i := by
        unfold mainA bias
        push_cast
        ring
      simp_rw [fun n => (hp n).1,fun n => (hp n).2,hA]
      exact ⟨tendsto_const_nhds,(hh i).2⟩
    let M := (j-i-1).toNat
    have hj : j=i+M+1 := by unfold M;omega
    obtain ⟨hp,hA⟩ := hs t hg i M (by unfold M;omega) (hj ▸ h)
    have hq (n : ℕ) : (F n).A i j=line d r x t i M n ∧ (F n).B i j=line d r x t (i+1) M n := by
      rw [hj]
      exact probe_pair (d n) (hm n) (hi n) (r n) M hx t i (fun k _ => hr n k)
    have h₀ (k : ℤ) (n : ℕ) : (F n).h k=scale x (u n) t k n := physical_h_coe n (P n) _ _ _ _
    rw [←hj] at hp hA
    simp_rw [Data.p,fun n => (hq n).1,fun n => (hq n).2,h₀]
    exact ⟨hp,hA⟩
  have hb (i j : ℤ) (h : Allowed (score a t) i j) :=
    rate_both (F:=F) (H:=field x a t) (i:=i) (j:=j) (hh i) (hh j) (he i j h).1 (he i j h).2
  exact ⟨hg.1,field_order hx _ _,fun k => Eventually.of_forall fun n => hr n k,hh,
    fun i j h => (he i j h).1,fun i j h => (hb i j h).1,fun i j h => (hb i j h).2⟩

end XXZ.Step70.Fusion
end


