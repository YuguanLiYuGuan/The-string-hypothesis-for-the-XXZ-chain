import Mathlib.Analysis.SpecialFunctions.Exp
import XXZ.PhaseFourDetOrbitApplied

/-! Step 63 resonance and Step 65 orbit. Uniform constants in
exp(C s). Here s is any real scale ≥ n, not the denominator.
A growing exponent is only used on a fixed numerical base. -/
noncomputable section
open Real
namespace XXZ.Step65.Orbits.Annulus

variable {ι : Type*} {s f g : ι → ℝ} {m n : ι → ℕ}

def Controlled (s f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 0 ≤ f i ∧ f i ≤ exp (C*s i)

def LinearSize (s : ι → ℝ) (m : ι → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (m i:ℝ) ≤ C*s i

def Scale (s : ι → ℝ) : Prop := ∀ i, 1 ≤ s i

theorem Scale.const (h : Scale s) (a : ℝ) (ha : 0 ≤ a) : Controlled s (fun _ => a) := by
  refine ⟨a,ha,fun i => ⟨ha,?_⟩⟩
  exact (le_mul_of_one_le_right ha (h i)).trans (le_trans (by linarith : a*s i ≤ a*s i+1)
    (Real.add_one_le_exp _))

theorem Controlled.of_bound (h : Controlled s f) (hg : ∀ i, 0 ≤ g i) (ht : ∀ i, g i ≤ f i) :
    Controlled s g := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun i => ⟨hg i,(ht i).trans (h i).2⟩⟩

theorem Controlled.nonneg (h : Controlled s f) (i : ι) : 0 ≤ f i := by
  obtain ⟨_,_,h⟩ := h
  exact (h i).1

theorem Controlled.mul (hf : Controlled s f) (hg : Controlled s g) :
    Controlled s (fun i => f i * g i) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b,by positivity,fun i => ⟨mul_nonneg (hf i).1 (hg i).1,?_⟩⟩
  rw [add_mul,Real.exp_add]
  exact mul_le_mul (hf i).2 (hg i).2 (hg i).1 (Real.exp_pos _).le

theorem Controlled.pow (hf : Controlled s f) (k : ℕ) :
    Controlled s (fun i => f i ^ k) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨k*a,by positivity,fun i => ⟨pow_nonneg (hf i).1 k,?_⟩⟩
  rw [mul_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (hf i).1 (hf i).2 _

theorem Controlled.add (hf : Controlled s f) (hg : Controlled s g) (h : Scale s) :
    Controlled s (fun i => f i + g i) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+(a+b),by positivity,fun i => ⟨add_nonneg (hf i).1 (hg i).1,?_⟩⟩
  have hs : 0 ≤ s i := le_trans zero_le_one (h i)
  have h₂ : 2 ≤ exp (s i) := by linarith [h i, Real.add_one_le_exp (s i)]
  rw [add_mul,one_mul,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
  rw [two_mul,add_mul]
  exact add_le_add ((hf i).2.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))))
    ((hg i).2.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))))

theorem LinearSize.add (hm : LinearSize s m) (hn : LinearSize s n) :
    LinearSize s (fun i => m i+n i) := by
  obtain ⟨a,ha,hm⟩ := hm
  obtain ⟨b,hb,hn⟩ := hn
  refine ⟨a+b,by positivity,fun i => ?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add (hm i) (hn i)

theorem LinearSize.of_le (hn : LinearSize s n) (h : ∀ i, m i ≤ n i) : LinearSize s m := by
  obtain ⟨a,ha,hn⟩ := hn
  exact ⟨a,ha,fun i => (Nat.cast_le.mpr (h i)).trans (hn i)⟩

theorem LinearSize.cast (hm : LinearSize s m) : Controlled s (fun i => (m i:ℝ)) := by
  obtain ⟨a,ha,hm⟩ := hm
  refine ⟨a,ha,fun i => ⟨by positivity,?_⟩⟩
  linarith [hm i,Real.add_one_le_exp (a*s i)]

theorem LinearSize.power (hm : LinearSize s m) (a : ℝ) (ha : 0 ≤ a) :
    Controlled s (fun i => a^m i) := by
  obtain ⟨b,hb,hm⟩ := hm
  refine ⟨b*a,by positivity,fun i => ⟨by positivity,?_⟩⟩
  apply (pow_le_pow_left₀ ha (show a ≤ exp a by linarith [Real.add_one_le_exp a]) _).trans
  rw [←Real.exp_nat_mul,mul_right_comm b a (s i)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hm i) ha)

end XXZ.Step65.Orbits.Annulus

end

/-! Step 65 orbit §2 (4). Track all coefficients in the
interpolation and Fourier estimates. Each transition uses only a
fixed number of sums and products in the exponential scale. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Orbits.Annulus
variable {ι : Type*} {s A B K U V T : ι → ℝ} {m M N a : ι → ℕ} {R H : ι → ℂ[X]} {u : ι → ℂ}

theorem LinearSize.interpolation (hm : LinearSize s m) :
    Controlled s (fun i => interpolationCost (m i)) :=
  hm.cast.mul (hm.power 12 (by norm_num))

theorem LinearSize.minor (hm : LinearSize s m) (hs : Scale s)
    (hu : Controlled s U) (hv : Controlled s V) (ht : Controlled s T) :
    Controlled s (fun i => minorCost (m i) (U i) (V i) (T i)) :=
  hm.interpolation.mul (hm.interpolation.mul
    ((hv.mul hv).mul (((hs.const 2 (by norm_num)).mul hm.cast).mul (ht.mul (hu.mul hu)))))

theorem row_control (hs : Scale s) (hm : LinearSize s m) (hM : LinearSize s M)
    (hr : Controlled s (fun i => coeffSum (R i))) :
    Controlled s (fun i => rowCost (m i) (M i) (R i)) :=
  (hM.cast.add (hs.const 1 (by norm_num)) hs).mul
    (hm.interpolation.mul (hr.mul (hM.power 11 (by norm_num))))

theorem wedge_control (hs : Scale s) (hm : LinearSize s m) (hM : LinearSize s M)
    (hN : LinearSize s N) (hr : Controlled s (fun i => coeffSum (R i))) :
    Controlled s (fun i => wedgeCost (m i) (M i) (N i) (R i)) :=
  ((hM.cast.add hN.cast hs).add (hs.const 1 (by norm_num)) hs).mul
    (hm.minor hs (hM.power 160 (by norm_num)) (hr.mul (hM.power 11 (by norm_num)))
      ((hs.const 22 (by norm_num)).mul ((hN.add hM).power 11 (by norm_num))))

theorem loss_control (hs : Scale s) (hm : LinearSize s m)
    (ha : LinearSize s a) (hN : LinearSize s N) (hk : Controlled s K) (hb : Controlled s B) :
    Controlled s (fun i => loss (m i) (a i) (N i) (K i) (B i)) := by
  have hc := hm.cast.mul ((hs.const 10 (by norm_num)).mul (hk.pow 2))
  simp only [loss,one_div,div_inv_eq_mul]
  exact (hc.mul (hN.power 2 (by norm_num))).add
    (hb.mul (((hc.pow 2).mul (ha.power 2 (by norm_num))).mul hm.cast)) hs

theorem distance_control (hs : Scale s) (hm : LinearSize s m)
    (hM : LinearSize s M) (hN : LinearSize s N) (ha : LinearSize s a)
    (hr : Controlled s (fun i => coeffSum (R i))) (hk : Controlled s K) :
    Controlled s (fun i => distanceCost (m i) (M i) (N i) (a i) (R i) (K i)) := by
  have hb := hk.add (row_control hs hm hM hr) hs
  have hc := (((hs.const 2 (by norm_num)).mul hM.cast).add (hs.const 1 (by norm_num)) hs).mul hb
  have ht := loss_control hs hm ha hN hc hb
  have h₁ := hs.const 1 (by norm_num)
  have hF := ((hm.cast.mul (hN.cast.add h₁ hs)).mul ht).mul (hN.power 2 (by norm_num))
  exact (hF.mul (wedge_control hs hm hM hN hr)).mul ((hN.cast.add hM.cast hs).add h₁ hs)

theorem separation_control (hs : Scale s) (hm : LinearSize s m)
    (hM : LinearSize s M) (hN : LinearSize s N)
    (hr : Controlled s (fun i => coeffSum (R i)))
    (hh : Controlled s (fun i => coeffSum (H i)))
    (hb : Controlled s B) (hu : Controlled s (fun i => ‖u i‖⁻¹)) :
    Controlled s (fun i => separationCost (m i) (M i) (N i) (R i) (H i) (B i) (u i)) := by
  have hsub : LinearSize s (fun i => N i-M i) := hN.of_le (fun _ => Nat.sub_le _ _)
  have hP := ((hm.cast.mul (hm.power 10 (by norm_num))).mul
    (hr.mul (hM.power 10 (by norm_num)))).mul (hh.mul (hsub.power 10 (by norm_num)))
  have hc := hP.add (hm.cast.mul (hb.mul ((hN.add hm).power 10 (by norm_num)))) hs
  exact (((hM.add hN).power 6 (by norm_num)).mul hu).mul hc

end XXZ.Step65.Orbits.Annulus
