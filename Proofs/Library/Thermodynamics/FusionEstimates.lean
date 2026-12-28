import XXZ.PhaseFourFusionBlock
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Step 70, §§2–3. Rates for fixed finite segments, with a one-sided
bound for minors C that may vanish identically. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.Step70.Fusion

def Upper (f : ℕ → ℂ) (r : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ‖f n‖ ≤ exp (2*n*(r+ε))

def Rate (f : ℕ → ℂ) (r : ℝ) : Prop :=
  (∀ᶠ n in atTop, f n ≠ 0) ∧ Tendsto (fun n => log ‖f n‖/(2*n)) atTop (𝓝 r)

variable {f g : ℕ → ℂ} {r s : ℝ}

theorem Rate.up (h : Rate f r) : Upper f r := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,h.1,h.2.eventually
    (ge_mem_nhds (show r < r+ε by linarith))] with n hn h1 h2
  rwa [← log_le_iff_le_exp (norm_pos_iff.mpr h1),mul_comm (2*(n:ℝ)),← div_le_iff₀
    (by positivity : 0 < 2*(n:ℝ))]

theorem Upper.mono (h : Upper f r) (hr : r ≤ s) : Upper f s := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  apply hn.trans; gcongr

theorem Upper.mul (h : Upper f r) (hg : Upper g s) :
    Upper (fun n => f n*g n) (r+s) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),hg _ (half_pos hε)] with n hn hm
  rw [norm_mul,show 2*(n:ℝ)*(r+s+ε)=2*n*(r+ε/2)+2*n*(s+ε/2) by ring, exp_add]
  exact mul_le_mul hn hm (norm_nonneg _) (exp_pos _).le

theorem Upper.sub (h : Upper f r) (hg : Upper g r) :
    Upper (fun n => f n-g n) r := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),hg _ (half_pos hε),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ε))] with n hn hm h1
  apply (norm_sub_le _ _).trans
  apply (add_le_add hn hm).trans
  rw [← two_mul,show 2*(n:ℝ)*(r+ε)=n*ε+2*n*(r+ε/2) by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((n:ℝ)*ε), (div_le_iff₀ hε).mp h1]) (exp_pos _).le

theorem Rate.mul (h : Rate f r) (hg : Rate g s) : Rate (fun n => f n*g n) (r+s) := by
  refine ⟨(h.1.and hg.1).mono (fun n hn => mul_ne_zero hn.1 hn.2), (h.2.add hg.2).congr' ?_⟩
  filter_upwards [h.1,hg.1] with n hn hm
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hm),add_div]

theorem Rate.inv (h : Rate f r) : Rate (fun n => (f n)⁻¹) (-r) := by
  refine ⟨h.1.mono fun n hn => inv_ne_zero hn,h.2.neg.congr' ?_⟩
  filter_upwards with n
  rw [norm_inv,log_inv,neg_div]

theorem Upper.div (h : Upper f r) (hg : Rate g s) :
    Upper (fun n => f n/g n) (r-s) := by
  simp_rw [div_eq_mul_inv,sub_eq_add_neg]
  exact h.mul hg.inv.up

theorem Upper.of_prod (h : Upper (fun n => f n * g n) s) (hf : Rate f r) :
    Upper g (s-r) := by
  intro ε hε
  filter_upwards [h.div hf ε hε, hf.1] with n hn hm
  rwa [mul_div_cancel_left₀ _ hm] at hn

theorem Upper.small (h : Upper f r) (hr : r < 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖f n‖ ≤ ε := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*(-r)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
  filter_upwards [h (-r/2) (by linarith),
    (tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually (ge_mem_nhds hε)] with n hn hm
  rw [show 2*(n:ℝ)*(r+ -r/2)= -(n*(-r)) by ring] at hn
  exact hn.trans hm

end XXZ.Step70.Fusion
end

/-! The recursive bound for C of step 70, before (8).
Only the two leading rates and the strict ordering of the endpoints enter. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Fusion
variable {i k j : ℤ} {F : ℕ → Data} {x H : ℤ → ℝ}

def bias (i j : ℤ) : ℝ := (2*((j:ℝ)-i))⁻¹

def mainA (H : ℤ → ℝ) (i j : ℤ) :=
  (1/2+bias i j)*H i + (1/2-bias i j)*H j
def mainB (H : ℤ → ℝ) (i j : ℤ) :=
  (1/2-bias i j)*H i + (1/2+bias i j)*H j
def cap (H : ℤ → ℝ) (i k j : ℤ) :=
  mainB H i k + mainA H k j - H k

lemma split_bias (hl : i < k) (hr : k < j) :
    0 < bias i j ∧ bias i j < bias i k ∧ bias i j < bias k j := by
  have h : (i:ℝ) < k := by exact_mod_cast hl
  have h' : (k:ℝ) < j := by exact_mod_cast hr
  unfold bias
  refine ⟨inv_pos.mpr (by linarith),?_,?_⟩ <;> simp only [← one_div] <;>
    apply one_div_lt_one_div_of_lt <;> linarith

lemma cap_bound (hl : i < k) (hr : k < j) (hi : H k < H i) (hj : H k < H j) :
    cap H i k j < mainA H i j ∧ cap H i k j < mainB H i j := by
  obtain ⟨hp,h₁,h₂⟩ := split_bias hl hr
  unfold cap mainA mainB
  constructor
  · linarith only [mul_pos (show 0 < bias i k + bias i j by linarith) (sub_pos.mpr hi),
      mul_pos (sub_pos.mpr h₂) (sub_pos.mpr hj)]
  · linarith only [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hi),
      mul_pos (show 0 < bias k j + bias i j by linarith) (sub_pos.mpr hj)]

structure Rates (F : ℕ → Data) (x H : ℤ → ℝ) : Prop where
  inj : Function.Injective x
  order : ∀ a b, x a < x b → H b < H a
  regular : ∀ a, ∀ᶠ n in atTop, (F n).Regular a
  source : ∀ a, Rate (fun n => (F n).h a) (H a)
  apart : ∀ a b, Allowed x a b → Tendsto (fun n => (F n).p a b) atTop (𝓝 1)
  left : ∀ a b, Allowed x a b → Rate (fun n => (F n).A a b) (mainA H a b)
  right : ∀ a b, Allowed x a b → Rate (fun n => (F n).B a b) (mainB H a b)

lemma adjacent (i j : ℤ) (h : j = i+1) (f : Data) : f.C i j = 0 := by
  have he : Finset.Ioo i j = ∅ := by ext b; simp; omega
  simp [Data.C,Data.inside,he]

lemma zero_minor (i j : ℤ) (F : ℕ → Data) (h : j = i+1) (r : ℝ) :
    Upper (fun n => (F n).C i j) r := by
  intro ε hε
  filter_upwards with n
  rw [adjacent i j h,norm_zero]; exact (exp_pos _).le

lemma Rates.minor (h : Rates F x H) (ha : Allowed x i j) (hk : Pivot x i k j)
    (hl : Upper (fun n => (F n).C i k) (mainB H i k))
    (hr : Upper (fun n => (F n).C k j) (mainA H k j)) :
    Upper (fun n => (F n).C i j) (cap H i k j) := by
  obtain ⟨hl',hr'⟩ := hk.children ha
  have hu := ((h.right i k hl').up.mul (h.left k j hr').up).sub (hl.mul hr)
  apply Upper.of_prod _ (h.source k)
  intro ε hε
  filter_upwards [h.regular k,hu ε hε] with n hn hm
  rw [((F n).minors hk.1 hk.2.1 hn).1]
  exact hm

set_option maxHeartbeats 900000 in
lemma Rates.recursive {i j : ℤ} (h : Rates F x H) (ha : Allowed x i j) :
    Upper (fun n => (F n).C i j) (mainA H i j) ∧
    Upper (fun n => (F n).C i j) (mainB H i j) := by
  by_cases hh : j=i+1
  · exact ⟨zero_minor _ _ _ hh _,zero_minor _ _ _ hh _⟩
  have hij := ha.1
  obtain ⟨k,hk⟩ := exists_pivot h.inj (show i+1 < j by omega)
  obtain ⟨hl,hr⟩ := hk.children ha
  have hd := hk.1
  have he := hk.2.1
  have hu := h.minor ha hk (Rates.recursive h hl).2 (Rates.recursive h hr).1
  obtain ⟨hi,hj⟩ := ha.2 k hd he
  have hm := cap_bound hd he (h.order _ _ hi) (h.order _ _ hj)
  exact ⟨hu.mono hm.1.le,hu.mono hm.2.le⟩
termination_by (j-i).toNat
decreasing_by all_goals omega

lemma Rates.bound (h : Rates F x H) (ha : Allowed x i j) (hk : Pivot x i k j) :
    Upper (fun n => (F n).C i j) (cap H i k j) :=
  h.minor ha hk (h.recursive (hk.children ha).1).2 (h.recursive (hk.children ha).2).1

end XXZ.Step70.Fusion
end

/-! Step 70, (6),(8). Orientation is kept explicit. The only comparison
of nonadjacent values of H used below is the strict four-point bound. -/
noncomputable section
open Filter Real
open scoped Topology
namespace XXZ.Step70.Fusion
variable {i e k j : ℤ} {F : ℕ → Data} {x H : ℤ → ℝ}

def FourPoints (x H : ℤ → ℝ) : Prop :=
  ∀ i k j, Allowed x i j → Pivot x i k j →
    (∀ e, Pivot x i e k → bias k j ≤ bias i e ∧
      (bias k j - bias i j)*(H j-H i) < (bias i e+bias e k)*(H k-H e)) ∧
    (∀ e, Pivot x k e j → bias i k ≤ bias e j ∧
      (bias i k - bias i j)*(H i-H j) < (bias k e+bias e j)*(H k-H e))

lemma Rates.small_left (h : Rates F x H) (hg : FourPoints x H)
    (ha : Allowed x i j) (hk : Pivot x i k j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖(F n).cL i k j‖ ≤ ε := by
  by_cases ht : k = i+1
  · filter_upwards with n; simpa [Data.cL,adjacent i k ht] using he.le
  have hik := hk.1
  obtain ⟨e,he'⟩ := exists_pivot h.inj (show i+1 < k by omega)
  obtain ⟨hl,hr⟩ := hk.children ha
  obtain ⟨hb,hc⟩ := (hg i k j ha hk).1 e he'
  have hh := h.order _ _ (ha.2 k hk.1 hk.2.1).1
  refine (((h.bound hl he').mul (h.left i j ha).up).div
    ((h.left k j hr).mul (h.source i))).small ?_ he
  unfold cap mainA mainB
  linarith only [hc,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hh.le)]

lemma Rates.small_right (h : Rates F x H) (hg : FourPoints x H)
    (ha : Allowed x i j) (hk : Pivot x i k j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ‖(F n).cR i k j‖ ≤ ε := by
  by_cases ht : j = k+1
  · filter_upwards with n; simpa [Data.cR,adjacent k j ht] using he.le
  have hkj := hk.2.1
  obtain ⟨e,he'⟩ := exists_pivot h.inj (show k+1 < j by omega)
  obtain ⟨hl,hr⟩ := hk.children ha
  obtain ⟨hb,hc⟩ := (hg i k j ha hk).2 e he'
  have hh := h.order _ _ (ha.2 k hk.1 hk.2.1).2
  refine (((h.bound hr he').mul (h.right i j ha).up).div
    ((h.right i k hl).mul (h.source j))).small ?_ he
  unfold cap mainA mainB
  linarith only [hc,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hh.le)]

lemma Rates.product_small (h : Rates F x H) (ha : Allowed x i j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (F n).ProductBound ε i j := by
  simpa only [Data.ProductBound,sub_self,norm_zero] using
    (((h.apart i j ha).sub (tendsto_const_nhds (x := (1:ℂ)))).norm.eventually
      (ge_mem_nhds (show ‖(1:ℂ)-1‖ < ε by simpa using he)))

lemma Rates.fixed_strip (h : Rates F x H) (hg : FourPoints x H) (i j : ℤ)
    {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/64) : ∀ᶠ n in atTop, Strip (F n) x ε i j := by
  let S := Finset.Icc i j
  have hm : ∀ᶠ n in atTop, ∀ a ∈ S, (F n).Regular a := by
    rw [Filter.eventually_all_finset];exact fun a _ => h.regular a
  have hp : ∀ᶠ n in atTop, ∀ a ∈ S, ∀ b ∈ S, Allowed x a b →
      (F n).ProductBound ε a b ∧ ∀ k ∈ S, Pivot x a k b →
        ‖(F n).cL a k b‖ ≤ ε ∧ ‖(F n).cR a k b‖ ≤ ε := by
    rw [Filter.eventually_all_finset]
    intro a _
    rw [Filter.eventually_all_finset]
    intro b _
    by_cases ha : Allowed x a b
    · have hu : ∀ᶠ n in atTop, ∀ k ∈ S, Pivot x a k b →
          ‖(F n).cL a k b‖ ≤ ε ∧ ‖(F n).cR a k b‖ ≤ ε := by
        rw [Filter.eventually_all_finset]
        intro k _
        by_cases hk : Pivot x a k b
        · exact ((h.small_left hg ha hk he).and (h.small_right hg ha hk he)).mono fun _ h _ => h
        · simp [hk]
      exact ((h.product_small ha he).and hu).mono fun _ h _ => h
    · simp [ha]
  filter_upwards [hm,hp] with n hn hf
  have ha (a b : ℤ) (hi : i ≤ a) (hj : b ≤ j) (hh : Allowed x a b) :=
    hf a (Finset.mem_Icc.mpr ⟨hi,hh.1.le.trans hj⟩) b
      (Finset.mem_Icc.mpr ⟨hi.trans hh.1.le,hj⟩) hh
  exact ⟨hs,fun b hi hj => hn b (Finset.mem_Icc.mpr ⟨hi,hj⟩),
    fun a b hi hj hh => (ha a b hi hj hh).1,
    fun a k b hi hj hh hk => ((ha a b hi hj hh).2 k
      (Finset.mem_Icc.mpr ⟨hi.trans hk.1.le,hk.2.1.le.trans hj⟩) hk).1,
    fun a k b hi hj hh hk => ((ha a b hi hj hh).2 k
      (Finset.mem_Icc.mpr ⟨hi.trans hk.1.le,hk.2.1.le.trans hj⟩) hk).2⟩

end XXZ.Step70.Fusion
end
