import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second difference at h = r/R² has far-root error O(h/R).
The second Poisson scale h/R² bounds the logarithmic cost of close roots. -/
open Filter Real Set
open scoped Topology
noncomputable section
namespace XXZ.Step70.Poisson

def scale (r : ℝ) := 1-log r
def small (r : ℝ) := r / scale r ^ 2
def tiny (r : ℝ) := small r / scale r ^ 2

lemma large : Tendsto scale (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (1-b))] with r hr
  unfold scale
  linarith

lemma sizes {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    1 ≤ scale r ∧ 0 < tiny r ∧ tiny r ≤ small r ∧ small r ≤ r := by
  have h : 1 ≤ scale r := by unfold scale; linarith [log_nonpos hr.1.le hr.2]
  have hp : 0 < scale r := zero_lt_one.trans_le h
  have h1 := one_le_pow₀ h (n:=2)
  have h2 := hr.1
  have h3 : 0 < small r := by unfold small;positivity
  exact ⟨h,div_pos h3 (by positivity), div_le_self h3.le h1, div_le_self h2.le h1⟩

lemma small_limit : Tendsto small (𝓝[>] 0) (𝓝[>] 0) := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx h1
      exact ⟨hx,h1⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x:=0)) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (he.mono fun r hr => ((sizes hr).2.1.trans_le (sizes hr).2.2.1).le)
      (he.mono fun r hr => (sizes hr).2.2.2)
  exact he.mono fun r hr => (sizes hr).2.1.trans_le (sizes hr).2.2.1

lemma final_bound {c C r m : ℝ} (hc : 0 < c) (hC : 0 < C) (hm : 0 ≤ m)
    (hr : r ∈ Ioc (0:ℝ) 1) (h0 : 28*C/c ≤ scale r)
    (h : c*small r ≤ 2*(C*tiny r*(1-log (tiny r))) +
       4*(small r/r)^2*(C*r*(1-log r))+2*(log (small r)-log (tiny r))*m) :
    (c/8)*r/scale r^3 ≤ m := by
  obtain ⟨h1,ht,hts,_⟩ := sizes hr
  have hp := zero_lt_one.trans_le h1
  have hs := ht.trans_le hts
  have hlog : log (tiny r) = log (small r) - 2*log (scale r) := by
    rw [tiny,log_div hs.ne' (by positivity),log_pow];norm_num
  have hlog' : log (small r) = log r - 2*log (scale r) := by
    rw [small,log_div hr.1.ne' (by positivity),log_pow];norm_num
  have hu := log_le_sub_one_of_pos hp
  have hn : 1-log (tiny r) ≤ 5*scale r := by
    linarith only [hlog,hlog',hu,show scale r = 1-log r by rfl]
  have hn' : 2*(C*tiny r*(1-log (tiny r))) ≤ 10*C*small r/scale r := by
    refine le_trans (b:=(2*(C*tiny r*(5*scale r)))) ?_ ?_
    · gcongr
    rw [tiny]
    field_simp
    <;> norm_num
  have hf : 4*(small r/r)^2*(C*r*(1-log r)) = 4*C*small r/scale r := by
    change 4*(small r/r)^2*(C*r*scale r) = _
    have := hr.1
    unfold small
    field_simp
  have he : 28*C*small r/scale r ≤ c*small r := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h0) hs.le]
  have hfin : c*small r ≤ 8*scale r*m := by
    rw [hlog] at h hn'
    simp only [div_eq_mul_inv] at hn' hf he h
    linarith only [h,hn',hf,he,
      mul_le_mul_of_nonneg_right hu hm,hm]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [small,←mul_div_assoc,div_le_iff₀ (by positivity)] at hfin
  linarith

end XXZ.Step70.Poisson
