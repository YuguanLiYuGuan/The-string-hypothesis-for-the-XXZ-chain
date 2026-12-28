import XXZ.PhaseFourShiftGrid

/-! The exceptional angles include both endpoints.  The radius used
to avoid them is exponentially small in n, even on a subsequence. -/
noncomputable section
open Filter Real Set
open scoped Topology
namespace XXZ.Step70.Shift
open Arithmetic Arithmetic.Near Step37
variable {n : ℕ} {x y ε : ℝ}

variable {u : ℕ → ℝ} {j : ℕ → ℕ}

theorem sparse {b : ℝ} (hb : 0 ≤ b) (hj : Tendsto j atTop atTop) :
    ∀ᶠ i in atTop, 8*exp (-((b+1)*j i)) < 4*(1/(j i:ℝ)^2)^2 := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (tendsto_natCast_atTop_atTop.comp hj)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hj.eventually (eventually_gt_atTop 0)] with i hi hn
  let m : ℝ := j i
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hn
  have he : exp (-((b+1)*m)) ≤ exp (-m) := exp_le_exp.mpr (by nlinarith)
  change m^4 * exp (-m) < 1/2 at hi
  change 8*exp (-((b+1)*m)) < 4*(1/m^2)^2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8)) ?_
  field_simp
  linarith

theorem choose_angle {b : ℝ} (hb : 0 ≤ b) (hx : x ∈ Ioo (-2:ℝ) 2)
    (hj : Tendsto j atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (angleOf (x/2))) ∧
    ∀ᶠ i in atTop, a i ∈ Ioo (0:ℝ) 1 ∧ Irrational (a i) ∧
      |2*point (a i)-u i| ≤ 3*exp (-((b+1)*j i)) ∧
      Avoids (j i) (exp (-((b+1)*j i))) (2*point (a i)) := by
  let ε := fun i => exp (-((b+1)*j i))
  have ht : Tendsto ε atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.comp hj).const_mul_atTop
      (show 0 < b+1 by linarith))
  have hl := tendsto_const_nhds (x:=(-2:ℝ)) (f:=atTop (α:=ℕ))
  have hr := tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop (α:=ℕ))
  have ho : ∀ᶠ i in atTop, ∃ a ∈ Ioo (0:ℝ) 1, Irrational a ∧ |2*point a-u i| ≤ 3*ε i ∧
      Avoids (j i) (ε i) (2*point a) := by
    filter_upwards [sparse hb hj,
      (hl.add (ht.const_mul 4)).eventually_lt hu (by linarith [hx.1]),
      hu.eventually_lt (hr.sub (ht.const_mul 4)) (by linarith [hx.2])]
      with i h hi hj' using select (exp_pos _) h hi hj'
  obtain ⟨i₀,hh⟩ := eventually_atTop.1 ho
  choose! a ha using hh
  have he := (eventually_ge_atTop i₀).mono fun i hi => ha i hi
  refine ⟨a,?_,he⟩
  have hv : Tendsto (fun i => 2*point (a i)-u i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun i => 3*ε i) ?_ ?_
    · filter_upwards [he] with i hi
      simpa only [Real.norm_eq_abs] using hi.2.2.1
    simpa using ht.const_mul 3
  have hp : Tendsto (fun i => point (a i)) atTop (𝓝 (x/2)) := by
    simpa only [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (hv.add hu).div_const 2
  have hc : Continuous angleOf := by unfold angleOf;fun_prop
  apply ((hc.tendsto _).comp hp).congr'
  exact he.mono fun _ hi => angleOf_point (Ioo_subset_Icc_self hi.1)

end XXZ.Step70.Shift

