import StringsIX.ProjIXJet
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Multiplication by an analytic prefactor tending to one leaves
each specific mixed logarithmic coefficient unchanged in the limit. -/
noncomputable section
namespace XXZ.StringsIX.Projected
open AnnalsGibbs.Distinct.ColumnTrace Jets Filter Complex Metric
open scoped Topology
set_option maxHeartbeats 560000
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [LinearOrder ι]
variable {F : ℕ → E → ℂ} {f g : E → ℂ} {x : ℝ}

theorem log_control
    (ha : ∀ᶠ p in 𝓝 0, ∀ n, AnalyticAt ℂ (F n) p)
    (ht : Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 0) (𝓝 1)) :
    Controlled (fun n p => log (F n p)) ∧ ∀ᶠ n in atTop, F n 0 ∈ slitPlane := by
  have hh := (continuousAt_clog one_mem_slitPlane).tendsto.comp ht
  rw [Complex.log_one] at hh
  have hu : ∀ᶠ p : ℕ × E in atTop ×ˢ 𝓝 0,
      F p.1 p.2 ∈ slitPlane ∧ ‖log (F p.1 p.2)‖ ≤ 1 := by
    filter_upwards [ht.eventually (isOpen_slitPlane.eventually_mem one_mem_slitPlane),
      hh.eventually (ball_mem_nhds _ (show (0:ℝ)<1 by norm_num))] with p hp hq
    exact ⟨hp,le_of_lt (by simpa only [mem_ball,dist_zero_right,Function.comp_apply] using hq)⟩
  obtain ⟨T,hT,V,hV,hTV⟩ := mem_prod_iff.mp hu
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hV ha)
  have hh' := h (mem_ball_self hR)
  constructor
  · refine ⟨R,hR,1,by norm_num,?_⟩
    filter_upwards [hT] with n hn
    intro y hy
    have e : F n y ∈ slitPlane ∧ ‖log (F n y)‖ ≤ 1 := hTV (a:=(n,y)) ⟨hn,(h hy).1⟩
    exact ⟨((h hy).2 n).clog e.1,e.2⟩
  filter_upwards [hT] with n hn
  exact (hTV (a:=(n,0)) ⟨hn,hh'.1⟩).1

theorem logarithm (hf : AnalyticAt ℂ f 0) (hx : 0 < x) (he : f 0 = x)
    (hg : AnalyticAt ℂ g 0) (hs : g 0 ∈ slitPlane) (N : ℕ) :
    (fun p => log (f p^N*g p)) =ᶠ[𝓝 0] fun p => (N:ℂ)*log (f p)+log (g p) := by
  have hz : f 0 ∈ slitPlane := he.symm ▸ ofReal_mem_slitPlane.mpr hx
  let C (p : E) := (N:ℂ)*log (f p)+log (g p)
  have ha : ContinuousAt (fun p => (C p).im) 0 :=
    Complex.continuous_im.continuousAt.comp
      ((continuousAt_const.mul (hf.clog hz).continuousAt).add (hg.clog hs).continuousAt)
  have hi : (C 0).im = arg (g 0) := by simp [C,he,← Complex.ofReal_log hx.le,Complex.log_im]
  have hp : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (C 0).im := by
    rw [hi]
    exact Ioo_mem_nhds (neg_pi_lt_arg _) ((arg_le_pi _).lt_of_ne (slitPlane_arg_ne_pi hs))
  filter_upwards [ha hp,hf.continuousAt.eventually_ne (slitPlane_ne_zero hz),
    hg.continuousAt.eventually_ne (slitPlane_ne_zero hs)] with p h h₁ h₂
  have hh : log (exp (C p)) = C p := Complex.log_exp h.1 h.2.le
  unfold C at hh
  rwa [Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log h₁,
    Complex.exp_log h₂] at hh

theorem scaled (e : ι → E) (hf : AnalyticAt ℂ f 0) (c : ℂ) (S : Finset ι) :
    mixed e S (fun p => c * f p) 0 = c * mixed e S f 0 := by
  have hc (T : Finset ι) :
      mixed e T (fun _ => c) = fun _ => if T = ∅ then c else 0 := by
    induction T using Finset.induction_on_min with
    | empty => simp [Jets.empty]
    | insert i T hi ih =>
      rw [Jets.insert_min e hi,ih]
      funext p
      simp [Jets.partialAt]
  change mixed e S ((fun _ => c) * f) 0 = _
  rw [Jets.mul _ analyticAt_const hf]
  simp [hc,ite_mul]

theorem mixed_limit (hf : AnalyticAt ℂ f 0) (hx : 0 < x) (he : f 0 = x)
    (ha : ∀ᶠ p in 𝓝 0, ∀ n, AnalyticAt ℂ (F n) p)
    (ht : Tendsto (fun p : ℕ × E => F p.1 p.2) (atTop ×ˢ 𝓝 0) (𝓝 1))
    (e : ι → E) (S : Finset ι) :
    Tendsto (fun n : ℕ => mixed e S (fun p => log (f p^n*F n p)) 0 / (n:ℂ))
      atTop (𝓝 (mixed e S (fun p => log (f p)) 0)) := by
  have hz : f 0 ∈ slitPlane := he.symm ▸ ofReal_mem_slitPlane.mpr hx
  obtain ⟨h,hs⟩ := log_control ha ht
  have ht' := (h.small e S).const_add (mixed e S (fun p => log (f p)) 0)
  rw [add_zero] at ht'
  apply ht'.congr'
  filter_upwards [hs,eventually_gt_atTop 0] with n hn hn'
  have hg := ha.self_of_nhds n
  rw [(Jets.congr e (logarithm hf hx he hg hn n) S).self_of_nhds]
  let q := fun p => (n:ℂ)*log (f p)
  change _ = mixed e S (q + fun p => log (F n p)) 0 / (n:ℂ)
  have hq : AnalyticAt ℂ q 0 := analyticAt_const.mul (hf.clog hz)
  rw [Jets.add e hq (hg.clog hn),show mixed e S q 0 = _ from scaled e (hf.clog hz) n S,
    add_div,mul_div_cancel_left₀ _ (by exact_mod_cast hn'.ne' : (n:ℂ) ≠ 0)]

#print axioms log_control
#print axioms logarithm
#print axioms scaled
#print axioms mixed_limit
end XXZ.StringsIX.Projected
end
