import StringsIX.GridIXApplication
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Construct the analytic phase on a convex open zero-free region. The
available positions have an equivalent definition directly in terms of
the multiplier, so they are independent of the chosen logarithm. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


variable {P Q f : ℂ → ℂ} {U : Set ℂ} {σ n a d : ℝ} {z : ℂ}

theorem analytic_log (hc : Convex ℝ U) (ho : IsOpen U) (hne : U.Nonempty)
    (ha : AnalyticOnNhd ℂ Q U) (hz : ∀ z ∈ U, Q z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ EqOn (exp ∘ f) Q U := by
  have hs : IsSimplyConnected U := by
    let := hc.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible U
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho ha.continuousOn
    (by rintro ⟨z,hz',ht⟩; exact hz z hz' ht)
  refine ⟨g,fun z hu => ?_,he⟩
  have hl : AnalyticAt ℂ (fun w => log (Q w / Q z)) z :=
    (ha z hu).div_const.clog (by rw [div_self (hz z hu)]; exact one_mem_slitPlane)
  have ht : Tendsto (fun w => (g w - g z).im) (𝓝 z) (𝓝 0) := by
    simpa only [Function.comp_def,Pi.sub_apply,sub_self,zero_im] using
      (continuous_im.continuousAt.comp
        ((hg.continuousAt (ho.mem_nhds hu)).sub (continuousAt_const (y:=g z)))).tendsto
  apply (hl.add (analyticAt_const (v:=g z))).congr
  filter_upwards [ho.mem_nhds hu,ht.eventually (Ioo_mem_nhds
    (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with w hw hi
  change log (Q w / Q z) + g z = g w
  rw [← he hw,← he hu,Function.comp_apply,Function.comp_apply,← Complex.exp_sub,
    Complex.log_exp hi.1 hi.2.le,sub_add_cancel]

structure Branch (P Q : ℂ → ℂ) (σ n : ℝ) (U : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ P U
  eq : ∀ z ∈ U, wave σ n (P z) = Q z

theorem exists_branch (hc : Convex ℝ U) (ho : IsOpen U) (hne : U.Nonempty)
    (ha : AnalyticOnNhd ℂ Q U) (hz : ∀ z ∈ U, Q z ≠ 0)
    (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) :
    ∃ P, Branch P Q σ n U := by
  obtain ⟨g,hg,he⟩ := analytic_log hc ho hne ha hz
  refine ⟨fun z => g z / coefficient σ n,fun z hu => (hg z hu).div_const,?_⟩
  intro z hu
  rw [wave,mul_div_cancel₀ _ (coefficient_ne hσ hn)]
  exact he hu

theorem wave_re (σ n : ℝ) (z : ℂ) :
    wave σ n z = (‖wave σ n z‖:ℂ) * wave σ n z.re := by
  simp only [wave,norm_exp,ofReal_exp,← exp_add]
  apply congrArg Complex.exp
  apply Complex.ext <;> simp only [coefficient,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
    re_ofNat,im_ofNat,add_re,add_im] <;> ring

def grid (Q : ℂ → ℂ) (a d : ℝ) : Set ℝ :=
  {x | x ∈ Ioc a d ∧ Q x = -(‖Q x‖:ℂ)}

def complexZeros (Q : ℂ → ℂ) (U : Set ℂ) (a d : ℝ) : Set ℂ :=
  {z | z ∈ U ∧ z.re ∈ Ioc a d ∧ 1 + Q z = 0}

theorem level_iff (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) :
    (∃ k, z.re = level n k) ↔ wave σ n z = -(‖wave σ n z‖:ℂ) := by
  have h : (∃ k, z.re = level n k) ↔ wave σ n z.re = -1 := by
    rw [wave_iff hσ hn]
    simp only [ofReal_inj]
  rw [h]
  have he := wave_re σ n z
  constructor
  · intro hw
    rw [hw,mul_neg_one] at he
    exact he
  intro hw
  apply mul_left_cancel₀ (show (‖wave σ n z‖:ℂ) ≠ 0 by
    exact_mod_cast norm_ne_zero_iff.mpr (show wave σ n z ≠ 0 from exp_ne_zero _))
  rw [← he,mul_neg_one]
  exact hw

theorem Branch.grid_eq (h : Branch P Q σ n U)
    (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n) (hi : Slice U a d) :
    positions P n a d = grid Q a d := by
  ext x
  apply and_congr_right
  intro hx
  change (∃ k, (P x).re = level n k) ↔ Q x = -(‖Q x‖:ℂ)
  rw [level_iff hσ hn,h.eq _ (hi _ (Ioc_subset_Icc_self hx))]

theorem Branch.zeros_eq (h : Branch P Q σ n U) {V : Set ℂ} (hs : V ⊆ U) :
    zeros P σ n V a d = complexZeros Q V a d := by
  ext x
  apply and_congr_right
  intro hx
  simp only [equation,h.eq _ (hs hx)]

theorem Branch.normal_eq (h : Branch P Q σ n U) (ho : IsOpen U) (hz : z ∈ U) :
    normal P σ n z =
      deriv (fun t : ℝ => Real.log ‖Q (Tie.step z t)‖) 0 / (Real.pi*n) := by
  have ht : Tendsto (Tie.step z) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (Tie.step z) :=
      (continuous_const (y:=z)).add (continuous_ofReal.mul (continuous_const (y:=I)))
    have hs : Tie.step z 0 = z := by simp [Tie.step]
    simpa only [hs] using hc.tendsto 0
  unfold normal
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ht.eventually (ho.mem_nhds hz)] with t hu
  rw [h.eq _ hu]

#print axioms XXZ.StringsIX.GridIX.analytic_log
#print axioms XXZ.StringsIX.GridIX.exists_branch
#print axioms XXZ.StringsIX.GridIX.wave_re
#print axioms XXZ.StringsIX.GridIX.level_iff
#print axioms XXZ.StringsIX.GridIX.Branch.grid_eq
#print axioms XXZ.StringsIX.GridIX.Branch.zeros_eq
#print axioms XXZ.StringsIX.GridIX.Branch.normal_eq
end XXZ.StringsIX.GridIX
end
