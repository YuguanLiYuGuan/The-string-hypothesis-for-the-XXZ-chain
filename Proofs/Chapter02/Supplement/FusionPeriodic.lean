import AFGTrace

/-! Proposition 2.6, twisted periodic chain. The spectral start is any
integer and the prefactor of the weighted trace is κ^(-i-m). -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Inversion.Reorder Bridge.AxPass
open Step61.Site.Fusion.Spin.Pass (Bits)
open Finset
variable {t a b : ℝ} {M L : ℕ} {q : Fin (M+1) → ℂ} {τ s c v : ℂ → ℂ}
  {e : Lim.Ends} {x : State L} {z : ℂ}

open Inversion.Reorder.Fusion
open Bridge (twist_ne)

theorem at_two (t : ℝ) (i : ℤ) :
    ∀ᶠ w in 𝓝[≠] (2:ℂ), (u (t*Complex.I) i w).re ≠ 0 ∧
      Real.sin (u (t*Complex.I) i w).re ≠ 0 ∧
      Real.sin (2*(u (t*Complex.I) i w / Complex.I).im) ≠ 0 := by
  have hu : Continuous (fun w => u (t*Complex.I) i w) := by unfold u; fun_prop
  have hv : (u (t*Complex.I) i 2).re = 1 := by
    rw [u,div_self two_ne_zero]
    simp [←mul_assoc]
  have hg : (u (t*Complex.I) i 2 / Complex.I).im = -1 := by
    rw [div_eq_mul_inv,Complex.inv_I,mul_neg,Complex.neg_im,Complex.mul_I_im,hv]
  have h₁ : Real.sin 1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have h₂ : Real.sin (-2) ≠ 0 := by
    rw [Real.sin_neg]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by norm_num)
      (by linarith [Real.pi_gt_three])).ne'
  have hc : Continuous (fun w => Real.sin (2*(u (t*Complex.I) i w / Complex.I).im)) := by fun_prop
  have hr : Continuous (fun w => (u (t*Complex.I) i w).re) := Complex.continuous_re.comp hu
  have hs : Continuous (fun w => Real.sin (u (t*Complex.I) i w).re) := Real.continuous_sin.comp hr
  apply Eventually.filter_mono nhdsWithin_le_nhds
  exact (hr.continuousAt.eventually_ne (hv.trans_ne one_ne_zero)).and
    ((hs.continuousAt.eventually_ne ((congrArg Real.sin hv).trans_ne h₁)).and
    (hc.continuousAt.eventually_ne (show Real.sin (2*(u (t*Complex.I) i 2 / Complex.I).im) ≠ 0
      by rw [hg]; simpa using h₂)))

theorem trace_sin (m : ℕ) (b : ℝ) (L : ℕ) (η v : ℂ) :
    traceF Complex.sin m η b L v = Twisted.Trig.T L m η v b := by
  unfold traceF Twisted.Trig.T Twisted.Trig.row rowF
  rw [chain_one]
  rfl

private theorem periodic (h : Weight s c)
    (sol : Bax.Solves (.per (Q.twist b) (twist_ne b)) s c (t*Complex.I) L τ q)
    (i : ℤ) (m : ℕ) (η : ℂ)
    (hx : ∀ᶠ w in 𝓝[≠] (2:ℂ), op ((Q.twist b ^ m)⁻¹ •
      traceF s m η b L (u (t*Complex.I) i w)) x =
      Inv.fusedT (.per (Q.twist b) (twist_ne b)) s c t L τ 0 (m+1) (2*u (t*Complex.I) i w) • x)
    (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op ((Q.twist b)^(-i-(m:ℤ)) • traceF s m η b L (u (t*Complex.I) i w)) x =
      F (.per (Q.twist b) (twist_ne b)) s c (t*Complex.I) L
        (Bax.poly s c q (.per (Q.twist b) (twist_ne b))) i (i+↑(m+1)) w • x := by
  have hv : Differentiable ℂ (u (t*Complex.I) i) := by unfold u; fun_prop
  have ha := (entries_trace h.ds hv m L η b).scale
    (show Meromorphic (fun _ : ℂ => (Q.twist b ^ m)⁻¹) from fun _ => MeromorphicAt.const _ _)
  filter_upwards [h.action sol i m ha hx z] with w hw
  rw [factor_periodic,smul_smul] at hw
  rw [sub_eq_add_neg,zpow_add₀ (twist_ne b),zpow_neg _ (m:ℤ),zpow_natCast]
  exact hw

theorem periodic_hyperbolic (hx : Twisted.Eigen t b x τ)
    (sol : Bax.Solves (.per (Q.twist b) (twist_ne b)) Complex.sinh Complex.cosh ((t:ℝ)*Complex.I) L τ q)
    (i : ℤ) (m : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op ((Q.twist b)^(-i-(m:ℤ)) •
      traceF Complex.sinh m (Twisted.grid t).η b L (u ((t:ℝ)*Complex.I) i w)) x =
      F (.per (Q.twist b) (twist_ne b)) Complex.sinh Complex.cosh ((t:ℝ)*Complex.I) L
        (Bax.poly Complex.sinh Complex.cosh q (.per (Q.twist b) (twist_ne b))) i (i+↑(m+1)) w • x := by
  refine periodic sinh_weight sol i m (Twisted.grid t).η ?_ z
  filter_upwards [at_two t i] with w hw
  have he := Twisted.fused_eigen hw.1 hx 0 m
  rw [Twisted.fused,Inversion.Reorder.Fusion.Ends.u_zero,Nat.zero_add,
    Bridge.spec_per] at he
  rw [traceF_sinh]
  simpa only [Nat.zero_add] using he

theorem periodic_sine (hx : Twisted.Trig.Eigen t b x τ)
    (sol : Bax.Solves (.per (Q.twist b) (twist_ne b)) Complex.sin Complex.cos ((t:ℝ)*Complex.I) L τ q)
    (i : ℤ) (m : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op ((Q.twist b)^(-i-(m:ℤ)) •
      traceF Complex.sin m (Twisted.grid t).η b L (u ((t:ℝ)*Complex.I) i w)) x =
      F (.per (Q.twist b) (twist_ne b)) Complex.sin Complex.cos ((t:ℝ)*Complex.I) L
        (Bax.poly Complex.sin Complex.cos q (.per (Q.twist b) (twist_ne b))) i (i+↑(m+1)) w • x := by
  refine periodic sin_weight sol i m (Twisted.grid t).η ?_ z
  filter_upwards [at_two t i] with w hw
  have he := Twisted.Trig.fused_eigen hw.2.1 hx 0 m
  rw [Twisted.Trig.fused,Inversion.Reorder.Fusion.Ends.u_zero,Nat.zero_add,
    Bridge.spec_per_sin] at he
  rw [trace_sin]
  simpa only [Nat.zero_add] using he

theorem periodic_rational (hx : Twisted.Linear.Eigen b x τ)
    (sol : Bax.Solves (.per (Q.twist b) (twist_ne b)) id (fun _ => 1) ((1:ℝ)*Complex.I) L τ q)
    (i : ℤ) (m : ℕ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, op ((Q.twist b)^(-i-(m:ℤ)) •
      traceF id m Complex.I b L (u ((1:ℝ)*Complex.I) i w)) x =
      F (.per (Q.twist b) (twist_ne b)) id (fun _ => 1) ((1:ℝ)*Complex.I) L
        (Bax.poly id (fun _ => 1) q (.per (Q.twist b) (twist_ne b))) i (i+↑(m+1)) w • x := by
  refine periodic rational_weight sol i m Complex.I ?_ z
  filter_upwards [at_two 1 i] with w hw
  have he := Twisted.Linear.fused_eigen hw.1 hx 0 m
  rw [Twisted.Linear.fused,Inversion.Reorder.Fusion.Ends.u_zero,Nat.zero_add,
    Bridge.spec_per_id] at he
  rw [traceF_rat]
  simpa only [Nat.zero_add] using he

#print axioms periodic_hyperbolic
#print axioms periodic_sine
#print axioms periodic_rational
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
