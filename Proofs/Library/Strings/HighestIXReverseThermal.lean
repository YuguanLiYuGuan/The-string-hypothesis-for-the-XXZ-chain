import StringsIX.HighestIXReverseLine

/-! Equality of the two thermal eigenvalues by local uniqueness of
the normalized simple eigenline. No Bethe parametrization is used. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Reversal
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 850000

variable {ι : Type} [DecidableEq ι] {n : ℕ}


variable {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0)

theorem init (z : ℝ) (n : ℕ) :
    Tendsto (thermal hW hw z n).w (𝓝 0) (𝓝 Singlet.amplitude) := by
  obtain ⟨_,h,_⟩ := thermal_spec hW hw z n
  rw [←h]
  exact (analyticAt_pi_iff.mpr (thermal hW hw z n).analytic).continuousAt

theorem same (z : ℝ) (n : ℕ) :
    (thermal hW hw z n).w =ᶠ[𝓝 0] fun b => turned ((thermal hW hw (-z) n).w b) := by
  obtain ⟨hx,_,ha⟩ := thermal_spec hW hw z n
  let d := thermal hW hw (-z) n
  have h₀ := init hW hw (-z) n
  have hn : Tendsto (fun b => norm (d.w b)) (𝓝 0) (𝓝 (norm Singlet.amplitude)) :=
    (continuous_apply _).continuousAt.tendsto.comp h₀
  apply identify hw z _ _ (init hW hw z n)
  · rw [← amp (n:=n)]
    exact cont.tendsto.comp h₀
  · rw [hx] at ha
    exact ha.mono fun _ h => sub_eq_zero.mpr h.eigen
  filter_upwards [thermal_eigen hW hw (-z) n, hn.eventually (eventually_ne_nhds norm_amp)]
    with b hb h
  have he : basic W z n 0 b (turned (d.w b)) =
      d.q 2 0 b • turned (d.w b) :=
    turned_eigen W z b 1 0 _ _ (hb 1 0)
  change basic W z n 0 b (turned (d.w b)) -
    basic W z n 0 b (turned (d.w b)) (Singlet.canonical n) • turned (d.w b) = 0
  rw [he,Pi.smul_apply,normalized h,smul_eq_mul,mul_one,sub_self]

theorem even (z : ℝ) (n : ℕ) :
    ∀ᶠ b in 𝓝 (0:Variables n), ∀ (m : ℕ) (y : ℂ),
      (thermal hW hw z n).q (m+1) y b = (thermal hW hw (-z) n).q (m+1) y b := by
  have ha := (thermal hW hw z n).line
  filter_upwards [same hW hw z n,thermal_eigen hW hw z n,
    thermal_eigen hW hw (-z) n,ha] with b h he hf hn m y
  let a := thermal hW hw z n
  have h₁ := he m y
  have h₂ := turned_eigen W z b m y _ _ (hf m y)
  rw [←h] at h₂
  have hh : a.w b a.x = 1 := hn.normalized
  have eq := congrFun (h₁.symm.trans h₂) a.x
  dsimp [a] at hh eq
  simpa only [Pi.smul_apply,smul_eq_mul,hh,mul_one] using eq

#print axioms init
#print axioms same
#print axioms even
end XXZ.StringsIX.Highest.Reversal
end
