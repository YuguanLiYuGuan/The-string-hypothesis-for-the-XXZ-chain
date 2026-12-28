import XXZ.PhaseThreeOrbitMotion

/-! Step 61, §3, (7) and (8). At each fixed general point the *entire*
sequence suffices. No assumption about analytic dependence along a branch. -/
noncomputable section
open Polynomial Complex Finset Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion

variable {m d : ℕ} {q r F : ℕ → ℂ[X]} {Q R A B P : ℂ[X]} {a η v : ℂ} {e b : ℕ → ℂ}

def Scaled (m : ℕ) (η a : ℂ) (F Q R : ℂ[X]) :=
  ∀ v, δ m η * (s (v+η/2) - s (v-η/2)) *
    (F.eval (s v) - a * Q.eval (s (v+η/2)) * Q.eval (s (v-η/2))) =
      (1+s v)*(R.eval (s (v+η/2))*Q.eval (s (v-η/2)) -
        R.eval (s (v-η/2))*Q.eval (s (v+η/2)))

def test (η a : ℂ) (F Q : ℂ[X]) (v : ℂ) :=
  (s (v+η/2) - s (v-η/2)) *
    (F.eval (s v)/(Q.eval (s (v+η/2))*Q.eval (s (v-η/2))) - a) / (1+s v)

def Safe (Q : ℂ[X]) (η v : ℂ) :=
  1 + s v ≠ 0 ∧ Q.eval (s (v+η/2)) ≠ 0 ∧ Q.eval (s (v-η/2)) ≠ 0

theorem Scaled.ratio (h : Scaled m η a P Q R) (hn : δ m η ≠ 0) (hs : Safe Q η v) :
    (R.eval (s (v+η/2))/Q.eval (s (v+η/2))-R.eval (s (v-η/2))/Q.eval (s (v-η/2))) /
       δ m η = test η a P Q v := by
  obtain ⟨h₀,h₁,h₂⟩ := hs
  unfold test
  have hs := h v
  generalize s (v+η/2) = x, s (v-η/2) = y at h₁ h₂ hs ⊢
  field_simp
  linear_combination - hs

structure Along (m : ℕ) (η a : ℂ) (P Q R : ℂ[X])
    (e b : ℕ → ℂ) (F q r : ℕ → ℂ[X]) : Prop where
  param : Tendsto e atTop (𝓝 η)
  regular : ∀ᶠ i in atTop, δ m (e i) ≠ 0
  scalar : Tendsto b atTop (𝓝 a)
  source : Converges F P
  den : Converges q Q
  num : Converges r R
  eqn : ∀ᶠ i in atTop, Scaled m (e i) (b i) (F i) (q i) (r i)

variable (h : Along m η a P Q R e b F q r)
include h

theorem Along.ratio_limit {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 v)) (hs : Safe Q η v) :
    Tendsto (fun i => ((r i).eval (s (w i+e i/2))/(q i).eval (s (w i+e i/2))-
      (r i).eval (s (w i-e i/2))/(q i).eval (s (w i-e i/2))) / δ m (e i))
      atTop (𝓝 (test η a P Q v)) := by
  have hc : Continuous s := by unfold s; fun_prop
  have ha := h.param.div_const 2
  have hv := hc.continuousAt.tendsto.comp hw
  have hp := hc.continuousAt.tendsto.comp (hw.add ha)
  have hm := hc.continuousAt.tendsto.comp (hw.sub ha)
  have hx := h.den.value hp
  have hy := h.den.value hm
  have hz := hv.const_add 1
  have hl := ((hp.sub hm).mul (((h.source.value hv).div (hx.mul hy)
    (mul_ne_zero hs.2.1 hs.2.2)).sub h.scalar)).div hz hs.1
  apply hl.congr'
  filter_upwards [h.regular,h.eqn,hx.eventually_ne hs.2.1,hy.eventually_ne hs.2.2,
    hz.eventually_ne hs.1] with i hi he hj hk ho
  exact (he.ratio hi (v := w i) ⟨ho,hj,hk⟩).symm

theorem Along.trace (hp : (m:ℂ)*η=(d:ℂ)*π*I)
    (hs : ∀ j : Fin m, Safe Q η (v+(j.val:ℂ)*η)) (hm : 0 < m) :
    ∑ j : Fin m, test η a P Q (v+(j.val:ℂ)*η) =
    (wronskian Q R).eval (s (v-η/2)) / Q.eval (s (v-η/2))^2 * stepSize m v η := by
  have hv := (hs ⟨0,hm⟩).2.2
  simp only [Nat.cast_zero,zero_mul,add_zero] at hv
  apply tendsto_nhds_unique _ (motion hp h.param h.regular h.den h.num hv)
  exact tendsto_finsetSum _ fun j _ => h.ratio_limit ((h.param.const_mul (j.val:ℂ)).const_add v) (hs j)

theorem Along.equal_shifts (hp : (m:ℂ)*η=(d:ℂ)*π*I) (hn : sinh η ≠ 0) :
    EqualShifts R Q η := by
  intro u
  have hp' : Tendsto (fun i => s (u+e i/2)) atTop (𝓝 (s (u+η/2))) :=
    (show Continuous (fun t : ℂ => s (u+t/2)) by unfold s; fun_prop).continuousAt.tendsto.comp h.param
  have hm' : Tendsto (fun i => s (u-e i/2)) atTop (𝓝 (s (u-η/2))) :=
    (show Continuous (fun t : ℂ => s (u-t/2)) by unfold s; fun_prop).continuousAt.tendsto.comp h.param
  have hδ : Tendsto (fun i => δ m (e i)) atTop (𝓝 0) := by
    rw [←δ_zero hp]
    exact (show ContinuousAt (δ m) η by unfold δ; fun_prop).tendsto.comp h.param
  have hl := (hδ.mul (hp'.sub hm')).mul
    ((h.source.value (tendsto_const_nhds (x := s u))).sub
      ((h.scalar.mul (h.den.value hp')).mul (h.den.value hm')))
  have hr := (((h.num.value hp').mul (h.den.value hm')).sub
    ((h.num.value hm').mul (h.den.value hp'))).const_mul (1+s u)
  have he := tendsto_nhds_unique (hl.congr' (h.eqn.mono fun _ hi => hi u)) hr
  rw [zero_mul,zero_mul] at he
  rcases mul_eq_zero.mp he.symm with h0|h0
  · rw [cosh_shift] at h0
    have ht : cosh u = 0 := by simpa using h0
    have ht' := sub_eq_zero.mp (show s (u+η/2) - s (u-η/2) = 0 by rw [two_shifts,ht];ring)
    rw [ht']
  exact sub_eq_zero.mp h0

end XXZ.Step61.Orbit

