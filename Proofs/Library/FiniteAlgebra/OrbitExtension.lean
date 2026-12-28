import XXZ.PhaseThreeOrbitAverage
/-! Extend (10) across zeros of the removed factor by continuity on the
domain of the reduced denominator. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion
variable {m d r D : ℕ} {P Q T R V B : ℂ[X]} {a v : ℂ}

theorem avg_term (Z P R : ℂ[X]) (w η v : ℂ) (hr : Safe R η (v+w))
    (hh : (derivative Z).eval (s (v+w)) ≠ 0) :
    ContinuousAt (fun y => P.eval (s (y+w)) /
      (R.eval (s (y+w+η/2))*R.eval (s (y+w-η/2))) /
      ((1+s (y+w))*(derivative Z).eval (s (y+w)))) v := by
  have hc : Continuous s := by unfold s; fun_prop
  have hx := (continuous_id'.add (continuous_const (y := w))).tendsto v
  have hz := hc.continuousAt.tendsto.comp hx
  have hp := hc.continuousAt.tendsto.comp (hx.add_const (η/2))
  have hm := hc.continuousAt.tendsto.comp (hx.sub_const (η/2))
  have a := P.continuousAt.tendsto.comp hz
  have b := (R.continuousAt.tendsto.comp hp).mul (R.continuousAt.tendsto.comp hm)
  have c := (hz.const_add 1).mul ((derivative Z).continuousAt.tendsto.comp hz)
  exact (a.div b (mul_ne_zero hr.2.1 hr.2.2)).div c (mul_ne_zero hr.1 hh)

theorem avg_continuous (hm : 0 < m) (hd : d.Coprime m)
    (hv : 0 < v.re) (hr : ∀ j : Fin m, Safe R (angle d m) (v+(j.val:ℂ)*angle d m)) :
    ContinuousAt (fun w => avg m (angle d m) w P R) v := by
  have hj := orbit_nodes (angle_re d m) (angle_regular hm hd) hv
  have he (j : Fin m) := derivative_ne hm hj
    (fun l => orbitZ_shift (angle_eq hm d) v l.val) j
  let f (i : Fin m) (w : ℂ) :=
    let u := w+(i.val:ℂ)*angle d m
    P.eval (s u) / (R.eval (s (u+angle d m/2))*R.eval (s (u-angle d m/2))) /
      ((1+s u)*(derivative (orbitZ m)).eval (s u))
  have hc (i : Fin m) : ContinuousAt (f i) v :=
    avg_term (orbitZ m) P R _ _ _ (hr i) (he i)
  have ht : Tendsto (fun w => ∑ i : Fin m, f i w) (𝓝 v) (𝓝 (∑ i : Fin m, f i v)) :=
    tendsto_finsetSum _ (fun i _ => (hc i).tendsto)
  exact ht

theorem AtAngle.trace (h : AtAngle D m d r a P Q T) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hQ : Q = R * B.comp (orbitLambda m d))
    (hT : T = R * V.comp (orbitLambda m d)) :
    TraceAt m d P R (rhs d a B V) := by
  intro v hv hz hr
  have hc := avg_continuous (P := P) (by omega : 0 < m) hd hv hr
  have h₁ : ContinuousAt (fun w => (orbitZ m).eval (s w)) v := by unfold s;fun_prop
  have h₂ : ContinuousAt (fun w => (rhs d a B V).eval ((orbitEll m d).eval (s w))) v := by
    unfold s;fun_prop
  have h₃ : ContinuousAt (fun w => ((orbitZ m).eval (s w)-(orbitZ m).eval (-1)) *
      avg m (angle d m) w P R) v := (h₁.sub_const ((orbitZ m).eval (-1))).mul hc
  by_contra hne
  have h4 := (h₃.ne_iff_eventually_ne h₂).mp hne
  have h5 : ∀ᶠ w in 𝓝 v, 0 < w.re := continuous_re.continuousAt.eventually (lt_mem_nhds hv)
  have hs := mem_closure_iff_frequently.mp (safe_dense (angle d m) m h.monic.ne_zero v)
  obtain ⟨w,hw,hw1,hw2,hw3⟩ := (hs.and_eventually (h5.and ((h₁.eventually_ne hz).and h4))).exists
  exact hw3 (h.trace_node hm hd hQ hT hw1 hw2 hw)

end XXZ.Step61.Orbit

