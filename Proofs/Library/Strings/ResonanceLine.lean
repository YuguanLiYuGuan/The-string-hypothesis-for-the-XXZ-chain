import StringsIX.ResonanceSums
import StringsIX.ResonanceShift

/-! Apply the variation of Lemma 5.4 to the fusion sums on a single
branch at a regular observation point. Here z = (κ,w-w₀) and
r(κ)² = h(κ,-κ)/h(κ,0) is the analytic root starting at one. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open XXZ.AnnalsGibbs.Inversion Filter
open scoped Topology
set_option maxHeartbeats 1350000
structure Line (s : ℕ) (ω : ℂ) where
  q : ℂ × ℂ → ℕ → ℂ
  h : ℂ × ℂ → ℕ → ℂ
  r : ℂ → ℂ
  hs : 1 ≤ s
  sign : ω^2=1
  dq : ∀ i ≤ s+1, DifferentiableAt ℂ (fun z => q z i) 0
  dh : ∀ i ≤ s, DifferentiableAt ℂ (fun z => h z i) 0
  hq : ∀ i ≤ s+1, q 0 i ≠ 0
  hh : h 0 0 ≠ 0
  dr : DifferentiableAt ℂ r 0
  r0 : r 0 = 1
  sq : ∀ᶠ t in 𝓝 0, r t * r t = h (t,-t) 0 / h (t,0) 0
  period : ∀ᶠ t in 𝓝 0, q (t,0) s = ω*q (t,t) 0 ∧
    q (t,-t) s = ω*q (t,0) 0 ∧ q (t,-t) (s+1) = ω*q (t,0) 1

namespace Line
variable {s : ℕ} {ω : ℂ} (d : Line s ω)

def f (i j : ℕ) (z : ℂ × ℂ) := F (d.q z) (d.h z) i j
def Q (z : ℂ × ℂ) := d.q z 0
def H (z : ℂ × ℂ) := d.h z 0
def U (t : ℂ) := d.h (t,-t) s / d.h (t,0) 0
def M (t : ℂ) :=
  (minus (d.f 0 (s+1)) t - minus (d.f 1 s) t)/(ω * horizontal d.H t * d.r t)

theorem df (i j : ℕ) (hi : i ≤ s+1) (hj : j ≤ s+1) :
    DifferentiableAt ℂ (d.f i j) 0 := by
  unfold f F
  apply ((d.dq i hi).mul (d.dq j hj)).mul
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn' := (Finset.mem_Ico.mp hn).2
  simp only [div_eq_mul_inv]
  exact (d.dh n (by omega)).mul (((d.dq n (by omega)).mul (d.dq (n+1) (by omega))).inv
    (mul_ne_zero (d.hq n (by omega)) (d.hq (n+1) (by omega))))

theorem dU : DifferentiableAt ℂ d.U 0 :=
  (minus_deriv (d.dh s le_rfl)).differentiableAt.div
    (horizontal_deriv (d.dh 0 (by omega))).differentiableAt d.hh

theorem dM : DifferentiableAt ℂ d.M 0 := by
  have hn : ω ≠ 0 := fun e => by simpa [e] using d.sign
  exact ((minus_deriv (d.df 0 (s+1) (by omega) le_rfl)).differentiableAt.sub
    (minus_deriv (d.df 1 s (by omega) (by omega))).differentiableAt).div
    (((horizontal_deriv (d.dh 0 (by omega))).differentiableAt.const_mul ω).mul d.dr)
    (mul_ne_zero (mul_ne_zero hn d.hh) (by rw [d.r0]; exact one_ne_zero))

theorem M0 : d.M 0 = 1+d.U 0 := by
  have ht := d.period.self_of_nhds
  rw [neg_zero] at ht
  simp only [M,U,d.r0,minus,horizontal,neg_zero,mul_one,f,H]
  exact initial d.hs d.sign d.hh (d.hq 0 (by omega)) (d.hq 1 (by omega)) ht.1 ht.2.2

theorem identity :
    ∀ᶠ t in 𝓝 0,
      horizontal (d.f 0 s) t * d.M t * d.r t =
      horizontal (d.f 0 s) t*d.U t*(minus d.Q / horizontal d.Q) t +
      minus (d.f 0 s) t*(plus d.Q / horizontal d.Q) t +
      (ω/horizontal d.H t)*(minus (d.f 0 s) t*horizontal (d.f 1 s) t -
        horizontal (d.f 0 s) t*minus (d.f 1 s) t) := by
  have hn : ω ≠ 0 := fun e => by simpa [e] using d.sign
  filter_upwards [d.period, d.dr.continuousAt.eventually_ne
    (show d.r 0 ≠ 0 by rw [d.r0]; exact one_ne_zero),
    (horizontal_deriv (d.dh 0 (by omega))).continuousAt.eventually_ne d.hh,
    (horizontal_deriv (d.dq 0 (by omega))).continuousAt.eventually_ne (d.hq 0 (by omega)),
    (horizontal_deriv (d.dq 1 (by omega))).continuousAt.eventually_ne (d.hq 1 (by omega))]
    with t ht hr hh h0 h1
  refine shifted_sums (h:=d.h (t,0)) (k:=d.h (t,-t)) (q:=d.q (t,0)) (v:=d.q (t,-t))
    (M:=d.M t) (r:=d.r t) d.hs d.sign hh h0 h1 ht.2.1 ht.2.2 ht.1 ?_
  change (F _ _ _ _ - F _ _ _ _)/(ω*d.h (t,0) 0*d.r t)*d.r t = _
  change d.h (t,0) 0 ≠ 0 at hh
  field_simp
  linear_combination -(F (d.q (t,-t)) (d.h (t,-t)) 0 (s+1) -
    F (d.q (t,-t)) (d.h (t,-t)) 1 s)*d.sign

theorem expression :
    d.f 0 s 0 * (deriv d.M 0 - ((1+d.U 0)*logSlope d.H/2 + deriv d.U 0) -
      ω*slope (d.f 1 s)/d.H 0) =
      (1-d.U 0)*d.f 0 s 0*logSlope d.Q - slope (d.f 0 s)*(1+ω*d.f 1 s 0/d.H 0) := by
  have ha := d.df 0 s (by omega) (by omega)
  have hc := d.df 1 s (by omega) (by omega)
  have hq : DifferentiableAt ℂ d.Q 0 := d.dq 0 (by omega)
  have hh : DifferentiableAt ℂ d.H 0 := d.dh 0 (by omega)
  have h0 : d.Q 0 ≠ 0 := d.hq 0 (by omega)
  have hV : (minus d.Q / horizontal d.Q) 0 = 1 := by
    simp only [Pi.div_apply,minus,horizontal,neg_zero]
    exact div_self h0
  have hW : (plus d.Q / horizontal d.Q) 0 = 1 := div_self h0
  exact coefficient (ω:=ω) (A:=horizontal (d.f 0 s)) (Am:=minus (d.f 0 s))
    (C:=horizontal (d.f 1 s)) (Cm:=minus (d.f 1 s)) (M:=d.M)
    (r:=d.r) (U:=d.U) (V:=minus d.Q / horizontal d.Q) (W:=plus d.Q / horizontal d.Q)
    (H:=horizontal d.H) (m:=d.U 0) (P:=logSlope d.Q) (J:=logSlope d.H)
    (μ:=deriv d.M 0) (ν:=deriv d.U 0)
    (a:=speed (d.f 0 s)) (c:=speed (d.f 1 s)) (h':=speed d.H)
    (A':=slope (d.f 0 s)) (C':=slope (d.f 1 s))
    (horizontal_deriv ha) (minus_deriv ha)
    (horizontal_deriv hc) (minus_deriv hc)
    (by simp [minus,horizontal]) (by simp [minus,horizontal])
    d.dM.hasDerivAt d.M0 (sqrt_ratio hh d.hh d.dr d.r0 d.sq) d.r0
    d.dU.hasDerivAt rfl (minus_ratio hq h0)
    hV (plus_ratio hq h0) hW (horizontal_deriv hh) d.hh d.identity

#print axioms df
#print axioms dM
#print axioms M0
#print axioms identity
#print axioms expression
end Line
end XXZ.StringsIX.Resonance
end
