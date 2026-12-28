import AnnalsGibbs.ClaudeTBATermE5
import AnnalsGibbs.ClaudeTBAGapC11
import AnnalsGibbs.ClaudeTBAResp

/-!
The check of (5.24) at b = 0 (12_endpoints.tex:241-257).

At b = 0 the state is a product.  `oneSite` is the expectation of the diagonal one-site term ±φ'(w)/(2φ(w)), w = X + iπ, in the
order up, down (l. 253-254), and `oneSite_diff` gives its odd part in z, -½ tanh(z/2) tanh(X/2).  That μ_0(w;0,z) of (5.17) is
this term (l. 250-254) is not proved here.  The right side of (5.24) is computed from the terminal equation of the table: by
`Term.noPairs` the explicit sums for the column without temperature pairs satisfy all identities behind it, and
δ_* log 𝒯_2(0) = -½ tanh(z/2) tanh(X/2).  Hence at every rational angle
  (s/2) ∫ W(x) tanh(s(X-x)/2) dx = -½ tanh(z/2) tanh(X/2),
with the limits ∓½ tanh(z/2) = ∓P_z at ±∞, that is ±1/4 at z = -log 3, and zero at z = 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus
open Raw (phiH)

namespace Term

/-- φ'/φ at w = X + iπ is ½ tanh(X/2). -/
theorem logDeriv_pi (X : ℝ) : logDeriv phiH (X + π * Complex.I) = ((1/2 * Real.tanh (X/2) : ℝ) : ℂ) := by
  have h1 : ((X:ℂ) + π * Complex.I) / 2 = (X/2 : ℝ) + (π/2 : ℝ) * Complex.I := by push_cast; ring
  have h2 : Complex.cosh ((X/2 : ℝ) + (π/2 : ℝ) * Complex.I) = Real.sinh (X/2) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_sinh]
    push_cast; ring
  have h3 : Complex.sinh ((X/2 : ℝ) + (π/2 : ℝ) * Complex.I) = Real.cosh (X/2) * Complex.I := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_cosh]
    push_cast; ring
  have hc : (Real.cosh (X/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have h4 : ((1/2 * Real.tanh (X/2) : ℝ) : ℂ) = 1/2 * ((Real.sinh (X/2) : ℂ) / (Real.cosh (X/2) : ℂ)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    push_cast; ring
  rw [logDeriv_apply, (phiH_deriv _).deriv]
  unfold Raw.phiH
  rw [h1, h2, h3, h4]
  generalize (Real.cosh (X/2) : ℂ) = c at hc ⊢
  generalize (Real.sinh (X/2) : ℂ) = d
  have hI := Complex.I_ne_zero
  field_simp

theorem phiH_pi_ne (X : ℝ) : phiH (X + π * Complex.I) ≠ 0 := fun h => by
  obtain ⟨m, h1, h2⟩ := phiH_zero h
  have h3 : (π:ℝ) = 2 * π * m := by simpa using h2
  have h4 : (2:ℝ) * m = 1 := by
    have := Real.pi_pos
    have h5 : π * (2 * m - 1) = 0 := by linear_combination -h3
    rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
  have h5 : (2:ℤ) * m = 1 := by exact_mod_cast h4
  omega

/-- The logarithmic derivative of 𝒯_2(ε, ζ; 0) = e^{-ζ/2} + e^{ζ/2} φ(w-ε)/φ(w) at ε = 0. -/
theorem logDeriv_two {α X : ℝ} (hX : X ≠ 0) (lam : Fin 0 → ℂ) (ζ : ℝ) :
    logDeriv (fun ε => calT α X (numN α X) 2 lam ζ ε 0) 0 =
      -(qp ζ * ((1/2 * Real.tanh (X/2) : ℝ) : ℂ)) / ((2 * Real.cosh (ζ/2) : ℝ) : ℂ) := by
  have hy : offW α X 0 := offW.of_re (by simpa using hX.symm)
  have e0 : ag α X 2 0 0 = X + π * Complex.I := by unfold ag; push_cast; ring
  have e : (fun ε => calT α X (numN α X) 2 lam ζ ε 0) = fun ε => qm ζ + qp ζ * mulR (X + π * Complex.I) ε := by
    funext ε
    rw [calT_num hy, Sq_two, e0]
  have hn := phiH_pi_ne X
  have d : HasDerivAt (mulR (X + π * Complex.I)) (-logDeriv phiH (X + π * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun ε : ℂ => (X:ℂ) + π * Complex.I - ε) (-1) 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_sub _
    have h2 : HasDerivAt phiH (deriv phiH (X + π * Complex.I)) ((X:ℂ) + π * Complex.I - 0) := by
      rw [sub_zero]; exact (phiH_diff' _).hasDerivAt
    have h3 := (HasDerivAt.comp (h₂ := phiH) (h := fun ε : ℂ => (X:ℂ) + π * Complex.I - ε) 0 h2 h1).div_const
      (phiH (X + π * Complex.I))
    refine h3.congr_deriv ?_
    rw [logDeriv_apply]; ring
  rw [e, logDeriv_apply, ((d.const_mul (qp ζ)).const_add (qm ζ)).deriv, mulR_zero hn, mul_one, qm_add, logDeriv_pi]
  ring

/-- **δ_* log 𝒯_2(0) without temperature pairs is -½ tanh(z/2) tanh(X/2).** -/
theorem dlogT_none {α X : ℝ} (hX : X ≠ 0) (z : ℝ) (lam : Fin 0 → ℂ) :
    dlogT α X z (numN α X) lam = ((-(1/2) * Real.tanh (z/2) * Real.tanh (X/2) : ℝ) : ℂ) := by
  have hc : ((2 * Real.cosh (z/2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hd : qp z - qp (-z) = (2 * Real.sinh (z/2) : ℝ) := by
    unfold qp
    push_cast
    rw [neg_div, Complex.sinh]; ring
  have hm : Real.cosh (-z/2) = Real.cosh (z/2) := by rw [neg_div, Real.cosh_neg]
  unfold dlogT
  rw [logDeriv_two hX, logDeriv_two hX, hm, ← sub_div, div_eq_iff hc]
  have h1 : (Real.tanh (z/2) : ℂ) * ((2 * Real.cosh (z/2) : ℝ) : ℂ) = (2 * Real.sinh (z/2) : ℝ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  push_cast at hd h1 ⊢
  linear_combination (-(1/2 * Complex.tanh (X/2)) : ℂ) * hd + (1/2 * Complex.tanh (X/2)) * h1

end Term

/-! ### (5.24) at b = 0 -/

section Check
variable {α : ℝ} {J : ℕ}
open Term

/-- s α = p with a natural number p. -/
theorem exists_num (hC : Complete α J) : ∃ p : ℕ, (dimD α J : ℝ) * α = p := by
  obtain ⟨-, p, h1, -⟩ := hC.rational
  have hs : (0:ℝ) < dimD α J := by
    have := v_pos α J
    exact_mod_cast (show 0 < dimD α J by unfold dimD; omega)
  have h2 : (dimD α J : ℝ) * α = p := by
    have h3 : (((row α J).u + (row α J).v : ℕ) : ℝ) = dimD α J := rfl
    rw [h3] at h1
    rw [mul_comm]
    exact (eq_div_iff hs.ne').1 h1
  have h3 : (0:ℤ) ≤ p := by
    have : (0:ℝ) < p := h2 ▸ mul_pos hs hC.pos
    exact_mod_cast this.le
  refine ⟨p.toNat, ?_⟩
  rw [h2]
  exact_mod_cast (Int.toNat_of_nonneg h3).symm

/-- The right side of (5.24) at b = 0 and real X ≠ 0. -/
theorem oddP_zero_ne (hC : Complete α J) (z : ℝ) {X : ℝ} (hX : X ≠ 0) :
    oddP α J 0 z X = ((-(1/2) * Real.tanh (z/2) * Real.tanh (X/2) : ℝ) : ℂ) := by
  obtain ⟨p, hp⟩ := exists_num hC
  choose dl dh hs _ _ using fun b => terminal_response hC b z X
  have h := (noPairs α J p z X).taylor hC hp hX (dl := dl) (dh := dh) (Eventually.of_forall hs)
  rw [iteratedDeriv_zero, ← oddP_response hC 0 z X (hs 0)] at h
  rw [← h]
  exact dlogT_none hX z _

theorem tanh_half {w : ℂ} (h : |w.im| < π) : DifferentiableAt ℂ (fun w : ℂ => Complex.tanh (w/2)) w := by
  have hw' : |(1:ℝ) * w.im / 2| < π / 2 := by
    rw [one_mul, abs_div, abs_two]
    linarith
  have h5 : Complex.cosh (w/2) ≠ 0 := by
    have h7 : 0 < Real.cos (1 * w.im / 2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hw')
    have h6 : 0 < ‖Complex.cosh (((1:ℝ):ℂ) * (w - (0:ℝ)) / 2)‖ := h7.trans_le (cosh_ge hw' 0)
    rw [Complex.ofReal_one, one_mul, Complex.ofReal_zero, sub_zero] at h6
    exact norm_pos_iff.1 h6
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.sinh (w/2)) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.cosh (w/2)) w := by fun_prop
  have h3 := h1.div h2 h5
  have e : (fun w : ℂ => Complex.tanh (w/2)) = fun w => Complex.sinh (w/2) / Complex.cosh (w/2) :=
    funext fun w => Complex.tanh_eq_sinh_div_cosh _
  rw [e]
  exact h3

theorem strip_conn (a : ℝ) : IsPreconnected {w : ℂ | |w.im| < a} := by
  have h1 : {w : ℂ | |w.im| < a} = Complex.imLm ⁻¹' Ioo (-a) a := by
    ext w; exact (abs_lt : |w.im| < a ↔ -a < w.im ∧ w.im < a)
  have h2 : Convex ℝ (Complex.imLm ⁻¹' Ioo (-a) a) := (convex_Ioo (-a) a).linear_preimage Complex.imLm
  rw [h1]
  exact h2.isPreconnected

/-- Two functions holomorphic on a strip |Im w| < a that agree at the real X ≠ 0 agree on the strip. -/
theorem eq_of_real {a : ℝ} (ha : 0 < a) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {w | |w.im| < a})
    (hg : DifferentiableOn ℂ g {w | |w.im| < a}) (h : ∀ X : ℝ, X ≠ 0 → f X = g X) {w : ℂ} (hw : |w.im| < a) : f w = g w := by
  have hS : IsOpen {w : ℂ | |w.im| < a} := isOpen_lt (by fun_prop) continuous_const
  have h0 : (1:ℂ) ∈ {w : ℂ | |w.im| < a} := by
    change |(1:ℂ).im| < a
    rwa [Complex.one_im, abs_zero]
  refine (hf.analyticOnNhd hS).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hS) (strip_conn a) h0 ?_ hw
  have h3 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx h4
    exact hx (Complex.ofReal_eq_one.1 h4)
  have h4 : ∀ᶠ x : ℝ in 𝓝[≠] 1, f x = g x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (one_ne_zero (α := ℝ)))] with x hx
    exact h x hx
  exact h3.frequently h4.frequently

/-- **(5.24) at b = 0** (12_endpoints.tex:241-255): at every rational angle 0 < α ≤ 1/2, for every real z and |Im w̃| < π/s, the
right side of (5.24) is -½ tanh(z/2) tanh(w̃/2). -/
theorem oddP_zero (hC : Complete α J) (z : ℝ) {w : ℂ} (hw : |w.im| < π / per α J) :
    oddP α J 0 z w = -(1/2) * (Real.tanh (z/2) : ℂ) * Complex.tanh (w/2) := by
  have hper : 1 ≤ per α J := by
    have h1 : (1:ℝ) ≤ (row α J).v := by exact_mod_cast v_pos α J
    unfold per
    have : (0:ℝ) ≤ (row α J).u := Nat.cast_nonneg _
    linarith
  have h2 : DifferentiableOn ℂ (fun w : ℂ => -(1/2) * (Real.tanh (z/2) : ℂ) * Complex.tanh (w/2)) {w | |w.im| < π / per α J} :=
    fun w hw => ((tanh_half (lt_of_lt_of_le hw (div_le_self Real.pi_pos.le hper))).const_mul _).differentiableWithinAt
  refine eq_of_real (div_pos Real.pi_pos (per_pos α J)) (oddP_holo hC.isLen 0 z) h2 (fun X hX => ?_) hw
  rw [oddP_zero_ne hC z hX]
  push_cast
  ring

/-- The limits at +∞ and -∞ at b = 0 are -½ tanh(z/2) and ½ tanh(z/2), that is ∓P_z(0,z) (12_endpoints.tex:246-249). -/
theorem oddP_zero_lim (hC : Complete α J) (z : ℝ) :
    Tendsto (fun X : ℝ => oddP α J 0 z X) atTop (𝓝 ((-(1/2 * Real.tanh (z/2)) : ℝ) : ℂ)) ∧
      Tendsto (fun X : ℝ => oddP α J 0 z X) atBot (𝓝 ((1/2 * Real.tanh (z/2) : ℝ) : ℂ)) := by
  refine oddP_lim hC.isLen 0 ?_
  have h1 : (fun z => Pr α 0 z) = fun z => Real.log (2 * Real.cosh (z/2)) := funext fun z => Pr_zero hC.pos hC.le_half z
  rw [h1]
  have h2 : HasDerivAt (fun z : ℝ => 2 * Real.cosh (z/2)) (2 * (Real.sinh (z/2) * (1/2))) z :=
    (((hasDerivAt_id z).div_const 2).cosh).const_mul 2
  refine (h2.log (by positivity)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- "At z = -log 3 the right and left limits are 1/4 and -1/4, respectively.  At z = 0 both vanish" (12_endpoints.tex:256-257). -/
theorem oddP_zero_values (hC : Complete α J) :
    (Tendsto (fun X : ℝ => oddP α J 0 (-Real.log 3) X) atTop (𝓝 (1/4)) ∧
      Tendsto (fun X : ℝ => oddP α J 0 (-Real.log 3) X) atBot (𝓝 (-(1/4)))) ∧
    Tendsto (fun X : ℝ => oddP α J 0 0 X) atTop (𝓝 0) ∧ Tendsto (fun X : ℝ => oddP α J 0 0 X) atBot (𝓝 0) := by
  have ht : Real.tanh (-Real.log 3 / 2) = -(1/2) := by
    rw [neg_div, Real.tanh_neg, tanh_exp, Real.exp_log (by norm_num)]
    norm_num
  have h1 := oddP_zero_lim hC (-Real.log 3)
  have h2 := oddP_zero_lim hC 0
  rw [ht] at h1
  rw [zero_div, Real.tanh_zero, mul_zero, neg_zero, Complex.ofReal_zero] at h2
  refine ⟨⟨?_, ?_⟩, h2⟩
  · convert h1.1 using 2; push_cast; norm_num
  · convert h1.2 using 2; push_cast; norm_num

/-- The expectation of the one-site return with the entries ±φ'(w)/(2φ(w)), w = X + iπ, in the order up, down, in the product
state with the weights e^{-z/2}, e^{z/2}; z is conjugate to the number of down spins. -/
def oneSite (z X : ℝ) : ℂ :=
  (Real.exp (-(z/2)) * (logDeriv phiH (X + π * Complex.I) / 2) +
    Real.exp (z/2) * (-(logDeriv phiH (X + π * Complex.I) / 2))) / (Real.exp (-(z/2)) + Real.exp (z/2))

/-- **The check at b = 0** (12_endpoints.tex:254-255), with `oneSite z X` in place of μ_0(X+iπ; 0,z) and `oneSite (-z) X` in
place of μ_s(X+iπ; 0,z) by spin reversal: the difference is -½ tanh(z/2) tanh(X/2) and equals the right side of (5.24) for every
real X. -/
theorem oneSite_diff (hC : Complete α J) (z X : ℝ) :
    oneSite z X - oneSite (-z) X = ((-(1/2) * Real.tanh (z/2) * Real.tanh (X/2) : ℝ) : ℂ) ∧
      oneSite z X - oneSite (-z) X = oddP α J 0 z X := by
  have h1 : oneSite z X - oneSite (-z) X = ((-(1/2) * Real.tanh (z/2) * Real.tanh (X/2) : ℝ) : ℂ) := by
    have hp : (0:ℝ) < Real.exp (-(z/2)) + Real.exp (z/2) := by positivity
    have e : ∀ L : ℝ, (Real.exp (-(z/2)) * (L / 2) + Real.exp (z/2) * (-(L / 2))) / (Real.exp (-(z/2)) + Real.exp (z/2)) -
        (Real.exp (z/2) * (L / 2) + Real.exp (-(z/2)) * (-(L / 2))) / (Real.exp (z/2) + Real.exp (-(z/2))) =
          -Real.tanh (z/2) * L := by
      intro L
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, add_comm (Real.exp (z/2)) (Real.exp (-(z/2)))]
      field_simp
      ring
    unfold oneSite
    rw [logDeriv_pi, neg_div, neg_neg]
    have h2 := congrArg (fun t : ℝ => (t:ℂ)) (e (1/2 * Real.tanh (X/2)))
    push_cast at h2 ⊢
    rw [h2]; ring
  refine ⟨h1, h1.trans ?_⟩
  have h2 : |((X:ℝ):ℂ).im| < π / per α J := by
    rw [Complex.ofReal_im, abs_zero]; exact div_pos Real.pi_pos (per_pos α J)
  rw [oddP_zero hC z h2]
  push_cast
  ring

end Check

#print axioms Term.dlogT_none
#print axioms oddP_zero
#print axioms oddP_zero_lim
#print axioms oddP_zero_values
#print axioms oneSite_diff
end XXZ.AnnalsGibbs.TBA.Plane
end
