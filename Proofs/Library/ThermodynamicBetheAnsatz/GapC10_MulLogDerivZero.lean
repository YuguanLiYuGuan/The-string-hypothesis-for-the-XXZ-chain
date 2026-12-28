import AnnalsGibbs.ClaudeTBAImp
import AnnalsGibbs.ClaudeTBAAxSrc

/-!
The residues at b = 0 in the proof of Lemma 6.4 (13c_distinct.tex:193-203).

With F_ij = χ_{j-i}(z) at b = 0 the derivative of (6.9) in b gives, for every d ≥ 1,
  Res_{δ=0} ∂_b log F_{0d} = (Res_{δ=0} f_+) (χ_{d+1} - χ_{d-1})/(χ_2 χ_d),   f_± = f(δ ± η),
and Res f_+ = -[1], Res f_- = [1].  The ratio (χ_{d+1} - χ_{d-1})/(χ_2 χ_d) is 1/d at z = 0 and tanh(|z|/2) coth(d|z|/2)
otherwise.  It decreases strictly in d, so the residues of ∂_b log F_{0d} and ∂_b log F_{0v} differ for v < d.

The statements on F_ij are for the infinite table at an irrational easy-plane angle, φ(w) = sinh(w/2), and assume `Impurity α z Z`
(Lemma 6.3, (6.7) at b = 0, (6.9), (6.10)).  The derivative of (6.9) in b is proved from it (`Impurity.three_deriv`).  For Δ ≥ 1
Lemma 6.4 is proved without residues.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Imp
open Raw (phiH)
open Plane

/-! ### The ratio of characters -/

/-- (χ_{d+1} - χ_{d-1})/(χ_2 χ_d). -/
def resQ (z : ℝ) (d : ℕ) : ℝ := (chi z (d+1) - chi z (d-1)) / (chi z 2 * chi z d)

/-- χ_{d+1} - χ_{d-1} = 2 cosh(dz/2). -/
theorem chi_diff (z : ℝ) {d : ℕ} (hd : 1 ≤ d) : chi z (d+1) - chi z (d-1) = 2 * Real.cosh (d * z / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold chi
  split_ifs with hz
  · rw [hz]; push_cast; rw [mul_zero, zero_div, Real.cosh_zero]; ring
  · have hs := sinh_half_ne hz
    have e1 : ((n + 1 + 1 : ℕ) : ℝ) * z / 2 = ((n + 1 : ℕ) : ℝ) * z / 2 + z / 2 := by push_cast; ring
    have e2 : (n : ℝ) * z / 2 = ((n + 1 : ℕ) : ℝ) * z / 2 - z / 2 := by push_cast; ring
    rw [e1, e2, Real.sinh_add, Real.sinh_sub]
    field_simp
    ring

/-- The ratio is 1/d at z = 0. -/
theorem resQ_zero {d : ℕ} (hd : 1 ≤ d) : resQ 0 d = 1 / d := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  unfold resQ
  rw [chi_diff 0 hd, Model.chi_two, chi_zero_field, mul_zero, zero_div, Real.cosh_zero]
  field_simp

/-- The ratio is tanh(|z|/2) coth(d|z|/2) for z ≠ 0. -/
theorem resQ_ne {z : ℝ} (hz : z ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    resQ z d = Real.tanh (|z|/2) * (Real.cosh (d * |z| / 2) / Real.sinh (d * |z| / 2)) := by
  have h0 : 0 < |z| := abs_pos.2 hz
  have h1 : (0:ℝ) < d := by exact_mod_cast hd
  have e : resQ z d = resQ |z| d := by unfold resQ; rw [chi_abs, chi_abs, chi_abs, chi_abs]
  have s1 : 0 < Real.sinh (|z|/2) := Real.sinh_pos_iff.2 (by positivity)
  have s2 : 0 < Real.sinh (d * |z| / 2) := Real.sinh_pos_iff.2 (by positivity)
  have c1 := Real.cosh_pos (|z|/2)
  rw [e]
  unfold resQ
  rw [chi_diff _ hd, Model.chi_two, Real.tanh_eq_sinh_div_cosh]
  unfold chi
  rw [ite_eq_right h0.ne']
  field_simp

/-- For d = 1 the ratio is one because χ_0 = 0. -/
theorem resQ_one (z : ℝ) : resQ z 1 = 1 := by
  unfold resQ
  rw [Nat.sub_self, chi_zero, chi_one, sub_zero, mul_one]
  exact div_self (chi_pos z (by norm_num)).ne'

theorem resQ_pos (z : ℝ) {d : ℕ} (hd : 1 ≤ d) : 0 < resQ z d := by
  unfold resQ
  rw [chi_diff z hd]
  exact div_pos (by positivity) (mul_pos (chi_pos z (by norm_num)) (chi_pos z hd))

/-- "Both decrease strictly in d." -/
theorem resQ_lt (z : ℝ) {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) : resQ z d < resQ z v := by
  have c1 := chi_cross z hd.le
  have c2 := chi_cross' z hv hd.le
  have p0 := chi_pos z (show 1 ≤ d - v by omega)
  have p1 := chi_pos z hv
  have p2 := chi_pos z (show 1 ≤ d by omega)
  have p3 := chi_pos z (show 1 ≤ 2 by norm_num)
  unfold resQ
  rw [div_lt_div_iff₀ (mul_pos p3 p2) (mul_pos p3 p1)]
  have h : (chi z (d+1) - chi z (d-1)) * chi z v < (chi z (v+1) - chi z (v-1)) * chi z d := by linarith
  calc _ = chi z 2 * ((chi z (d+1) - chi z (d-1)) * chi z v) := by ring
    _ < chi z 2 * ((chi z (v+1) - chi z (v-1)) * chi z d) := mul_lt_mul_of_pos_left h p3
    _ = _ := by ring

/-- The ratio is strictly decreasing on d ≥ 1. -/
theorem resQ_strictAnti (z : ℝ) : StrictAntiOn (resQ z) (Ici 1) := fun _ hv _ _ hd => resQ_lt z hv hd

/-! ### The residues of f_± -/

variable {α z : ℝ} {Z : ℕ → ℝ → ℂ → ℂ}

theorem mul_logDeriv_zero : Tendsto (fun δ => δ * logDeriv phiH δ) (𝓝[≠] 0) (𝓝 1) := by
  have h0 : phiH 0 = 0 := by unfold Raw.phiH; simp
  have h := (differentiable_phiH.analyticAt 0).tendsto_mul_logDeriv_simple_zero h0 (deriv_phiH_ne h0)
  simpa using h

theorem mul_cont {f : ℂ → ℂ} (h : ContinuousAt f 0) : Tendsto (fun δ => δ * f δ) (𝓝[≠] 0) (𝓝 0) := by
  have h3 : ContinuousAt (fun δ => δ * f δ) 0 := continuousAt_id.mul h
  have h4 := h3.tendsto
  simp only [zero_mul] at h4
  exact h4.mono_left nhdsWithin_le_nhds

theorem shift_cont {a : ℂ} (ha : phiH a ≠ 0) : ContinuousAt (fun δ => logDeriv phiH (δ + a)) 0 := by
  have h4 : ContinuousAt (logDeriv phiH) (0 + a) := by rw [zero_add]; exact (diff_logDeriv ha).continuousAt
  exact ContinuousAt.comp (f := fun δ => δ + a) h4 (by fun_prop)

/-- Res_{δ=0} f(δ + η) = -[1], [1] = sinh η. -/
theorem res_plus (hi : Irrational α) :
    Tendsto (fun δ => δ * fI α (δ + eta α)) (𝓝[≠] 0) (𝓝 (-Complex.sinh (eta α))) := by
  have a1 : phiH (2 * eta α) ≠ 0 := by simpa using phiH_ne hi 0 0 (n := 2) (by norm_num)
  have h := ((mul_cont (shift_cont a1)).sub mul_logDeriv_zero).const_mul (Complex.sinh (eta α))
  rw [show Complex.sinh (eta α) * (0 - 1) = -Complex.sinh (eta α) by ring] at h
  refine h.congr fun δ => ?_
  unfold fI
  rw [show δ + eta α + eta α = δ + 2 * eta α by ring, add_sub_cancel_right]
  ring

/-- Res_{δ=0} f(δ - η) = [1]. -/
theorem res_minus (hi : Irrational α) :
    Tendsto (fun δ => δ * fI α (δ - eta α)) (𝓝[≠] 0) (𝓝 (Complex.sinh (eta α))) := by
  have a1 : phiH (2 * eta α) ≠ 0 := by simpa using phiH_ne hi 0 0 (n := 2) (by norm_num)
  have a2 : phiH (-(2 * eta α)) ≠ 0 := by rw [phiH_neg]; exact neg_ne_zero.2 a1
  have h := (mul_logDeriv_zero.sub (mul_cont (shift_cont a2))).const_mul (Complex.sinh (eta α))
  rw [show Complex.sinh (eta α) * (1 - 0) = Complex.sinh (eta α) by ring] at h
  refine h.congr fun δ => ?_
  unfold fI
  rw [sub_add_cancel, show δ - eta α - eta α = δ + -(2 * eta α) by ring]
  ring

/-! ### The derivative of (6.9) at b = 0 -/

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

/-- The derivative of (6.9) in b at b = 0, where F_ij = χ_{j-i} (13c_distinct.tex:193). -/
theorem three_zero {d : ℕ} (hd : 1 ≤ d) : ∀ᶠ δ in 𝓝[≠] (0:ℂ), chi z 2 * FD α Z 0 d 0 δ =
    FD α Z (-1) d 0 δ + FD α Z 1 d 0 δ - FD α Z (-1) 1 0 δ * chi z d +
      fI α (δ + eta α) * chi z (d+1) + fI α (δ - eta α) * chi z (d-1) := by
  filter_upwards [reg_near (α := α) (-1) 0, reg_near (α := α) 0 0, reg_near (α := α) 1 0, reg_near (α := α) d 0]
    with δ r1 r2 r3 r4
  have k := hZ.three_deriv hd 0 r1 r2 r3 r4
  have k1 : FF α Z 1 d 0 δ = chi z (d-1) := by
    rcases hd.eq_or_lt with h1 | h1
    · subst h1
      rw [FF_of_ge (by norm_num), Nat.sub_self, chi_zero, Complex.ofReal_zero]
    · rw [hZ.FF_zero (by omega) r3 r4, show ((d:ℤ) - 1).toNat = d - 1 by omega]
  rw [k1, hZ.FF_zero (by norm_num) r1 r3, hZ.FF_zero (by omega) r2 r4, hZ.FF_zero (by omega) r1 r4,
    hZ.FF_zero (by norm_num) r2 r3, hZ.FF_zero (by norm_num) r1 r2, show ((1:ℤ) - -1).toNat = 2 by norm_num,
    show ((d:ℤ) - 0).toNat = d by omega, show ((d:ℤ) - -1).toNat = d + 1 by omega,
    show ((1:ℤ) - 0).toNat = 1 by norm_num, show ((0:ℤ) - -1).toNat = 1 by norm_num, chi_one, Complex.ofReal_one] at k
  linear_combination k

/-- **The residue of ∂_b log F_{0d} at b = 0** (13c_distinct.tex:193-199): for every d ≥ 1 the function ∂_b log F_{0d} is
meromorphic at δ = 0, and δ ∂_b log F_{0d}(δ) → (Res f_+) (χ_{d+1} - χ_{d-1})/(χ_2 χ_d) with Res f_+ = -[1]. -/
theorem res_log (hi : Irrational α) {d : ℕ} (hd : 1 ≤ d) :
    MeromorphicAt (fun δ => FD α Z 0 d 0 δ / FF α Z 0 d 0 δ) 0 ∧
      Tendsto (fun δ => δ * (FD α Z 0 d 0 δ / FF α Z 0 d 0 δ)) (𝓝[≠] 0) (𝓝 (-Complex.sinh (eta α) * resQ z d)) := by
  have n1 : (-1 : ℤ) ≠ 0 := by norm_num
  have n2 : (1 : ℤ) ≠ 0 := one_ne_zero
  have nd : (d : ℤ) ≠ 0 := by omega
  have aD : ∀ {i j : ℤ}, i ≠ 0 → j ≠ 0 → AnalyticAt ℂ (FD α Z i j 0) 0 := fun h1 h2 =>
    hZ.FD_an 0 (reg_zero hi h1) (reg_zero hi h2)
  have p2 : (chi z 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (chi_pos z (by norm_num)).ne'
  have pd : (chi z d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (chi_pos z hd).ne'
  set R : ℂ → ℂ := fun δ => FD α Z (-1) d 0 δ + FD α Z 1 d 0 δ - FD α Z (-1) 1 0 δ * chi z d with hR
  have aR : AnalyticAt ℂ R 0 := ((aD n1 nd).add (aD n2 nd)).sub ((aD n1 n2).mul analyticAt_const)
  have e : ∀ᶠ δ in 𝓝[≠] (0:ℂ), FD α Z 0 d 0 δ / FF α Z 0 d 0 δ =
      (R δ + fI α (δ + eta α) * chi z (d+1) + fI α (δ - eta α) * chi z (d-1)) / (chi z 2 * chi z d) := by
    filter_upwards [hZ.three_zero hd, reg_near (α := α) 0 0, reg_near (α := α) d 0] with δ h1 r1 r2
    rw [hZ.FF_zero (by omega) r1 r2, show ((d:ℤ) - 0).toNat = d by omega, eq_div_iff (mul_ne_zero p2 pd), hR]
    rw [show FD α Z 0 d 0 δ / (chi z d : ℂ) * (chi z 2 * chi z d) = chi z 2 * FD α Z 0 d 0 δ by field_simp, h1]
  constructor
  · refine MeromorphicAt.congr ?_ (e.mono fun δ h => h.symm)
    have m1 := mero_fI α (eta α) 0
    have m2 := mero_fI α (-eta α) 0
    simp only [← sub_eq_add_neg] at m2
    exact ((aR.meromorphicAt.add (m1.mul (MeromorphicAt.const _ _))).add (m2.mul (MeromorphicAt.const _ _))).div
      (MeromorphicAt.const _ _)
  · have h1 := (((mul_cont aR.continuousAt).add ((res_plus hi).mul_const (chi z (d+1) : ℂ))).add
      ((res_minus hi).mul_const (chi z (d-1) : ℂ))).div_const ((chi z 2 : ℂ) * chi z d)
    have e2 : (0 + -Complex.sinh (eta α) * (chi z (d+1) : ℂ) + Complex.sinh (eta α) * (chi z (d-1) : ℂ)) /
        ((chi z 2 : ℂ) * chi z d) = -Complex.sinh (eta α) * (resQ z d : ℝ) := by
      unfold resQ
      push_cast
      ring
    rw [e2] at h1
    refine h1.congr' ?_
    filter_upwards [e] with δ h2
    rw [h2]
    ring

/-- **The residues cannot cancel** (13c_distinct.tex:200-203): for 1 ≤ v < d the logarithmic derivative ∂_b log(F_{0d}/F_{0v}) at
b = 0 has at δ = 0 the residue [1] (r_v - r_d) ≠ 0, r_d = (χ_{d+1} - χ_{d-1})/(χ_2 χ_d). -/
theorem res_quot (hi : Irrational α) {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) :
    Tendsto (fun δ => δ * (FD α Z 0 d 0 δ / FF α Z 0 d 0 δ - FD α Z 0 v 0 δ / FF α Z 0 v 0 δ)) (𝓝[≠] 0)
      (𝓝 (Complex.sinh (eta α) * ((resQ z v - resQ z d : ℝ) : ℂ))) ∧
    Complex.sinh (eta α) * ((resQ z v - resQ z d : ℝ) : ℂ) ≠ 0 := by
  constructor
  · have h := (hZ.res_log hi (by omega : 1 ≤ d)).2.sub (hZ.res_log hi hv).2
    rw [show -Complex.sinh (eta α) * (resQ z d : ℂ) - -Complex.sinh (eta α) * (resQ z v : ℂ) =
      Complex.sinh (eta α) * ((resQ z v - resQ z d : ℝ) : ℂ) by push_cast; ring] at h
    exact h.congr fun δ => by ring
  · exact mul_ne_zero (sinh_eta_ne hi) (Complex.ofReal_ne_zero.2 (sub_pos.2 (resQ_lt z hv hd)).ne')

end Impurity

#print axioms resQ_ne
#print axioms resQ_strictAnti
#print axioms Impurity.res_log
#print axioms Impurity.res_quot
end XXZ.AnnalsGibbs.TBA.Imp
end
