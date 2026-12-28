import Bridge.AxisSplitRat
import Bridge.PairAxisSine

/-!
The functions d_D for Δ ≥ 1 are the limits of the finite means ((3.12), 04_inversion.tex:282-298).

* `sine_bulk`: the constants of `Bulk` for the weight sinh at η = t > |y| and sin(x/2) ≠ 0, from Lemma 3.1 for Δ = cosh t.
* `dSin_centre`, `dRat_centre`: d_D in terms of `centreR` at u = (y - ix - Dt)/2 for Δ > 1, u = (x + iy - Di)/2 for Δ = 1.
* `finiteSin_tendsto`, `finiteRat_tendsto`: the means per site at the length L converge to d_D(ζ; b, z).
* `finiteSin_derivative`, `finiteRat_derivative`: their derivatives in b of every order converge at every b.
* `dSin_analytic`, `dRat_analytic`: d_D(ζ; b, z) is real analytic in b.

These hold for D ≥ 2, all real b and z, and ζ in the strip of (3.14): |Im ζ| < arcosh Δ and sin(Re ζ/2) ≠ 0 for Δ > 1, |Im ζ| < 1
and Re ζ ≠ 0 for Δ = 1.  Clustering is `Bridge.clusters`.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin (scalar)
open Filter hiding join
open scoped Topology

/-! ### Δ > 1 -/

section Sine
variable {M : ℕ} {t x y : ℝ}

theorem sinh_law (v a b : ℂ) :
    Complex.sinh (v+a) * Complex.sinh (v+b) - Complex.sinh a * Complex.sinh b = Complex.sinh (v+(a+b)) * Complex.sinh v := by
  simp only [Complex.sinh_add,Complex.cosh_add]
  linear_combination (Complex.sinh a * Complex.sinh b) * Complex.cosh_sq_sub_sinh_sq v

theorem laws_sinh {η v : ℂ} (hp : ScalarQuotient.Interior M η) (hg : scalar M η v ≠ 0) :
    Laws (localF Complex.sinh M η v) (lineF Complex.sinh M η) (dualF Complex.sinh M η) :=
  PairAxis.localF_laws (fun _ => by fun_prop) Complex.sinh_zero sinh_law
    (fun j hj => hp (M-j) (by omega) (by omega)) hg

/-- **The constants of the double pass for Δ > 1**, for every coupling, field and anisotropy of the Gibbs weight. -/
theorem sine_bulk (M : ℕ) (hy : |y| < t) (hx : Real.sin (x/2) ≠ 0) (b z Δ : ℝ) :
    ∃ B K δ : ℝ, Bulk (localF Complex.sinh (M+1) (t:ℂ) (Product.Sine.pt (M+1) t x y)) (lineF Complex.sinh (M+1) (t:ℂ))
      (dualF Complex.sinh (M+1) (t:ℂ)) b z Δ B K δ := by
  have hp := sine_interior ((abs_nonneg _).trans_lt hy) M
  have hl := laws_sinh hp ((Product.Sine.pt_shifts (M+1) t y hx).scalar_ne _)
  obtain ⟨B,K,δ,h⟩ := PairAxis.sine_caps b z Δ hy hx hp
  have h0 := h.self_of_nhds
  obtain ⟨B',K',δ',hc⟩ := capsR_of_decay (z:=z) hl h0.pos
    (fun n i j => by rw [PairAxis.passR_sinh,← StringsIX.Resonance.Opp.normal_P]; exact h0.norm n i j) h0.pos h0.dg
    (h.mono fun w hw n i j => by rw [PairAxis.resR_sinh hp]; exact hw.res n i j)
  exact ⟨B',K',δ',hl,respR_preserves (graded_localF Complex.sinh_zero _),hc⟩

theorem respR_sinh {η : ℂ} (hp : ScalarQuotient.Interior M η) (v : ℂ) (k : ℕ) :
    respR (localF Complex.sinh M η v) (lineF Complex.sinh M η) (dualF Complex.sinh M η) k =
      StringsIX.Resonance.Opp.response hp v k := by
  have h1 (i : StringsIX.Resonance.Opp.Aux M) :
      colR (localF Complex.sinh M η v) (lineF Complex.sinh M η) 1 i = StringsIX.Resonance.Opp.columnD M η v 0 1 i := by
    simp only [colR,StringsIX.Resonance.Opp.columnD,PairAxis.derR_sinh,PairAxis.lineF_sinh]
  have h2 (i : StringsIX.Resonance.Opp.Aux M) : rowR (localF Complex.sinh M η v) (dualF Complex.sinh M η) k i =
      StringsIX.Resonance.Opp.leftScalar hp v (order false k) i := by
    simp only [rowR,StringsIX.Resonance.Opp.leftScalar,PairAxis.passR_sinh,PairAxis.dualF_sinh hp,
      ← StringsIX.Resonance.Opp.normal_P]
    rfl
  simp only [respR,h1,h2]
  rfl

theorem centreR_sinh {η : ℂ} (hp : ScalarQuotient.Interior M η) (v : ℂ) (b z Δ : ℝ) :
    centreR (localF Complex.sinh M η v) (lineF Complex.sinh M η) (dualF Complex.sinh M η) b z Δ =
      StringsIX.Resonance.Opp.centre hp v b Δ z := by
  unfold centreR StringsIX.Resonance.Opp.centre
  rw [show respR (localF Complex.sinh M η v) (lineF Complex.sinh M η) (dualF Complex.sinh M η) =
    StringsIX.Resonance.Opp.response hp v from funext (respR_sinh hp v)]

variable {Δ b z : ℝ} {ζ : ℂ}

theorem finiteSin_mean (hΔ : 1 < Δ) (b z : ℝ) (M : ℕ) (ζ : ℂ) (L : ℕ) : finiteSin hΔ b z (M+2) ζ L =
    -Complex.I * finiteR (localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) (Product.Sine.pt (M+1) (Real.arcosh Δ) ζ.re ζ.im))
      (lineF Complex.sinh (M+1) (Real.arcosh Δ:ℂ)) (dualF Complex.sinh (M+1) (Real.arcosh Δ:ℂ)) b z Δ L := by
  rw [finiteR,PairAxis.traceR_sinh (sine_interior (Real.arcosh_pos hΔ) M)]
  rfl

theorem dSin_centre (hΔ : 1 < Δ) (b z : ℝ) (M : ℕ) (ζ : ℂ) : dSin hΔ b z (M+2) ζ =
    -Complex.I * centreR (localF Complex.sinh (M+1) (Real.arcosh Δ:ℂ) (Product.Sine.pt (M+1) (Real.arcosh Δ) ζ.re ζ.im))
      (lineF Complex.sinh (M+1) (Real.arcosh Δ:ℂ)) (dualF Complex.sinh (M+1) (Real.arcosh Δ:ℂ)) b z Δ := by
  rw [centreR_sinh (sine_interior (Real.arcosh_pos hΔ) M)]
  rfl

/-- **d_D for Δ > 1 is the limit of the means per site at the length L.** -/
theorem finiteSin_tendsto (hΔ : 1 < Δ) (hy : |ζ.im| < Real.arcosh Δ) (hx : Real.sin (ζ.re/2) ≠ 0) (b z : ℝ) {D : ℕ}
    (hD : 2 ≤ D) : Tendsto (finiteSin hΔ b z D ζ) atTop (𝓝 (dSin hΔ b z D ζ)) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := sine_bulk M hy hx b z Δ
  rw [dSin_centre,funext (finiteSin_mean hΔ b z M ζ)]
  exact h.finiteR_tendsto.const_mul _

/-- Their derivatives in b of every order converge to those of d_D, at every b. -/
theorem finiteSin_derivative (hΔ : 1 < Δ) (hy : |ζ.im| < Real.arcosh Δ) (hx : Real.sin (ζ.re/2) ≠ 0) (b z : ℝ) {D : ℕ}
    (hD : 2 ≤ D) (n : ℕ) : Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteSin hΔ b z D ζ L) b) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => dSin hΔ b z D ζ) b)) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := sine_bulk M hy hx b z Δ
  simp only [dSin_centre,finiteSin_mean,iteratedDeriv_const_mul_field]
  exact (h.derivative n).const_mul _

/-- **d_D(ζ; b, z) for Δ > 1 is real analytic in b.** -/
theorem dSin_analytic (hΔ : 1 < Δ) (hy : |ζ.im| < Real.arcosh Δ) (hx : Real.sin (ζ.re/2) ≠ 0) (b z : ℝ) {D : ℕ}
    (hD : 2 ≤ D) : AnalyticAt ℝ (fun b => dSin hΔ b z D ζ) b := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := sine_bulk M hy hx b z Δ
  simp only [dSin_centre]
  exact analyticAt_const.mul h.analytic

end Sine

/-! ### Δ = 1 -/

section Rational
variable {b z : ℝ} {ζ : ℂ}

theorem pt_strip (M : ℕ) (ζ : ℂ) : (ζ - ((M+2:ℕ):ℂ)*Complex.I)/2 = Product.Rational.pt (M+1) ζ.re ζ.im := by
  unfold Product.Rational.pt
  conv_lhs => rw [← Complex.re_add_im ζ]
  push_cast
  ring

theorem finiteRat_mean (b z : ℝ) (M : ℕ) (ζ : ℂ) (L : ℕ) : finiteRat b z (M+2) ζ L =
    finiteR (localF id (M+1) Complex.I (Product.Rational.pt (M+1) ζ.re ζ.im)) (lineF id (M+1) Complex.I)
      (dualF id (M+1) Complex.I) b z 1 L := by
  rw [← pt_strip]
  rfl

theorem dRat_centre (b z : ℝ) (M : ℕ) (ζ : ℂ) : dRat b z (M+2) ζ =
    centreR (localF id (M+1) Complex.I (Product.Rational.pt (M+1) ζ.re ζ.im)) (lineF id (M+1) Complex.I)
      (dualF id (M+1) Complex.I) b z 1 := by
  rw [← pt_strip]
  rfl

/-- **d_D for Δ = 1 is the limit of the means per site at the length L.** -/
theorem finiteRat_tendsto (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    Tendsto (finiteRat b z D ζ) atTop (𝓝 (dRat b z D ζ)) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := rat_bulk M hx hy b z 1
  rw [dRat_centre,funext (finiteRat_mean b z M ζ)]
  exact h.finiteR_tendsto

/-- Their derivatives in b of every order converge to those of d_D, at every b. -/
theorem finiteRat_derivative (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteRat b z D ζ L) b) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => dRat b z D ζ) b)) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := rat_bulk M hx hy b z 1
  simp only [dRat_centre,finiteRat_mean]
  exact h.derivative n

/-- **d_D(ζ; b, z) for Δ = 1 is real analytic in b.** -/
theorem dRat_analytic (hy : |ζ.im| < 1) (hx : ζ.re ≠ 0) (b z : ℝ) {D : ℕ} (hD : 2 ≤ D) :
    AnalyticAt ℝ (fun b => dRat b z D ζ) b := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,K,δ,h⟩ := rat_bulk M hx hy b z 1
  simp only [dRat_centre]
  exact h.analytic

end Rational

#print axioms sine_bulk
#print axioms finiteSin_tendsto
#print axioms finiteSin_derivative
#print axioms dSin_analytic
#print axioms finiteRat_tendsto
#print axioms finiteRat_derivative
#print axioms dRat_analytic
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
