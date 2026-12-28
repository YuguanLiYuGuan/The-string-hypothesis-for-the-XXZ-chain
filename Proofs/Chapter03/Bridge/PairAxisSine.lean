import Bridge.PairAxisLimit
import StringsIX.OppStrictSmall

/-!
The extra pair for Δ = cosh t > 1, weight sin, η = it: the leading eigenvalue is simple at zero displacement, and the derivatives
in b of the finite means that define d_D tend to the mixed derivatives of log Λ (05_column.tex:37-67, (3.19)).

* `localF_sine`: by sin w = i sinh(-iw) the double pass of the weight sin at v with the displacement s is the double pass of the
  weight sinh for the real value η = t, at -iv with the displacement -is.  The derivative in s gives the factor -i of
  `AxPass.finiteSin` (`finiteR_sine`).
* `sine_decays`: the pass without its part on the scalar line decays exponentially, for |Im ζ| < t and sin(Re ζ/2) ≠ 0.
* `simple_easyAxis`, `limit_easyAxis`: the two results.  No premise on the infinite chain is used.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
open Finset Matrix Filter
open scoped Topology
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion StringsIX.Resonance
open Distinct.ColumnTrace (Variables Jets.mixed direction Physical)
open Step61.Site.Fusion.Spin (scalar wt pack)
open Product.ScalarQuotient (Interior)
open AxisPair PairCol AxPass
variable {n m : ℕ}

/-! ### The weight sinh: the operators of `StringsIX.Opp` -/

section hyperbolic
variable {η : ℂ}

theorem lineF_sinh (m : ℕ) (η : ℂ) : lineF Complex.sinh m η = Opp.unitLine m η := funext fun i => (unitLine_sing i).symm

/-- The dual line is the normalized trace dual. -/
theorem dualF_sinh (hp : Interior m η) : dualF Complex.sinh m η = Opp.trWeight hp := by
  funext i
  obtain ⟨j, k⟩ := i
  have hj := Nat.le_of_lt_succ j.isLt
  have hk := Nat.le_of_lt_succ k.isLt
  have hr : k.rev.val = m - k.val := by rw [Fin.val_rev]; omega
  have hw : wt m η k.rev.val ≠ 0 := Product.ScalarQuotient.wt_ne_interior hp (Nat.le_of_lt_succ k.rev.isLt)
  have h : (Pi.single (j, k) 1 : Step61.Site.Fusion.Spin.Before m) =
      pack m η (Matrix.single j k.rev (wt m η k.rev.val)⁻¹) := by
    funext q
    obtain ⟨a, b⟩ := q
    change _ = Matrix.single j k.rev (wt m η k.rev.val)⁻¹ a b.rev * wt m η b.rev.val
    by_cases hq : (a, b) = (j, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hq
      rw [Pi.single_eq_same, Matrix.single_apply_same, inv_mul_cancel₀ hw]
    · rw [Pi.single_eq_of_ne hq, Matrix.single_apply_of_ne, zero_mul]
      rintro ⟨rfl, h2⟩
      exact hq (by rw [Fin.rev_injective h2])
  have h1 : Opp.trWeight hp (j, k) = (Matrix.single j k.rev (wt m η k.rev.val)⁻¹).trace / ((m:ℂ)+1) := by
    rw [Opp.trWeight, h, Opp.dualLine_apply]
  rw [h1, dualF]
  by_cases hs : j = k.rev
  · subst hs
    rw [Matrix.trace_single_eq_same, ite_eq_left (show k.rev.val + k.val = m by omega), wt_amplitude, mul_inv, mul_comm,
      div_eq_mul_inv]
    rfl
  · rw [Matrix.trace_single_eq_of_ne _ _ _ hs, zero_div, ite_eq_right]
    intro h2
    change j.val + k.val = m at h2
    exact hs (Fin.ext (by omega))

theorem passR_sinh (m : ℕ) (η v : ℂ) (n : ℕ) (r : Bool) (s : ℂ) (i j : Opp.Aux m) :
    passR (localF Complex.sinh m η v) n r s i j = Opp.P m n η v (scalar m η v) s r i j := by
  ext x y
  rw [Opp.P_entry]
  rfl

theorem derR_sinh (m : ℕ) (η v : ℂ) (n : ℕ) (i j : Opp.Aux m) :
    derR (localF Complex.sinh m η v) n false i j = Opp.derivPass m η v 0 n i j := by
  rw [derR, funext fun s => passR_sinh m η v n false s i j, Opp.derivPass, Opp.error, mul_zero, zero_smul, sub_zero]
  rfl

theorem traceR_sinh (hp : Interior m η) (v : ℂ) (n : ℕ) :
    traceR (localF Complex.sinh m η v) (lineF Complex.sinh m η) (dualF Complex.sinh m η) n = Opp.traceD hp v 0 n := by
  simp only [traceR, colR, Opp.traceD, Opp.columnD, derR_sinh, lineF_sinh, dualF_sinh hp]

theorem resR_sinh (hp : Interior m η) (v : ℂ) (n : ℕ) (i j : Opp.Aux m) :
    resR (localF Complex.sinh m η v) (lineF Complex.sinh m η) (dualF Complex.sinh m η) n i j = Opp.resid hp v n i j := by
  simp only [resR, rowR, Opp.resid, Opp.rem, Opp.leftScalar, passR_sinh, lineF_sinh, dualF_sinh hp, ← Opp.normal_P]
  rfl

end hyperbolic

/-! ### The weight sin at η = it as the weight sinh at η = t -/

section trigonometric

theorem sin_sinh (w : ℂ) : Complex.sin w = Complex.I * Complex.sinh (-Complex.I * w) := by
  rw [show -Complex.I * w = -w * Complex.I by ring, Complex.sinh_mul_I, Complex.sin_neg]
  linear_combination Complex.sin w * Complex.I_mul_I

theorem sin_shift (τ v k : ℂ) : Complex.sin (v + k*(Complex.I*τ)) = Complex.I * Complex.sinh (-Complex.I*v + k*τ) := by
  rw [sin_sinh]
  congr 2
  linear_combination (-(k*τ)) * Complex.I_mul_I

theorem sin_node (τ k : ℂ) : Complex.sin (k*(Complex.I*τ)) = Complex.I * Complex.sinh (k*τ) := by
  rw [sin_sinh]
  congr 2
  linear_combination (-(k*τ)) * Complex.I_mul_I

theorem scalarF_sine (m : ℕ) (τ v : ℂ) :
    scalarF Complex.sin m (Complex.I*τ) v = -scalarF Complex.sinh m τ (-Complex.I*v) := by
  rw [scalarF, scalarF, sin_shift, sin_sinh v]
  linear_combination (Complex.sinh (-Complex.I*v + ((m+1:ℕ):ℂ)*τ) * Complex.sinh (-Complex.I*v)) * Complex.I_mul_I

theorem blockF_sine (m : ℕ) (τ v : ℂ) (a b : Bool) (i j : Fin (m+1)) :
    blockF Complex.sin m (Complex.I*τ) v a b i j = Complex.I * blockF Complex.sinh m τ (-Complex.I*v) a b i j := by
  simp only [blockF, locF, Matrix.of_apply, sin_shift, sin_node]
  ring

theorem localF_sine (m : ℕ) (τ v : ℂ) (a : Model.Letter) (s : ℂ) :
    localF Complex.sin m (Complex.I*τ) v a s = localF Complex.sinh m τ (-Complex.I*v) a (-Complex.I*s) := by
  ext i j
  have h1 : -Complex.I*(v + Complex.I*τ + s/4) = -Complex.I*v + τ + (-Complex.I*s)/4 := by
    linear_combination (-τ) * Complex.I_mul_I
  have h2 : -Complex.I*(v - s/4) = -Complex.I*v - (-Complex.I*s)/4 := by ring
  have h3 : ∀ X Y : ℂ, -(Complex.I*X*(Complex.I*Y)) = X*Y := fun X Y => by linear_combination (-(X*Y)) * Complex.I_mul_I
  simp only [localF, Matrix.smul_apply, Matrix.sum_apply, Step61.Site.Fusion.Spin.Pass.pair, Matrix.of_apply, smul_eq_mul,
    blockF_sine, h1, h2, scalarF_sine]
  rw [inv_neg, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun c _ => h3 _ _)

theorem ampF_sine (m : ℕ) (τ : ℂ) (j : ℕ) : ampF Complex.sin m (Complex.I*τ) j = ampF Complex.sinh m τ j := by
  unfold ampF
  refine prod_congr rfl fun l _ => ?_
  rw [sin_node, sin_node, ← mul_neg, mul_div_mul_left _ _ Complex.I_ne_zero]

theorem lineF_sine (m : ℕ) (τ : ℂ) : lineF Complex.sin m (Complex.I*τ) = lineF Complex.sinh m τ := by
  funext i
  simp only [lineF, ampF_sine]

theorem dualF_sine (m : ℕ) (τ : ℂ) : dualF Complex.sin m (Complex.I*τ) = dualF Complex.sinh m τ := by
  funext i
  simp only [dualF, ampF_sine]

theorem passR_sine (m : ℕ) (τ v : ℂ) (n : ℕ) (r : Bool) (s : ℂ) (i j : Opp.Aux m) :
    passR (localF Complex.sin m (Complex.I*τ) v) n r s i j =
      passR (localF Complex.sinh m τ (-Complex.I*v)) n r (-Complex.I*s) i j := by
  have h : (fun a => localF Complex.sin m (Complex.I*τ) v a s) =
      fun a => localF Complex.sinh m τ (-Complex.I*v) a (-Complex.I*s) := funext fun a => localF_sine m τ v a s
  ext x y
  change StringsIX.Returns.run (fun a => localF Complex.sin m (Complex.I*τ) v a s) _ i j =
    StringsIX.Returns.run (fun a => localF Complex.sinh m τ (-Complex.I*v) a (-Complex.I*s)) _ i j
  rw [h]

theorem derR_sine (m : ℕ) (τ v : ℂ) (n : ℕ) (r : Bool) (i j : Opp.Aux m) :
    derR (localF Complex.sin m (Complex.I*τ) v) n r i j =
      (-Complex.I) • derR (localF Complex.sinh m τ (-Complex.I*v)) n r i j := by
  ext x y
  rw [derR, funext fun s => passR_sine m τ v n r s i j, Matrix.smul_apply, derR]
  have h := deriv_comp_mul_left (-Complex.I) (fun s => passR (localF Complex.sinh m τ (-Complex.I*v)) n r s i j x y) 0
  rw [mul_zero] at h
  exact h

theorem traceR_sine (m : ℕ) (τ v : ℂ) (n : ℕ) :
    traceR (localF Complex.sin m (Complex.I*τ) v) (lineF Complex.sin m (Complex.I*τ)) (dualF Complex.sin m (Complex.I*τ)) n =
      (-Complex.I) • traceR (localF Complex.sinh m τ (-Complex.I*v)) (lineF Complex.sinh m τ) (dualF Complex.sinh m τ) n := by
  simp only [traceR, colR, derR_sine, lineF_sine, dualF_sine, smul_comm _ (-Complex.I), ← Finset.smul_sum]

theorem resR_sine (m : ℕ) (τ v : ℂ) (n : ℕ) (i j : Opp.Aux m) :
    resR (localF Complex.sin m (Complex.I*τ) v) (lineF Complex.sin m (Complex.I*τ)) (dualF Complex.sin m (Complex.I*τ)) n i j =
      resR (localF Complex.sinh m τ (-Complex.I*v)) (lineF Complex.sinh m τ) (dualF Complex.sinh m τ) n i j := by
  simp only [resR, rowR, passR_sine, lineF_sine, dualF_sine, mul_zero]

/-- The means with the weight sin are -i times the means of `Opp.finiteMean` at η = t. -/
theorem finiteR_sine {τ : ℂ} (hp : Interior m τ) (v : ℂ) (b z Δ : ℝ) (L : ℕ) :
    finiteR (localF Complex.sin m (Complex.I*τ) v) (lineF Complex.sin m (Complex.I*τ)) (dualF Complex.sin m (Complex.I*τ))
      b z Δ L = -Complex.I * Opp.finiteMean hp b z Δ L (-Complex.I*v) := by
  rw [finiteR, traceR_sine, traceR_sinh hp, Opp.finiteMean]
  simp only [Gibbs.Centered.mean, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [mul_div_assoc]

/-- -i times the spectral parameter of the extra pair is the point used for d_D. -/
theorem par_sine (t : ℝ) (m : ℕ) (u : ℂ) :
    -Complex.I * AxisPair.par (Q.trigonometric t) m u = Product.Sine.pt m t u.re u.im := by
  have h : (u.re:ℂ) + u.im * Complex.I = u := Complex.re_add_im u
  change -Complex.I * ((u - ((m+1:ℕ):ℂ)*(Complex.I*t))/2) = ((u.im:ℂ) - u.re*Complex.I - (m+1:ℂ)*t)/2
  conv_lhs => rw [← h]
  push_cast
  linear_combination (-(u.im:ℂ)/2 + ((m:ℂ)+1)*t/2) * Complex.I_mul_I

end trigonometric

/-! ### The decay of the residual pass -/

section decay
open AnnalsGibbs.Inversion.Reorder (Free)
open Step61.Site.Fusion.Spin.MetricForm
open scoped Matrix.Norms.L2Operator
variable {M : ℕ} {t x y : ℝ}

/-- The constants of the two opposite passes with the weight sinh at η = t > |y|, at the point of (3.17) with sin(x/2) ≠ 0. -/
theorem sine_caps (b z Δ : ℝ) (hy : |y| < t) (hx : Real.sin (x/2) ≠ 0) (hp : Interior (M+1) (t:ℂ)) :
    ∃ B K δ : ℝ, ∀ᶠ w in 𝓝 z, Opp.Caps hp (Product.Sine.pt (M+1) t x y) b w Δ B K δ := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C, hρ⟩ := Gibbs.Bond.free_actual (continuous_const (y := b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y := Δ))
  have h1 : Continuous (fun _ : Unit => t) := continuous_const
  have h2 : Continuous (fun _ : Unit => x) := continuous_const
  have h3 : Continuous (fun _ : Unit => y) := continuous_const
  obtain ⟨W, g, hW, hg, hw⟩ := Product.Sine.compact_decay (M := M) h1 h2 h3 (fun _ => hy) (fun _ => hx) hρ
  obtain ⟨H, hH, hh⟩ := Product.Sine.compact_operator (M := M) h1 h2 h3 (fun _ => hy) (fun _ => hx)
  obtain ⟨R, hR⟩ := (Set.finite_range (fun p : Fin (M+2) × Fin (M+2) =>
    ‖wt (M+1) (t:ℂ) p.1.val / wt (M+1) (t:ℂ) p.2.val‖)).bddAbove
  have hr (i j : Fin (M+2)) : ‖wt (M+1) (t:ℂ) i.val / wt (M+1) (t:ℂ) j.val‖ ≤ |R| :=
    (hR (Set.mem_range_self (i, j))).trans (le_abs_self R)
  have o : Product.ScalarQuotient.Coord (M+1) := ⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h)⟩
  refine Opp.caps_of_decay hp (R := |R| * H + 1) (by positivity) ?_ hW hg ?_
  · intro n σ i j
    refine (Inversion.Reorder.Interior.norm_pair_of_U (d := Opp.bare (M+1) (t:ℂ) (Product.Sine.pt (M+1) t x y)) hp rfl σ
      (fun i j a c => ?_) (abs_nonneg R) hr i j).trans (le_add_of_nonneg_right zero_le_one)
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hh () n σ i j a c o o)
  · have hz : Z ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hz] with w hw'
    exact hw () ⟨w, hw'⟩

/-- The pass with the weight sin at v = (ζ - Dη)/2 without its part on the scalar line decays exponentially in the state at
b = 0, for |Im ζ| < t and sin(Re ζ/2) ≠ 0. -/
theorem sine_decays {ζ : ℂ} (hy : |ζ.im| < t) (hx : Real.sin (ζ.re/2) ≠ 0) (z Δ : ℝ) :
    Decays (localF Complex.sin (M+1) (Complex.I*t) (AxisPair.par (Q.trigonometric t) (M+1) ζ))
      (lineF Complex.sin (M+1) (Complex.I*t)) (dualF Complex.sin (M+1) (Complex.I*t)) z Δ := by
  have hp := sine_interior ((abs_nonneg _).trans_lt hy) M
  obtain ⟨B, K, δ, h⟩ := sine_caps 0 z Δ hy hx hp
  refine ⟨B, δ, h.self_of_nhds.dg, fun n i j => ?_⟩
  rw [resR_sine, par_sine, resR_sinh hp]
  exact (h.self_of_nhds.res n i j).fwd

end decay

/-! ### The two results for Δ > 1 -/

section result
variable {k : ℕ} {z : ℝ} {ζ : ℂ}

theorem sine_eta {t : ℝ} (ht : 0 < t) : (Q.trigonometric t).s (Q.trigonometric t).η ≠ 0 := by
  have h := sine_interior ht 0 1 one_pos le_rfl
  change Complex.sin (Complex.I*t) ≠ 0
  rw [← one_mul (Complex.I*(t:ℂ)), sin_node]
  exact mul_ne_zero Complex.I_ne_zero (by simpa [Step61.Site.Fusion.Spin.p] using h)

theorem sine_nodes {t : ℝ} (ht : 0 < t) (M : ℕ) (j : ℕ) (hj : j < M+1) :
    (Q.trigonometric t).s (((M+1-j:ℕ):ℂ)*(Q.trigonometric t).η) ≠ 0 := by
  have h := sine_interior ht M (M+1-j) (by omega) (by omega)
  change Complex.sin (((M+1-j:ℕ):ℂ)*(Complex.I*t)) ≠ 0
  rw [sin_node]
  exact mul_ne_zero Complex.I_ne_zero h

theorem sine_scalar (t : ℝ) (M : ℕ) (hx : Real.sin (ζ.re/2) ≠ 0) :
    (Q.trigonometric t).s (AxisPair.par (Q.trigonometric t) (M+1) ζ) *
      (Q.trigonometric t).s (AxisPair.par (Q.trigonometric t) (M+1) ζ + ((M+1+1:ℕ):ℂ)*(Q.trigonometric t).η) ≠ 0 := by
  have h := scalarF_sine (M+1) (t:ℂ) (AxisPair.par (Q.trigonometric t) (M+1) ζ)
  rw [par_sine] at h
  rw [mul_comm]
  change scalarF Complex.sin (M+1) (Complex.I*t) (AxisPair.par (Q.trigonometric t) (M+1) ζ) ≠ 0
  rw [h]
  exact neg_ne_zero.mpr ((Product.Sine.pt_shifts (M+1) t ζ.im hx).scalar_ne _)

/-- **The eigenvalue 2cosh(z/2) of the column (3.18) with an extra pair is simple at zero displacement for Δ = cosh t > 1**
(05_column.tex:37-43), for every number n of temperature pairs, every dimension k + 1 ≥ 2 of the extra pair, all real z, and every
centre ζ with |Im ζ| < t and sin(Re ζ/2) ≠ 0. -/
theorem simple_easyAxis {t : ℝ} (hk : 1 ≤ k) (hy : |ζ.im| < t) (hx : Real.sin (ζ.re/2) ≠ 0) (z : ℝ) :
    SimplePair (Q.trigonometric t) k z ζ := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  have ht := (abs_nonneg _).trans_lt hy
  exact simplePair_of_decay (Physical.sin t) (sine_eta ht) (sine_nodes ht M) (sine_scalar t M hx) (sine_decays hy hx z 0)

/-- **The second line of (3.19) on the finite chain for Δ > 1** (05_column.tex:49-87): for every dimension k + 1 ≥ 2, all real z,
every centre ζ with |Im ζ| < arcosh Δ and sin(Re ζ/2) ≠ 0, and every n, the n-th derivatives in b at b = 0 of the finite means
that define d_{k+1}(ζ; b, z) tend, as L → ∞, to ∂_{β_1}⋯∂_{β_n}∂_λ log Λ at zero displacements, for any analytic continuation Λ of
the leading eigenvalue.  The displacements of the temperature pairs are 2 sin(η)β_i, η = i arcosh Δ. -/
theorem limit_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hk : 1 ≤ k) (hy : |ζ.im| < Real.arcosh Δ) (hx : Real.sin (ζ.re/2) ≠ 0) (z : ℝ)
    (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z ζ) :
    Tendsto (fun L : ℕ => iteratedDeriv n (fun b : ℝ => finiteSin hΔ b z (k+1) ζ L) 0) atTop
      (𝓝 (Jets.mixed (shiftDir (Q.trigonometric (Real.arcosh Δ)) n) Finset.univ (fun l => Complex.log (A.value l)) 0)) := by
  obtain ⟨M, rfl⟩ : ∃ M, k = M+1 := ⟨k-1, by omega⟩
  have ht := Real.arcosh_pos hΔ
  have hc : (Q.trigonometric (Real.arcosh Δ)).c (Q.trigonometric (Real.arcosh Δ)).η = (Δ:ℂ) := by
    change Complex.cos (Complex.I*(Real.arcosh Δ:ℂ)) = _
    rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_arcosh hΔ.le]
  have h := pair_limit (Physical.sin _) (sine_eta ht) hc (sine_nodes ht M) (sine_scalar _ M hx) (sine_decays hy hx z Δ) A
  refine h.congr fun L => congrArg (fun g : ℝ → ℂ => iteratedDeriv n g 0) (funext fun b => ?_)
  exact (finiteR_sine (sine_interior ht M) _ b z Δ L).trans (by rw [par_sine]; rfl)

end result

#print axioms finiteR_sine
#print axioms sine_decays
#print axioms simple_easyAxis
#print axioms limit_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.PairAxis
end
