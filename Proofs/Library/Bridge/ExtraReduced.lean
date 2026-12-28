import Bridge.ExtraFusion

/-!
(3.22) for the column with n temperature pairs and one extra pair of dimension m + 1 at u, Re u ≠ 0.

The quotient of 𝒯_D and the factors Q*_{d-D}(r) of the extra pair is entire for |λ| < |Re u| (`ext_quotient`).  For D = 2 it is
the trace in (3.20).  For D ≥ 2, (3.24) gives 𝒯_{D+1} · v = e · h with h entire, where v is the product of the factors of the
temperature pairs at a shifted argument and e the factor of the extra pair (`rem_two`, `rem_one`).  The zeros of v lie in
|Re y| ≤ |λ|/2, those of e in |Re (y - u)| ≤ |λ|/2, so v has no zero at the zeros of e and 𝒯_{D+1}/e is entire (`entire_quot`,
`reduced_all`).  The paper obtains (3.22) from the two orders of fusion, without the restriction on λ.

The extra pair is the last one in `Extra.size n m` and the first one in `Fin.cons k fun _ => 1`; `lastFirst` changes the order.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology ContDiff Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraPair
open StringsIX
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion

/-! ### The quotient (3.22) for one pair of any dimension -/

section Quotient
variable {ϕ : ℂ → ℂ} {η : ℂ}

/-- The factors of one leg in (3.24), d = k + l + 3 and D = k + 2. -/
theorem leg_two (k l : ℕ) (r : ℂ) : Column.Qs ϕ η (l+1) (r + η) * Column.Qs ϕ η (k+l+1) (r - ((k+1:ℕ):ℂ)*η) =
    Column.Qs ϕ η (k+l+2) (r - (k:ℂ)*η) * Column.Qs ϕ η l r := by
  rw [show k+l+1 = l+(k+1) by ring, show k+l+2 = (l+1)+(k+1) by ring, Column.Qs_add l (k+1), Column.Qs_add (l+1) (k+1)]
  have e1 : r - ((k+1:ℕ):ℂ)*η + ((k+1:ℕ):ℂ)*η = r := by ring
  have e2 : r - (k:ℂ)*η + ((k+1:ℕ):ℂ)*η = r + η := by push_cast; ring
  have e3 : r - ((k+1:ℕ):ℂ)*η - (l:ℂ)*η = r - (k:ℂ)*η - ((l+1:ℕ):ℂ)*η := by push_cast; ring
  rw [e1, e2, e3]; ring

theorem leg_one (k l : ℕ) (r : ℂ) : Column.Qs ϕ η (l+2) (r + 2*η) * Column.Qs ϕ η (k+l+2) (r - ((k+2:ℕ):ℂ)*η) =
    Column.Qs ϕ η (k+l+2) (r - (k:ℂ)*η) * Column.Qs ϕ η l r *
      (ϕ (r + ((l+3:ℕ):ℂ)*η) * ϕ (r - ((2*k+l+3:ℕ):ℂ)*η)) := by
  rw [← leg_two k l r, show l+2 = 1+(l+1) by ring, show k+l+2 = (k+l+1)+1 by ring, Column.Qs_add 1 (l+1),
    Column.Qs_add (k+l+1) 1, Column.Qs_one, Column.Qs_one]
  have e1 : r + 2*η + ((l+1:ℕ):ℂ)*η = r + ((l+3:ℕ):ℂ)*η := by push_cast; ring
  have e2 : r + 2*η - ((1:ℕ):ℂ)*η = r + η := by push_cast; ring
  have e3 : r - ((k+2:ℕ):ℂ)*η + ((1:ℕ):ℂ)*η = r - ((k+1:ℕ):ℂ)*η := by push_cast; ring
  have e4 : r - ((k+2:ℕ):ℂ)*η - ((k+l+1:ℕ):ℂ)*η = r - ((2*k+l+3:ℕ):ℂ)*η := by push_cast; ring
  rw [e1, e2, e3, e4]; ring

/-- The scalar factors in (3.24) for a pair of dimension d = k + l + 3 and D = k + 2, w = ζ - y. -/
theorem rem_two (k l : ℕ) (w lam : ℂ) :
    Column.rem ϕ η (k+l+3) (k+2) (w + η) lam * Column.rem ϕ η (k+l+3) 2 (w - ((k+1:ℕ):ℂ)*η) lam =
      Column.rem ϕ η (k+l+3) 1 (w - (k:ℂ)*η) lam * Column.rem ϕ η (k+l+3) (k+3) w lam := by
  have h1 := leg_two (ϕ := ϕ) (η := η) k l (w + (η + lam/2))
  have h2 := leg_two (ϕ := ϕ) (η := η) k l (w - (η + lam/2))
  unfold Column.rem Column.two
  rw [show k+l+3-(k+2) = l+1 by omega, show k+l+3-2 = k+l+1 by omega, show k+l+3-1 = k+l+2 by omega,
    show k+l+3-(k+3) = l by omega,
    show w + η + (η + lam/2) = w + (η + lam/2) + η by ring, show w + η - (η + lam/2) = w - (η + lam/2) + η by ring,
    show w - ((k+1:ℕ):ℂ)*η + (η + lam/2) = w + (η + lam/2) - ((k+1:ℕ):ℂ)*η by ring,
    show w - ((k+1:ℕ):ℂ)*η - (η + lam/2) = w - (η + lam/2) - ((k+1:ℕ):ℂ)*η by ring,
    show w - (k:ℂ)*η + (η + lam/2) = w + (η + lam/2) - (k:ℂ)*η by ring,
    show w - (k:ℂ)*η - (η + lam/2) = w - (η + lam/2) - (k:ℂ)*η by ring]
  have h3 := congrArg₂ (· * ·) h1 h2
  linear_combination h3

theorem rem_one (k l : ℕ) (w lam : ℂ) :
    Column.rem ϕ η (k+l+3) (k+1) (w + 2*η) lam * Column.rem ϕ η (k+l+3) 1 (w - ((k+2:ℕ):ℂ)*η) lam =
      Column.rem ϕ η (k+l+3) 1 (w - (k:ℂ)*η) lam * Column.rem ϕ η (k+l+3) (k+3) w lam *
        Column.two η (fun r => ϕ (r + ((l+3:ℕ):ℂ)*η) * ϕ (r - ((2*k+l+3:ℕ):ℂ)*η)) w lam := by
  have h1 := leg_one (ϕ := ϕ) (η := η) k l (w + (η + lam/2))
  have h2 := leg_one (ϕ := ϕ) (η := η) k l (w - (η + lam/2))
  unfold Column.rem Column.two
  rw [show k+l+3-(k+1) = l+2 by omega, show k+l+3-1 = k+l+2 by omega, show k+l+3-(k+3) = l by omega,
    show w + 2*η + (η + lam/2) = w + (η + lam/2) + 2*η by ring, show w + 2*η - (η + lam/2) = w - (η + lam/2) + 2*η by ring,
    show w - ((k+2:ℕ):ℂ)*η + (η + lam/2) = w + (η + lam/2) - ((k+2:ℕ):ℂ)*η by ring,
    show w - ((k+2:ℕ):ℂ)*η - (η + lam/2) = w - (η + lam/2) - ((k+2:ℕ):ℂ)*η by ring,
    show w - (k:ℂ)*η + (η + lam/2) = w + (η + lam/2) - (k:ℂ)*η by ring,
    show w - (k:ℂ)*η - (η + lam/2) = w - (η + lam/2) - (k:ℂ)*η by ring]
  have h3 := congrArg₂ (· * ·) h1 h2
  linear_combination h3

/-- If f v = e h for entire functions and v ≠ 0 at the zeros of e, then f/e is entire. -/
theorem entire_quot {f v e h : ℂ → ℂ} (hf : Differentiable ℂ f) (hv : Differentiable ℂ v) (he : Differentiable ℂ e)
    (hh : Differentiable ℂ h) (H : ∀ y, f y * v y = e y * h y) (hz : ∀ y, e y = 0 → v y ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, f y = g y * e y := by
  classical
  refine ⟨fun y => if e y = 0 then h y / v y else f y / e y, fun y => ?_, fun y => ?_⟩
  · by_cases h0 : e y = 0
    · have h1 := hz y h0
      refine ((hh y).div (hv y) h1).congr_of_eventuallyEq ?_
      filter_upwards [(hv y).continuousAt.eventually_ne h1] with u hu
      by_cases h2 : e u = 0
      · simp only [ite_eq_left h2, Pi.div_apply]
      · simp only [ite_eq_right h2, Pi.div_apply]
        rw [div_eq_div_iff h2 hu, H u]; ring
    · refine ((hf y).div (he y) h0).congr_of_eventuallyEq ?_
      filter_upwards [(he y).continuousAt.eventually_ne h0] with u hu
      simp only [ite_eq_right hu, Pi.div_apply]
  · by_cases h0 : e y = 0
    · have h1 := H y
      rw [h0, zero_mul] at h1
      rw [h0, mul_zero]
      exact (mul_eq_zero.1 h1).resolve_right (hz y h0)
    · simp only [ite_eq_right h0]
      rw [div_mul_cancel₀ _ h0]

theorem two_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (u lam : ℂ) : Differentiable ℂ fun y => Column.two η f (u - y) lam := by
  unfold Column.two
  exact (hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))

/-- **(3.22) from (3.24)**: let 𝒯_1 = v·∏Q*_{d-1}(r), and let 𝒯_2 be divisible by the factors of a pair of dimension d.  If v has
no zero at the zeros of the factors, then all 𝒯_D are divisible by the factors Q*_{d-D}(r) of the pair. -/
theorem reduced_all {q : ℕ → ℂ → ℂ} {v g₂ : ℂ → ℂ} {u lam : ℂ} {d : ℕ} (hϕ : Differentiable ℂ ϕ)
    (hq : ∀ D, Differentiable ℂ (q D)) (hv : Differentiable ℂ v) (hg : Differentiable ℂ g₂)
    (h1 : ∀ y, q 1 y = v y * Column.rem ϕ η d 1 (u - y) lam)
    (h2 : ∀ y, q 2 y = g₂ y * Column.rem ϕ η d 2 (u - y) lam)
    (hf : ∀ D : ℕ, 1 ≤ D → ∀ y, q D (y - η) * q 2 (y + ((D:ℂ) - 1)*η) =
      q (D+1) y * q 1 (y + ((D:ℂ) - 2)*η) + q (D-1) (y - 2*η) * q 1 (y + D*η))
    (hn : ∀ c, ∀ᶠ y in codiscrete ℂ, q 1 (y + c) ≠ 0)
    (hz : ∀ (k : ℕ) y, Column.rem ϕ η d (k+3) (u - y) lam = 0 → v (y + k*η) ≠ 0) (D : ℕ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, q (D+1) y = g y * Column.rem ϕ η d (D+1) (u - y) lam := by
  induction D using Nat.twoStepInduction with
  | zero => exact ⟨v, hv, h1⟩
  | one => exact ⟨g₂, hg, h2⟩
  | more k i1 i2 =>
    obtain ⟨g, hg1, hg2⟩ := i1
    obtain ⟨f, hf1, hf2⟩ := i2
    change ∀ y, q (k+2) y = f y * Column.rem ϕ η d (k+2) (u - y) lam at hf2
    change ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, q (k+3) y = g y * Column.rem ϕ η d (k+3) (u - y) lam
    rcases Nat.lt_or_ge d (k+3) with hd | hd
    · refine ⟨q (k+3), hq _, fun y => ?_⟩
      unfold Column.rem Column.two
      rw [show d - (k+3) = 0 by omega, Column.Qs_zero, Column.Qs_zero, mul_one, mul_one]
    · obtain ⟨l, rfl⟩ : ∃ l, d = k+l+3 := ⟨d-(k+3), by omega⟩
      set Φ : ℂ → ℂ := fun y => Column.two η (fun r => ϕ (r + ((l+3:ℕ):ℂ)*η) * ϕ (r - ((2*k+l+3:ℕ):ℂ)*η)) (u - y) lam with hΦ
      have hΦd : Differentiable ℂ Φ := two_diff ((hϕ.comp (by fun_prop)).mul (hϕ.comp (by fun_prop))) u lam
      have hE : ∀ l', Differentiable ℂ fun y => Column.rem ϕ η (k+l+3) l' (u - y) lam := fun l' =>
        two_diff (Column.Qs_diff hϕ _) u lam
      set h : ℂ → ℂ := fun y => f (y - η) * g₂ (y + ((k+1:ℕ):ℂ)*η) - g (y - 2*η) * v (y + ((k+2:ℕ):ℂ)*η) * Φ y with hh
      have hhd : Differentiable ℂ h :=
        ((hf1.comp (by fun_prop)).mul (hg.comp (by fun_prop))).sub
          (((hg1.comp (by fun_prop)).mul (hv.comp (by fun_prop))).mul hΦd)
      have key : ∀ y, q (k+3) y * v (y + k*η) = Column.rem ϕ η (k+l+3) (k+3) (u - y) lam * h y := by
        intro y
        have c1 : Continuous fun y => q (k+3) y * v (y + k*η) :=
          (hq _).continuous.mul (hv.continuous.comp (by fun_prop))
        have c2 : Continuous fun y => Column.rem ϕ η (k+l+3) (k+3) (u - y) lam * h y :=
          (hE _).continuous.mul hhd.continuous
        refine continuous_ext c1.continuousAt c2.continuousAt ?_
        filter_upwards [hn ((k:ℂ)*η)] with y hy
        have hr := hf (k+2) (by omega) y
        have e1 : y + (((k+2:ℕ):ℂ) - 1)*η = y + ((k+1:ℕ):ℂ)*η := by push_cast; ring
        have e2 : y + (((k+2:ℕ):ℂ) - 2)*η = y + (k:ℂ)*η := by push_cast; ring
        rw [e1, e2, show k+2-1 = k+1 by omega, hf2, h2, h1 (y + ((k+2:ℕ):ℂ)*η), hg2] at hr
        have e3 : u - (y - η) = u - y + η := by ring
        have e4 : u - (y + ((k+1:ℕ):ℂ)*η) = u - y - ((k+1:ℕ):ℂ)*η := by ring
        have e5 : u - (y - 2*η) = u - y + 2*η := by ring
        have e6 : u - (y + ((k+2:ℕ):ℂ)*η) = u - y - ((k+2:ℕ):ℂ)*η := by ring
        have e7 : u - (y + (k:ℂ)*η) = u - y - (k:ℂ)*η := by ring
        rw [e3, e4, e5, e6] at hr
        have r1 := rem_two (ϕ := ϕ) (η := η) k l (u - y) lam
        have r2 := rem_one (ϕ := ϕ) (η := η) k l (u - y) lam
        have hy2 := hy
        rw [h1, e7] at hy2 hr
        refine mul_right_cancel₀ (right_ne_zero_of_mul hy2) ?_
        rw [hh]
        change q (k+3) y * v (y + k*η) * _ = _ * (f (y - η) * g₂ (y + ((k+1:ℕ):ℂ)*η) -
          g (y - 2*η) * v (y + ((k+2:ℕ):ℂ)*η) * Φ y) * _
        rw [hΦ]
        linear_combination -hr + f (y - η) * g₂ (y + ((k+1:ℕ):ℂ)*η) * r1 - g (y - 2*η) * v (y + ((k+2:ℕ):ℂ)*η) * r2
      exact entire_quot (hq _) (hv.comp (by fun_prop)) (hE _) hhd key (hz k)

end Quotient

/-! ### Zeros and periods of the factors -/

section Factors
variable {η : ℂ}

theorem Qs_re (hη : η.re = 0) {l : ℕ} {w : ℂ} (h : Column.Qs Raw.phiH η l w = 0) : w.re = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
  by_contra h1
  refine Extra.off_axis (x := (w + ((l:ℂ) - 1 - 2 * (i:ℂ)) * η)/2) ?_ hi
  have e : ((l:ℂ) - 1 - 2 * (i:ℂ)) = (((l:ℝ) - 1 - 2 * (i:ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.div_ofNat_re, Complex.add_re, e, Complex.re_ofReal_mul, hη, mul_zero, add_zero]
  exact div_ne_zero h1 two_ne_zero

/-- The zeros of the factors of a pair are at a distance at most |λ|/2 from the line Re y = Re ζ. -/
theorem two_re (hη : η.re = 0) {l : ℕ} {w lam : ℂ} (h : Column.two η (Column.Qs Raw.phiH η l) w lam = 0) :
    |w.re| ≤ ‖lam‖/2 := by
  have h2 : |(lam/2).re| ≤ ‖lam‖/2 := by
    rw [Complex.div_ofNat_re, abs_div, abs_two]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm lam) zero_le_two
  rcases mul_eq_zero.1 h with h | h
  · have h1 := Qs_re hη h
    rw [Complex.add_re, Complex.add_re, hη, zero_add] at h1
    rwa [eq_neg_of_add_eq_zero_left h1, abs_neg]
  · have h1 := Qs_re hη h
    rw [Complex.sub_re, Complex.add_re, hη, zero_add] at h1
    rwa [sub_eq_zero.1 h1]

theorem phiH_shift (j : ℤ) (w : ℂ) : Raw.phiH (w + j * (2 * π * Complex.I)) = (-1:ℂ)^j * Raw.phiH w := by
  have h : Complex.cos (j * π) = (-1:ℂ)^j := by
    have h1 := congrArg (fun x : ℝ => (x:ℂ)) (Real.cos_int_mul_pi j)
    push_cast at h1; exact h1
  unfold Raw.phiH
  rw [show (w + j * (2 * π * Complex.I))/2 = w/2 + (j * π : ℂ) * Complex.I by ring, Complex.sinh_add, Complex.cosh_mul_I,
    Complex.sinh_mul_I, Complex.sin_int_mul_pi, h]
  ring

/-- The product of the factors of two sites has the period 2πi in the centre. -/
theorem Qs_pair (j : ℤ) (l : ℕ) (v w : ℂ) :
    Column.Qs Raw.phiH η l (v + j * (2 * π * Complex.I)) * Column.Qs Raw.phiH η l (w + j * (2 * π * Complex.I)) =
      Column.Qs Raw.phiH η l v * Column.Qs Raw.phiH η l w := by
  have h : ∀ w, Column.Qs Raw.phiH η l (w + j * (2 * π * Complex.I)) = ((-1:ℂ)^j)^l * Column.Qs Raw.phiH η l w := fun w => by
    unfold Column.Qs
    rw [Finset.prod_congr rfl fun i _ => by rw [add_right_comm, phiH_shift], Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range]
  have h1 : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_zpow]; norm_num
  rw [h, h, mul_mul_mul_comm, ← mul_pow, h1, one_pow, one_mul]

theorem two_shift (j : ℤ) (l : ℕ) (w lam : ℂ) : Column.two η (Column.Qs Raw.phiH η l) (w + j * (2 * π * Complex.I)) lam =
    Column.two η (Column.Qs Raw.phiH η l) w lam := by
  unfold Column.two
  rw [show w + j * (2 * π * Complex.I) + (η + lam/2) = w + (η + lam/2) + j * (2 * π * Complex.I) by ring,
    show w + j * (2 * π * Complex.I) - (η + lam/2) = w - (η + lam/2) + j * (2 * π * Complex.I) by ring, Qs_pair]

end Factors

/-! ### One extra pair: numbering -/

/-- The variables of the pairs in the order of `Extra.size`: the extra pair is the first one in `Fin.cons k fun _ => 1` and the
last one in `Extra.size n m`. -/
def lastFirst (n : ℕ) : (Fin (n+1) → ℂ) →L[ℂ] Variables (n+1) :=
  ContinuousLinearMap.pi fun i => Fin.lastCases (motive := fun _ => (Fin (n+1) → ℂ) →L[ℂ] ℂ) (ContinuousLinearMap.proj 0)
    (fun j => ContinuousLinearMap.proj j.succ) i

theorem lastFirst_last {n : ℕ} (lam : Fin (n+1) → ℂ) : lastFirst n lam (Fin.last n) = lam 0 := by
  change (Fin.lastCases (motive := fun _ => (Fin (n+1) → ℂ) →L[ℂ] ℂ) (ContinuousLinearMap.proj 0)
    (fun j => ContinuousLinearMap.proj j.succ) (Fin.last n)) lam = _
  rw [Fin.lastCases_last]; rfl

theorem lastFirst_castSucc {n : ℕ} (lam : Fin (n+1) → ℂ) (i : Fin n) : lastFirst n lam i.castSucc = lam i.succ := by
  change (Fin.lastCases (motive := fun _ => (Fin (n+1) → ℂ) →L[ℂ] ℂ) (ContinuousLinearMap.proj 0)
    (fun j => ContinuousLinearMap.proj j.succ) i.castSucc) lam = _
  rw [Fin.lastCases_castSucc]; rfl

theorem size_last (n m : ℕ) : Extra.size n m (Fin.last n) = m := ite_eq_left rfl
theorem size_castSucc (n m : ℕ) (i : Fin n) : Extra.size n m i.castSucc = 1 := ite_eq_right (Fin.castSucc_ne_last i)
theorem center_last (n : ℕ) (u : ℂ) : Extra.center n u (Fin.last n) = u := ite_eq_left rfl
theorem center_castSucc (n : ℕ) (u : ℂ) (i : Fin n) : Extra.center n u i.castSucc = 0 := ite_eq_right (Fin.castSucc_ne_last i)

/-- A product over the pairs of the column with one extra pair, in both orders. -/
theorem extra_prod {n m k : ℕ} {u : ℂ} {x₀ : ℝ} (F : ℕ → ℂ → ℂ → ℂ) (G : ℕ → ℝ → ℂ → ℂ) (lam : Fin (n+1) → ℂ)
    (h0 : G k x₀ (lam 0) = F m u (lam 0)) (h1 : ∀ c, G 1 0 c = F 1 0 c) :
    ∏ ν, G ((Fin.cons k fun _ => 1 : Fin (n+1) → ℕ) ν) ((Fin.cons x₀ fun _ => 0 : Fin (n+1) → ℝ) ν) (lam ν) =
      ∏ i, F (Extra.size n m i) (Extra.center n u i) (lastFirst n lam i) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, size_last, center_last, lastFirst_last, mul_comm]
  simp only [Fin.cons_zero, Fin.cons_succ, size_castSucc, center_castSucc, lastFirst_castSucc]
  rw [h0, Finset.prod_congr rfl fun i _ => h1 (lam i.succ)]

/-! ### (3.20)-(3.23), (4.29) for one extra pair -/

section Extra
variable {a : Angle} {α : ℝ} {J k m n : ℕ} {z x₀ : ℝ} {u : ℂ}

theorem ext_split (η : ℂ) (l : ℕ → ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    ∏ i, Column.two η (Column.Qs Raw.phiH η (l (Extra.size n m i))) (Extra.center n u i - y) (lastFirst n lam i) =
      (∏ i : Fin n, Column.two η (Column.Qs Raw.phiH η (l 1)) (0 - y) (lam i.succ)) *
        Column.two η (Column.Qs Raw.phiH η (l m)) (u - y) (lam 0) := by
  rw [Fin.prod_univ_castSucc, size_last, center_last, lastFirst_last]
  simp only [size_castSucc, center_castSucc, lastFirst_castSucc]

theorem remS_extra {η : ℂ} (hη : Plane.etaP α = η) (hd : Plane.Src.dimD α k = m+1) {j : ℤ}
    (hu : (x₀:ℂ) + Plane.phD α k * Complex.I = u + j * (2 * π * Complex.I)) (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    Plane.remS α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) D lam y =
      (∏ i : Fin n, Column.rem Raw.phiH η 2 D (0 - y) (lam i.succ)) * Column.rem Raw.phiH η (m+1) D (u - y) (lam 0) := by
  unfold Plane.remS
  rw [Fin.prod_univ_succ, mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · change Column.rem Raw.phiH (Plane.etaP α) (Plane.Src.dimD α 1) D (((0:ℝ):ℂ) + Plane.phD α 1 * Complex.I - y) (lam i.succ) = _
    rw [dimD_two, (Plane.Src.thermal_row α).2, hη]
    refine congrArg (fun w => Column.rem Raw.phiH η 2 D w (lam i.succ)) ?_
    push_cast; ring
  · change Column.rem Raw.phiH (Plane.etaP α) (Plane.Src.dimD α k) D ((x₀:ℂ) + Plane.phD α k * Complex.I - y) (lam 0) = _
    rw [hη, hd, hu, show u + j * (2 * π * Complex.I) - y = u - y + j * (2 * π * Complex.I) by ring]
    exact two_shift j _ _ _

variable (A : Extra.Line n m a z u)

/-- 𝒯_D(λ; y) for the pair of dimension m + 1 at u with the displacement λ_1 and n temperature pairs with the displacements
λ_2, …, λ_{n+1}. -/
def extT (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) : ℂ := A.q D y (lastFirst n lam)

/-- The reduced eigenvalues of (3.22): the trace in (3.20) for D = 2, and the quotient of 𝒯_D and the factors for D ≠ 2 wherever
it is entire. -/
def extR (α : ℝ) (k : ℕ) (x₀ : ℝ) (D : ℕ) (lam : Fin (n+1) → ℂ) : ℂ → ℂ :=
  open scoped Classical in
  if D = 2 then raw2 A (lastFirst n lam)
  else if h : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, extT A D lam y =
      g y * Plane.remS α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) D lam y then h.choose else 0

theorem extT_one {lam : Fin (n+1) → ℂ} (h : (A.siteFrame (lastFirst n lam)).Line (Q.hyperbolic a.t) z) (y : ℂ) :
    extT A 1 lam y = (∏ i : Fin n, Column.two a.η (Column.Qs Raw.phiH a.η 1) (0 - y) (lam i.succ)) *
      Column.two a.η (Column.Qs Raw.phiH a.η m) (u - y) (lam 0) :=
  (line_one A h y).trans (ext_split a.η id lam y)

theorem extT_one' {lam : Fin (n+1) → ℂ} (h : (A.siteFrame (lastFirst n lam)).Line (Q.hyperbolic a.t) z) (y : ℂ) :
    extT A 1 lam y = (∏ i : Fin n, Column.two a.η (Column.Qs Raw.phiH a.η 1) (0 - y) (lam i.succ)) *
      Column.rem Raw.phiH a.η (m+1) 1 (u - y) (lam 0) := by
  unfold Column.rem
  rw [Nat.add_sub_cancel]
  exact extT_one A h y

theorem extT_two (hm : 0 < m) (lam : Fin (n+1) → ℂ) (y : ℂ) : extT A 2 lam y = raw2 A (lastFirst n lam) y *
    Column.two a.η (Column.Qs Raw.phiH a.η (m-1)) (u - y) (lam 0) := by
  have h := (line_two A (Extra.positive n hm) (lastFirst n lam) y).trans
    (congrArg (raw2 A (lastFirst n lam) y * ·) (ext_split a.η (· - 1) lam y))
  refine h.trans ?_
  congr 1
  rw [Finset.prod_eq_one, one_mul]
  intro i _
  unfold Column.two
  rw [Nat.sub_self, Column.Qs_zero, Column.Qs_zero, one_mul]

theorem angle_re (a : Angle) : a.η.re = 0 := by simp [Angle.η]

theorem extT_rem (hm : 0 < m) (lam : Fin (n+1) → ℂ) (y : ℂ) : extT A 2 lam y = raw2 A (lastFirst n lam) y *
    Column.rem Raw.phiH a.η (m+1) 2 (u - y) (lam 0) := by
  refine (extT_two A hm lam y).trans ?_
  unfold Column.rem
  rw [show m + 1 - 2 = m - 1 by omega]

/-- (3.24) for the column with one extra pair. -/
theorem extT_forward {lam : Fin (n+1) → ℂ} (h : (A.siteFrame (lastFirst n lam)).Line (Q.hyperbolic a.t) z) (D : ℕ)
    (hD : 1 ≤ D) (y : ℂ) : extT A D lam (y - a.η) * extT A 2 lam (y + ((D:ℂ) - 1) * a.η) =
      extT A (D+1) lam y * extT A 1 lam (y + ((D:ℂ) - 2) * a.η) + extT A (D-1) lam (y - 2 * a.η) * extT A 1 lam (y + D * a.η) :=
  h.forward (Physical.sinh a.t) a.nonzero D hD y

theorem extT_ne {lam : Fin (n+1) → ℂ} (h : (A.siteFrame (lastFirst n lam)).Line (Q.hyperbolic a.t) z) (c : ℂ) :
    ∀ᶠ y in codiscrete ℂ, extT A 1 lam (y + c) ≠ 0 := by
  filter_upwards [vacuum_nonzero (W := Q.hyperbolic a.t) a.nonzero (A.siteFrame (lastFirst n lam)).ξ
    (A.siteFrame (lastFirst n lam)).a (-c)] with y hy
  have := h.one (y + c)
  rw [sub_neg_eq_add] at hy
  exact fun h0 => hy (this.symm.trans h0)

/-- The zeros of the factors of the extra pair are near Re y = Re ζ ≠ 0, those of the factors of the temperature pairs near
Re y = 0. -/
theorem ext_disjoint {η : ℂ} (hη : η.re = 0) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < |u.re|) {l l' r : ℕ} {y : ℂ}
    (h2 : Column.two η (Column.Qs Raw.phiH η l) (u - y) (lam 0) = 0) :
    (∏ i : Fin n, Column.two η (Column.Qs Raw.phiH η l') (0 - (y + r * η)) (lam i.succ)) ≠ 0 := fun h3 => by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
  have h4 := two_re hη h2
  have h5 := two_re hη hi
  have h6 := norm_le_pi_norm lam 0
  have h7 := norm_le_pi_norm lam i.succ
  have e1 : (0 - (y + r * η)).re = -y.re := by
    rw [Complex.sub_re, Complex.add_re, Complex.zero_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, hη]; ring
  rw [Complex.sub_re] at h4
  rw [e1, abs_neg] at h5
  have h8 := abs_add_le (u.re - y.re) y.re
  rw [sub_add_cancel] at h8
  linarith

theorem phiH_diff : Differentiable ℂ Raw.phiH := by unfold Raw.phiH; fun_prop

/-- **The quotient (3.22) is entire** for small displacements. -/
theorem ext_quotient (hm : 0 < m) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < |u.re|)
    (h : (A.siteFrame (lastFirst n lam)).Line (Q.hyperbolic a.t) z) (D : ℕ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ y, extT A (D+1) lam y = g y * Column.rem Raw.phiH a.η (m+1) (D+1) (u - y) (lam 0) := by
  have h2 : ∀ D, Differentiable ℂ (extT A D lam) := fun D => line_diff A D _
  have h3 : Differentiable ℂ fun y => ∏ i : Fin n, Column.two a.η (Column.Qs Raw.phiH a.η 1) (0 - y) (lam i.succ) :=
    Differentiable.fun_finsetProd fun i _ => two_diff (Column.Qs_diff phiH_diff 1) 0 (lam i.succ)
  have h4 := raw2_diff A (lastFirst n lam)
  have h5 := extT_one' A h
  have h6 := extT_rem A hm lam
  have h7 := extT_forward A h
  have h8 := extT_ne A h
  have h9 : ∀ (r : ℕ) y, Column.rem Raw.phiH a.η (m+1) (r+3) (u - y) (lam 0) = 0 →
      (∏ i : Fin n, Column.two a.η (Column.Qs Raw.phiH a.η 1) (0 - (y + r * a.η)) (lam i.succ)) ≠ 0 :=
    fun r y h0 => ext_disjoint (angle_re a) hl h0
  generalize extT A = T at h2 h5 h6 h7 h8 ⊢
  exact reduced_all (q := fun D => T D lam) phiH_diff h2 h3 h4 h5 h6 h7 h8 h9 D

end Extra

#print axioms ext_quotient
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraPair
end
