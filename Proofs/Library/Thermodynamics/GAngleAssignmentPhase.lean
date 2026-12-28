import XXZ.PhaseFourGAngleAssignmentGeometry
import XXZ.PhaseFourGAngleAssignmentDiscs

/-! Step 70, step70_assignment.md (2). The phase derivative in the
limit is positive and continuous for each actual row. Uniform convergence
on a compact interval therefore gives fixed lower and upper bounds. -/
noncomputable section
open Real Set Filter
namespace XXZ.Step70.Angles.Contour.Extension

variable {α l M : ℝ}

def phaseDensity (t : Extension α) (x : ℝ) :=
  2*((t.u:ℝ)+t.v)/t.v *
    (densityKernel t.A x / t.u - densityKernel (t.A-2*t.B) x / ((t.u:ℝ)+2*t.v))

theorem phaseDensity_eq (t : Extension α) (x : ℝ) :
    phaseDensity t x =
      (((t.u:ℝ)+t.v)/t.v)^2 * stringDensity t.u t.v t.A t.B x := by
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  rw [phaseDensity,stringDensity]
  field_simp

theorem atRow_invariant (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    let t := atRow hα hi j
    t.u*t.B + t.v*t.A = 1 := by
  have hp := (state α j).invariant α
  rcases lt_or_gt_of_ne ((state α j).no_tie hi) with h|h
  · simp only [atRow,ofPair,dite_eq_right (not_lt.mpr h.le)]
    rw [add_comm]
    exact hp
  · simpa only [atRow,ofPair,dite_eq_left h] using hp

theorem atRow_larger (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    (atRow hα hi j).A = (state α j).larger α := by
  rcases lt_or_gt_of_ne ((state α j).no_tie hi) with h|h
  · simp [atRow,ofPair,Pair.larger,not_lt.mpr h.le,max_eq_right h.le]
  · simp [atRow,ofPair,Pair.larger,h,max_eq_left h.le]

theorem phaseDensity_pos (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) (x : ℝ) :
    0 < (atRow hα hi j).phaseDensity x := by
  let t := atRow hα hi j
  have hp : 0 < stringDensity t.u t.v t.A t.B x :=
    stringDensity_pos t.hu t.hv t.upper t.lower t.order (atRow_invariant hα hi j) x
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  rw [phaseDensity_eq]
  exact mul_pos (by change 0 < (((t.u:ℝ)+t.v)/t.v)^2; positivity) hp

theorem gap_lt (t : Extension α) : |t.A-2*t.B| < t.A :=
  abs_lt.mpr ⟨by linarith [t.order],by linarith [t.lower]⟩

private theorem kernel_continuous {A : ℝ} (h : |A| < 1) :
    Continuous (densityKernel A) := by
  unfold densityKernel
  exact continuous_const.div (continuous_const.mul (continuous_cosh.add continuous_const))
    (fun x => (mul_pos (by positivity : (0:ℝ)< 2*π) (densityKernel_denom h x)).ne')

theorem phaseDensity_continuous (t : Extension α) : Continuous t.phaseDensity := by
  have hA := kernel_continuous (show |t.A| < 1 by
    rw [abs_of_pos (t.lower.trans t.order)]
    exact t.upper)
  have hB := kernel_continuous (t.gap_lt.trans t.upper)
  unfold phaseDensity
  exact continuous_const.mul ((hA.div_const _).sub (hB.div_const _))

theorem phaseDerivative_bounds (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ)
    (hl : l ≤ M) {f : ℕ → ℝ → ℝ}
    (hf : TendstoUniformlyOn (fun n => deriv (f n)) (atRow hα hi j).phaseDensity atTop (Icc l M)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n in atTop, ∀ x ∈ Icc l M, c < deriv (f n) x ∧ deriv (f n) x ≤ C := by
  let g := (atRow hα hi j).phaseDensity
  have hp (x : ℝ) : 0 < g x := phaseDensity_pos hα hi j x
  have hc : ContinuousOn g (Icc l M) := (phaseDensity_continuous _).continuousOn
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl) hc
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hl) hc
  have hd : 0 < g a/2 := half_pos (hp _)
  refine ⟨g a/2,g b+g a/2,hd,add_pos (hp _) hd,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (g a/2) hd] with n hn x hx
  have he : dist (g x) (deriv (f n) x) < g a/2 := hn x hx
  rw [Real.dist_eq,abs_lt] at he
  have hu : g a ≤ g x := ha hx
  have hv : g x ≤ g b := hb hx
  constructor <;> linarith

end XXZ.Step70.Angles.Contour.Extension

end

/-! Step 70, step70_assignment.md §5. After clearing denominators
the relation d P_i = e P_j gives a polynomial equation in cosh x.
Evaluate at the first pole of the row with the larger remainder. -/
noncomputable section
open Real Set Polynomial
namespace XXZ.Step70.Angles.Contour.Extension

variable {α A B : ℝ}

def linearFactor (A : ℝ) : ℝ[X] := X + C (cos (π*A))

def phaseDenominator (t : Extension α) :=
  linearFactor t.A * linearFactor (t.A-2*t.B)

def phaseNumerator (t : Extension α) :=
  C (2*((t.u:ℝ)+t.v)/t.v) *
    (C (sin (π*t.A)/(2*π)/t.u) * linearFactor (t.A-2*t.B)
      - C (sin (π*(t.A-2*t.B))/(2*π)/((t.u:ℝ)+2*t.v)) * linearFactor t.A)

def phasePolynomial (t s : Extension α) (d e : ℝ) :=
  C d * t.phaseNumerator * s.phaseDenominator -
    C e * s.phaseNumerator * t.phaseDenominator

theorem eval_linearFactor (A y : ℝ) : (linearFactor A).eval y = y+cos (π*A) := by
  simp [linearFactor]

theorem eval_linearFactor_self (A : ℝ) : (linearFactor A).eval (-cos (π*A)) = 0 := by
  simp [eval_linearFactor]

theorem eval_linearFactor_pos (hA : A < 1) (hB : |B| < A) :
    0 < (linearFactor B).eval (-cos (π*A)) := by
  have hab : |π*B| < π*A := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_lt_mul_of_pos_left hB pi_pos
  have h := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (mul_lt_of_lt_one_right pi_pos hA).le hab
  rw [cos_abs] at h
  rw [eval_linearFactor]
  linarith

theorem phaseNumerator_pos (t : Extension α) :
    0 < t.phaseNumerator.eval (-cos (π*t.A)) := by
  have h1 := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (t.lower.trans t.order))
    (mul_lt_of_lt_one_right pi_pos t.upper)
  have h2 := eval_linearFactor_pos t.upper t.gap_lt
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  simp only [phaseNumerator,eval_mul,eval_C,eval_sub,eval_linearFactor_self,mul_zero,sub_zero]
  positivity

theorem phaseDenominator_pos {t s : Extension α} (h : s.A < t.A) :
    0 < s.phaseDenominator.eval (-cos (π*t.A)) := by
  rw [phaseDenominator,eval_mul]
  exact mul_pos (eval_linearFactor_pos t.upper (by rw [abs_of_pos (s.lower.trans s.order)]; exact h))
    (eval_linearFactor_pos t.upper (s.gap_lt.trans h))

theorem phasePolynomial_ne {t s : Extension α} (h : s.A < t.A) {d : ℝ} (hd : d ≠ 0) (e : ℝ) :
    phasePolynomial t s d e ≠ 0 := by
  have ht : t.phaseDenominator.eval (-cos (π*t.A)) = 0 := by
    rw [phaseDenominator,eval_mul,eval_linearFactor_self,zero_mul]
  intro he
  have hm := congrArg (Polynomial.eval (-cos (π*t.A))) he
  simp only [phasePolynomial,eval_sub,eval_mul,eval_C,ht,mul_zero,sub_zero,eval_zero] at hm
  exact mul_ne_zero (mul_ne_zero hd (phaseNumerator_pos t).ne') (phaseDenominator_pos h).ne' hm

theorem phaseDensity_cross (t : Extension α) (x : ℝ) :
    t.phaseDensity x * t.phaseDenominator.eval (cosh x) = t.phaseNumerator.eval (cosh x) := by
  have hA := densityKernel_denom
    (show |t.A| < 1 by rw [abs_of_pos (t.lower.trans t.order)]; exact t.upper) x
  have hB := densityKernel_denom (t.gap_lt.trans t.upper) x
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  simp only [phaseDensity,phaseDenominator,phaseNumerator,eval_mul,eval_C,eval_sub,
    eval_linearFactor,densityKernel,div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem phasePolynomial_root {t s : Extension α} {x d e : ℝ}
    (h : d*t.phaseDensity x = e*s.phaseDensity x) :
    (phasePolynomial t s d e).IsRoot (cosh x) := by
  simp only [Polynomial.IsRoot,phasePolynomial,eval_sub,eval_mul,eval_C,
    ← phaseDensity_cross]
  linear_combination
    t.phaseDenominator.eval (cosh x) * s.phaseDenominator.eval (cosh x) * h

end XXZ.Step70.Angles.Contour.Extension

end

/-! Step 70, step70_assignment.md §5. For distinct output rows
there are only finitely many exact equalities d P_i = e P_j on the
positive real axis for finitely many prescribed nonzero integers d,e. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Contour.Extension

variable {α d e : ℝ}

theorem finite_phase_level {t s : Extension α} (h : s.A < t.A) (hd : d ≠ 0) (e : ℝ) :
    {x : ℝ | 0 ≤ x ∧ d*t.phaseDensity x = e*s.phaseDensity x}.Finite := by
  refine Set.Finite.of_injOn (f:=cosh) ?_ ?_
    (Polynomial.finite_setOfPred_isRoot (phasePolynomial_ne h hd e))
  · intro x hx
    exact phasePolynomial_root hx.2
  · exact cosh_injOn.mono (fun _ h => h.1)

theorem finite_atRow_level (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {j k : ℕ} (hne : j ≠ k) (hd : d ≠ 0) (he : e ≠ 0) :
    {x : ℝ | 0 ≤ x ∧ d*(atRow hα hi j).phaseDensity x =
        e*(atRow hα hi k).phaseDensity x}.Finite := by
  rcases lt_or_gt_of_ne hne with hj|hj
  · exact finite_phase_level
      (by rw [atRow_larger,atRow_larger]; exact larger_strictAnti hα hi hj) hd e
  · have h : (atRow hα hi j).A < (atRow hα hi k).A := by
      rw [atRow_larger,atRow_larger]
      exact larger_strictAnti hα hi hj
    exact (finite_phase_level h he d).subset (fun _ hx => ⟨hx.1,hx.2.symm⟩)

def phaseEqualities (t s : Extension α) (D : Finset (ℤ × ℤ)) :=
  ⋃ p ∈ D, {x : ℝ | 0 ≤ x ∧ (p.1:ℝ)*t.phaseDensity x = (p.2:ℝ)*s.phaseDensity x}

theorem finite_phaseEqualities (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {j k : ℕ} (hne : j ≠ k) {D : Finset (ℤ × ℤ)}
    (hD : ∀ p ∈ D, p.1 ≠ 0) :
    (phaseEqualities (atRow hα hi j) (atRow hα hi k) D).Finite := by
  apply D.finite_toSet.biUnion
  intro p hp
  have hd : (p.1:ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hD p hp)
  by_cases he : (p.2:ℝ) = 0
  · refine Set.finite_empty.subset ?_
    intro x hx
    have hu := hx.2
    rw [he,zero_mul] at hu
    exact False.elim (mul_ne_zero hd (phaseDensity_pos hα hi j x).ne' hu)
  · exact finite_atRow_level hα hi hne hd he

theorem away_phaseEqualities (t s : Extension α) {D : Finset (ℤ × ℤ)} {K : Set ℝ}
    (hk : IsCompact K) (hp : K ⊆ Ici 0) (hne : Disjoint K (phaseEqualities t s D)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ D, ∀ x ∈ K,
      δ ≤ |(p.1:ℝ)*t.phaseDensity x - (p.2:ℝ)*s.phaseDensity x| := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,fun _ _ _ hm => False.elim (by simp [h] at hm)⟩
  induction D using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert p D _ ih =>
    have hi : Disjoint K (phaseEqualities t s D) := by
      refine hne.mono_right ?_
      rintro x hx
      obtain ⟨q,hq,hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨q,Finset.mem_insert_of_mem hq,hx⟩
    obtain ⟨δ,hδ,hd⟩ := ih hi
    let f x := |(p.1:ℝ)*t.phaseDensity x - (p.2:ℝ)*s.phaseDensity x|
    have hc : Continuous f := ((t.phaseDensity_continuous.const_mul _).sub
      (s.phaseDensity_continuous.const_mul _)).abs
    obtain ⟨a,ha,hmin⟩ := hk.exists_isMinOn h hc.continuousOn
    have hf : 0 < f a := by
      refine abs_pos.mpr (sub_ne_zero.mpr fun he => ?_)
      exact Set.disjoint_left.mp hne ha
        (mem_iUnion₂.mpr ⟨p,Finset.mem_insert_self _ _,hp ha,he⟩)
    refine ⟨min δ (f a),lt_min hδ hf,?_⟩
    intro q hq x hx
    rcases Finset.mem_insert.mp hq with rfl|hu
    · exact (min_le_right _ _).trans (hmin hx)
    · exact (min_le_left _ _).trans (hd _ hu _ hx)

end XXZ.Step70.Angles.Contour.Extension

end
