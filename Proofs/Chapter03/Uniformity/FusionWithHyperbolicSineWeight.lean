import AFJoint
import Bridge.StepsColLine

/- Proposition 3.10(v), configuration (II).  The calculation follows
Bridge.ExtraFusion.line_degree, using the PairLine at a real angle in
place of the eigenline indexed by a rational angle. -/
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1900000
noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose StringsIX.QtmClose.Expansion
open Distinct.ColumnTrace XXZ.Bethe
open AxisPair ExtraAxis
open ExtraPair (lastFirst)
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open Product (PassNorm.Admissible)
local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

variable {W : Q.Weights} {n m : ℕ} {z t : ℝ} {u : ℂ}

theorem extra_period (A : PairLine W n m z u) {c : ℂ}
    (hc : ∀ v, W.s (v - c) = - W.s v) (D : ℕ) (lam : Variables (n+1)) :
    Function.Periodic (extraT A D lam) (2*c) := by
  intro y
  match D with
  | 0 => exact (Frame.zero _ _ _ _).trans (Frame.zero _ _ _ _).symm
  | r+1 =>
    have h := column_flip hc z (extraB A lam).ξ (extraB A lam).a r y
      (extraB A lam).w (extraB A lam).x
    rw [show (extraB A lam).a.length = 2 * mass (Extra.size n m) from ExtraPair.line_length,
      pow_mul, neg_one_sq, one_pow, one_mul] at h
    exact (Frame.succ _ W z r _).trans (h.trans (Frame.succ _ W z r _).symm)

theorem extra_period_sin (A : PairLine (Q.trigonometric t) n m z u)
    (D : ℕ) (lam : Variables (n+1)) :
    Function.Periodic (extraT A D lam) (2 * (π : ℂ)) :=
  extra_period A (c := π) Complex.sin_sub_pi D lam

theorem extra_period_sinh (A : PairLine (Q.hyperbolic t) n m z u)
    (D : ℕ) (lam : Variables (n+1)) :
    Function.Periodic (extraT A D lam) (2 * π * Complex.I) := by
  rw [mul_assoc]
  exact extra_period A (c := π * Complex.I) sinh_flip D lam

theorem extra_period_rational (A : PairLine (Q.hyperbolic t) n m z u)
    {p s : ℕ} (ht : s*t = π*p) (D : ℕ) (lam : Variables (n+1)) :
    Function.Periodic (extraT A D lam) (2 * s * (Q.hyperbolic t).η) := by
  have he : 2 * (s : ℂ) * (Q.hyperbolic t).η = p * (2 * π * Complex.I) := by
    change 2 * (s : ℂ) * (Complex.I * t) = _
    rw [show 2 * (s : ℂ) * (Complex.I * t) = 2 * ((s*t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, ht]
    push_cast
    ring
  rw [he]
  exact (extra_period_sinh A D lam).nat_mul p

/-- The coefficients at 2(n+m) and -2(n+m) are constant on U.
The factors exp(∓m u) come from the two sites of the test pair. -/
def ExtraLaurent (A : PairLine (Q.hyperbolic t) n m z u) (U : Set (Variables (n+1))) (D : ℕ) : Prop :=
  ∃ (κ κ' : ℂ) (C : ℤ → Variables (n+1) → ℂ), (∀ j, ContinuousAt (C j) 0) ∧
    (∀ j, j ∉ Finset.Icc (-(2*(n+m):ℕ):ℤ) (2*(n+m):ℕ) → ∀ lam, C j lam = 0) ∧
    ∀ lam ∈ U, C (2*(n+m):ℕ) lam = κ * Complex.exp (-(m*u)) ∧
      C (-(2*(n+m):ℕ)) lam = κ' * Complex.exp (m*u) ∧
      ∀ y, extraT A D lam y = ∑ j ∈ Finset.Icc (-(2*(n+m):ℕ):ℤ) (2*(n+m):ℕ),
        C j lam * Complex.exp (j*y/2)

theorem extra_laurent (A : PairLine (Q.hyperbolic t) n m z u)
    {U : Set (Variables (n+1))} (hn : ∀ lam ∈ U, (extraB A lam).w (extraB A lam).x = 1)
    {D : ℕ} (hD : 1 ≤ D) : ExtraLaurent A U D := by
  obtain ⟨r, rfl⟩ : ∃ r, D = r+1 := ⟨D-1, by omega⟩
  let d := Extra.size n m
  let η := (Q.hyperbolic t).η
  let ζ := Extra.center n u
  have hξ : ∀ i, ContinuousAt (fun b : Variables (n+1) =>
      expand (mult d) η (centers η ζ b) i) 0 := fun i =>
    (centers_analytic η ζ 0 i.1).continuousAt.add continuousAt_const
  have hw : ∀ x, ContinuousAt (fun b : Variables (n+1) => lift (mult d) (A.w b) x) 0 := fun x =>
    ((analyticAt_pi_iff.1 A.analytic) (coords (mult d) x)).continuousAt
  obtain ⟨κ, κ', C, hC, hcut, hp, hm, he⟩ :=
    column_lau (t := t) (z := z) hξ hw r (blocks (mult d) (pairs (n+1))) (unpack (mult d) (distinguished d))
  have hlen : (blocks (mult d) (pairs (n+1))).length = 2 * (n+m) := by
    rw [ExtraPair.line_length, show mass d = n+m from Extra.mass_eq n m]
  rw [hlen] at hcut hp hm he
  have hsum (b : Variables (n+1)) :
      ((blocks (mult d) (pairs (n+1))).map (expand (mult d) η (centers η ζ b))).sum / 2 = m*u := by
    rw [ExtraPair.expand_sum, Fin.sum_univ_castSucc]
    simp only [d, ζ, AxisPair.center_cast, AxisPair.center_last, AxisPair.size_last, mul_zero,
      Finset.sum_const_zero, zero_add]
    ring
  have hx (lam) (hl : lam ∈ U) :
      lift (mult d) (A.w (lastFirst n lam)) (unpack (mult d) (distinguished d)) = 1 := hn lam hl
  refine ⟨κ, κ', fun j lam => C j (lastFirst n lam), ?_, fun j hj lam => hcut j hj _,
    fun lam hl => ⟨?_, ?_, fun y => ?_⟩⟩
  · intro j
    have h0 : lastFirst n (0 : Variables (n+1)) = 0 := map_zero _
    have hj := hC j
    rw [← h0] at hj
    exact hj.comp (lastFirst n).continuous.continuousAt
  · beta_reduce
    rw [hp]
    beta_reduce
    rw [hsum, hx lam hl, mul_one]
  · beta_reduce
    rw [hm]
    beta_reduce
    rw [hsum, hx lam hl, mul_one]
  · exact (Frame.succ (extraB A lam) _ z r y).trans (he (lastFirst n lam) y)

/-- All real angles satisfying the test-pair conditions of Proposition 3.9.
The same displacement neighbourhood works for every auxiliary dimension. -/
theorem column_sinh_test {M : ℕ} {phaseBit : Bool} (hu : u.re ≠ 0)
    (ha : PassNorm.Admissible (M+1) phaseBit t (u.im - Line.phase phaseBit)) (z : ℝ) (n : ℕ) :
    Nonempty (PairLine (Q.hyperbolic t) n (M+1) z u) ∧
      ∀ A : PairLine (Q.hyperbolic t) n (M+1) z u, Leading A ∧ ∃ U,
        ColFusion (Q.hyperbolic t) z (extraK n (M+1)) (extraC n u) U
          (extraB A) (extraT A) (extraR A) (extraTr A) (fun lam => A.value (lastFirst n lam)) ∧
        JointReduced U (extraR A) ∧
        ∀ D, 1 ≤ D → ExtraLaurent A U D ∧
          ∀ lam, Function.Periodic (extraT A D lam) (2 * π * Complex.I) := by
  obtain ⟨hA, hlead⟩ := lead_sinh hu ha z n
  refine ⟨hA, fun A => ⟨hlead A, ?_⟩⟩
  obtain ⟨U, hf, _⟩ := (hlead A).fusion
  have hw := eta_sinh_ne (PairCol.interior_of (eta_sinh t) ha)
  obtain ⟨V, hV, hs, hj⟩ := extra_joint (Physical.sinh t) hw (Nat.le_add_left 1 M) A hf
  exact ⟨V, hf.mono hV hs, hj, fun D hD =>
    ⟨extra_laurent A (fun lam hl => (hf.eigen lam (hs hl)).1) hD, extra_period_sinh A D⟩⟩

#print axioms column_sinh_test
#print axioms extra_period_sin
#print axioms extra_period_rational
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
