import XXZ.PhaseFourGAngleTransform

/-! Step 69, step69_sum_alt.md §6. Write the correction in (11)
as Fᵢ − coth((A+B)z) Tᵢ². With (13), the two coefficients divided
by four are max(1/u−1/v,0)² and max(1/v−1/u,0)². This lets us combine
(11) and (12) in one identity, including the last equal pair. -/
noncomputable section
open Real
namespace XXZ.Step70.Angles

def angleCoth (x : ℝ) := cosh x / sinh x

def adjCoeff (u v : ℕ) : ℝ := 1 / (u:ℝ) - 1 / ((u:ℝ)+v)
def adjExcess (u v : ℕ) : ℝ := max (1 / (u:ℝ) - 1 / (v:ℝ)) 0 ^ 2

def adjSquare (u v : ℕ) (x y : ℝ) :=
  (2 * adjCoeff u v * sinh x ^ 2 - 2 * adjCoeff v u * sinh y ^ 2) ^ 2

def adjCorrection (u v : ℕ) (x y : ℝ) :=
  4 * (adjExcess u v * sinh x ^ 2 + adjExcess v u * sinh y ^ 2) *
    sinh x * sinh y / sinh (x+y)

variable {u v : ℕ} {x y : ℝ}

theorem adjCoeff_eq (hu : 0 < u) (hv : 0 < v) :
    2 * adjCoeff u v = 2 * (v:ℝ) / (u * ((u:ℝ)+v)) := by
  unfold adjCoeff
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  field_simp
  ring

theorem adjSquare_swap (u v : ℕ) (x y : ℝ) :
    adjSquare u v x y = adjSquare v u y x := by
  unfold adjSquare
  ring

theorem adjCorrection_swap (u v : ℕ) (x y : ℝ) :
    adjCorrection u v x y = adjCorrection v u y x := by
  unfold adjCorrection
  rw [add_comm x y]
  ring

theorem adjExcess_add (u v : ℕ) :
    adjExcess u v + adjExcess v u = (adjCoeff u v - adjCoeff v u)^2 := by
  unfold adjExcess adjCoeff
  rw [add_comm (v:ℝ) u]
  rcases le_total (1/(u:ℝ)) (1/(v:ℝ)) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

theorem adjCorrection_next (hv : 0 < v) (u : ℕ) (x y : ℝ) :
    adjCorrection (u+v) v (x-y) y =
    4 * adjCoeff v u ^ 2 * sinh y ^ 3 * sinh (x-y) / sinh x := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hl := one_div_le_one_div_of_le hv' (le_add_of_nonneg_left (Nat.cast_nonneg u))
  simp only [adjCorrection,adjExcess,adjCoeff,Nat.cast_add,sub_add_cancel,
    add_comm (v:ℝ) u,max_eq_right (sub_nonpos.mpr hl),max_eq_left (sub_nonneg.mpr hl)]
  ring

private theorem adjPolynomial {a b c d X Y S D : ℝ}
    (hX : 0 < X) (hS : 0 < S) (hc : c+d = (a-b)^2) (hd : D*S = X^2-Y^2) :
    Y / (X*S) * (2*a*X^2-2*b*Y^2)^2 + 4*b^2*Y^3*D/X =
    (a^2-c) * (4*X*Y*D) + 4*(c*X^2+d*Y^2)*X*Y/S := by
  field_simp
  linear_combination (4*b^2*Y^3 - 4*(a^2-c)*X^2*Y) * hd - 4*X^2*Y^3 * hc

private theorem adjCothDifference (hx : 0 < x) (hy : 0 < y) :
    angleCoth x - angleCoth (x+y) = sinh y / (sinh x * sinh (x+y)) := by
  have hX := sinh_pos_iff.mpr hx
  have hS := sinh_pos_iff.mpr (add_pos hx hy)
  have hs := sinh_sub (x+y) x
  rw [add_sub_cancel_left] at hs
  unfold angleCoth
  field_simp
  linarith

private theorem adjSinhDifference (x y : ℝ) :
    sinh (x-y) * sinh (x+y) = sinh x^2 - sinh y^2 := by
  rw [sinh_sub,sinh_add,mul_comm,← sq_sub_sq,mul_pow,mul_pow,cosh_sq,cosh_sq]
  ring

theorem adjacent_subtraction (u : ℕ) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y) :
    (angleCoth x - angleCoth (x+y)) * adjSquare u v x y +
      adjCorrection (u+v) v (x-y) y =
    w u v * (sinh (2*x) - sinh (2*y) - sinh (2*(x-y))) + adjCorrection u v x y := by
  rw [adjCothDifference hx hy,adjCorrection_next hv,sinh_subtraction]
  exact adjPolynomial (sinh_pos_iff.mpr hx) (sinh_pos_iff.mpr (add_pos hx hy))
    (adjExcess_add u v) (adjSinhDifference x y)

theorem adjacent_tie (u : ℕ) (hv : 0 < v) (hx : 0 < x) :
    (angleCoth x - angleCoth (x+x)) * adjSquare u v x x = adjCorrection u v x x := by
  have h := adjacent_subtraction u hv hx hx
  rw [adjCorrection_next hv] at h
  simpa only [sub_self,mul_zero,sinh_zero,zero_div,add_zero,zero_add] using h

end XXZ.Step70.Angles
end

/-! Step 69, step69_sum_alt.md (10) to (1), including the end pair.
The recursion always has enough steps when k ≥ A+B−2. -/
noncomputable section
open Real MeasureTheory
namespace XXZ.Step70.Angles

/-- Σ coth(Aᵢz)(Tᵢ²−Tᵢ₊₁²) plus the terminal coth(Aₖz) Tₖ². -/
def quadraticTail (z : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,u,v,A,B => angleCoth ((max A B:ℕ)*z) * adjSquare u v (A*z) (B*z)
  | k+1,u,v,A,B =>
    if B < A then
      angleCoth (A*z) * (adjSquare u v (A*z) (B*z) -
        adjSquare (u+v) v ((A-B:ℕ)*z) (B*z)) +
      quadraticTail z k (u+v) v (A-B) B
    else if A < B then
      angleCoth (B*z) * (adjSquare v u (B*z) (A*z) -
        adjSquare (v+u) u ((B-A:ℕ)*z) (A*z)) +
      quadraticTail z k (v+u) u (B-A) A
    else angleCoth (A*z) * adjSquare u v (A*z) (B*z)

def quadratic (p s : ℕ) (z : ℝ) : ℝ :=
  quadraticTail z (s-2) 1 1 (s-p) p - angleCoth (s*z) * adjSquare 1 1 ((s-p:ℕ)*z) (p*z)

theorem quadraticTail_swap (z : ℝ) (k u v A B : ℕ) :
    quadraticTail z k u v A B = quadraticTail z k v u B A := by
  cases k with
  | zero =>
    rw [quadraticTail,quadraticTail,max_comm,adjSquare_swap]
  | succ k =>
    rcases lt_trichotomy B A with h|h|h
    · simp only [quadraticTail,h,not_lt.mpr h.le,ite_true,ite_false]
    · subst B
      simp only [quadraticTail,lt_self_iff_false,ite_false]
      rw [adjSquare_swap]
    · simp only [quadraticTail,h,not_lt.mpr h.le,ite_true,ite_false]

theorem quadraticTail_tie (z : ℝ) (k u v A : ℕ) :
    quadraticTail z k u v A A = angleCoth (A*z) * adjSquare u v (A*z) (A*z) := by
  cases k <;> simp [quadraticTail]

private theorem quadraticTail_equal {z : ℝ} (hz : 0 < z) {A v : ℕ} (hA : 0 < A)
    (hv : 0 < v) (s k u : ℕ) :
    quadraticTail z k u v A A - angleCoth (A*z+A*z) * adjSquare u v (A*z) (A*z) =
      evalCoeff (fun l => sinh (2*(l:ℝ)*z)) s k u v A A + adjCorrection u v (A*z) (A*z) := by
  rw [quadraticTail_tie,evalCoeff_tie,zero_add,← sub_mul]
  exact adjacent_tie u hv (by positivity)

theorem quadraticTail_eval {z : ℝ} (hz : 0 < z) {s A B u v : ℕ}
    (hA : 0 < A) (hB : 0 < B) (ha : A < s) (hb : B < s)
    (hu : 0 < u) (hv : 0 < v) (k : ℕ) (hk : A+B ≤ k+2) :
    quadraticTail z k u v A B - angleCoth (A*z+B*z) * adjSquare u v (A*z) (B*z) =
      evalCoeff (fun l => sinh (2*(l:ℝ)*z)) s k u v A B + adjCorrection u v (A*z) (B*z) := by
  induction k generalizing u v A B with
  | zero =>
    have : B = A := by omega
    subst B
    exact quadraticTail_equal hz hA hv s 0 u
  | succ k ih =>
    wlog h : B ≤ A generalizing u v A B
    · rw [quadraticTail_swap,add_comm ((A:ℝ)*z),adjSquare_swap,evalCoeff_swap,
        adjCorrection_swap]
      exact this hB hA hb ha hv hu (by omega) (by omega)
    rcases h.eq_or_lt with h | h
    · subst B
      exact quadraticTail_equal hz hA hv s (k+1) u
    have ih' := ih (u:=u+v) (v:=v) (A:=A-B) (B:=B)
      (by omega) hB (by omega) hb (by omega) hv (by omega)
    have hx := adjacent_subtraction u hv
      (show 0 < (A:ℝ)*z by positivity) (show 0 < (B:ℝ)*z by positivity)
    have hd : ((A-B:ℕ):ℝ)*z = A*z-B*z := by rw [Nat.cast_sub h.le,sub_mul]
    rw [hd,sub_add_cancel] at ih'
    rw [quadraticTail,ite_eq_left h,evalCoeff_step _ ha hB h,hd]
    simp only [mul_assoc (2:ℝ),hd] at ih' ⊢
    linear_combination ih' + hx

theorem quadratic_eq_sinhSum {p s : ℕ} (hp : 0 < p) (hs : p < s) {z : ℝ} (hz : 0 < z) :
    quadratic p s z = sinhSum s (bCoeff p s) z := by
  have h := quadraticTail_eval hz (A:=s-p) (B:=p) (u:=1) (v:=1)
    (by omega) hp (by omega) hs (by decide) (by decide) (s-2) (by omega)
  have he : ((s-p:ℕ):ℝ)*z + (p:ℝ)*z = s*z := by
    rw [← add_mul,← Nat.cast_add,Nat.sub_add_cancel hs.le]
  have hc (x y : ℝ) : adjCorrection 1 1 x y = 0 := by simp [adjCorrection,adjExcess]
  rw [he,hc,add_zero] at h
  exact h

theorem G_quadratic_integral {p s : ℕ} (hp : 0 < p) (hs : p < s) :
    IntegrableOn (fun z : ℝ => quadratic p s z / (z * sinh (s*z)^2)) (Set.Ioi 0) ∧
      (∫ z in Set.Ioi (0:ℝ), quadratic p s z / (z * sinh (s*z)^2)) = G ((p:ℝ)/s) := by
  have he : sinhIntegrand s (bCoeff p s) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun z : ℝ => quadratic p s z / (z * sinh (s*z)^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [sinhIntegrand,quadratic_eq_sinhSum hp hs hz]
  obtain ⟨hi,hv⟩ := G_rational_integral hp hs
  exact ⟨hi.congr he,(integral_congr_ae he.symm).trans hv⟩

theorem G_of_quadratic {p s : ℕ} (hp : 0 < p) (hs : p < s) {N : ℝ → ℝ}
    (hN : ∀ z : ℝ, 0 < z → N z / sinh (s*z) = quadratic p s z) :
    IntegrableOn (fun z : ℝ => N z / sinh (s*z)^3 / z) (Set.Ioi 0) ∧
      (∫ z in Set.Ioi (0:ℝ), N z / sinh (s*z)^3 / z) = G ((p:ℝ)/s) :=
  G_of_numerator hp hs fun z hz => (hN z hz).trans (quadratic_eq_sinhSum hp hs hz)

end XXZ.Step70.Angles
end
