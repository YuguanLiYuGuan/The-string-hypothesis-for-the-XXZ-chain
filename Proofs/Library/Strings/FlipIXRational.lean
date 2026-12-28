import StringsIX.FlipIXPhysical

/-! At Δ = −1 use the conjugates of the rational chains, as stipulated
in §2. The coefficients and rapidities here use the transformed convention,
with no fictitious half-period for the linear function. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Gibbs Gibbs.Bond Energy

def rationalPer (L : ℕ) (φ : ℝ) (u : ℂ) :=
  alternating L (spinMatrix (perFull (down L) 0 I (twist (φ+Real.pi*L)) u))

def rationalOpen (L : ℕ) (g k : ℝ) (u : ℂ) :=
  alternating L (spinMatrix (opFull (down L) 0 I (ratio 0 1 (-k)) (ratio 0 1 (-g)) u))

theorem negative_one_periodic (M : ℕ) (hL : 2 ≤ L) (φ : ℝ) :
    Joint M (rationalPer L φ)
      (fun τ => Q.periodic L M id (fun _ => 1) τ I (twist (φ+Real.pi*L)))
      (-1) 0 0 φ true := by
  obtain ⟨B,τ,_,hb⟩ := Energy.periodic_basis M hL zero_le_one (φ+Real.pi*L)
  simp only [Energy.scale,Energy.angle,lt_self_iff_false,ite_false,ofReal_one,mul_one,s_zero,c_zero] at hb
  refine joint_of_lines (turned B) τ ?_
  intro i
  obtain ⟨_,he,⟨E,hE⟩,ha,q,_,_,hq⟩ := hb i
  refine ⟨fun u => ?_,⟨-E,?_⟩,ha,q,hq⟩
  · exact alternating_eigen (B := B) (i := i) (e := τ i u) (he u)
  simpa only [neg_zero] using turned_energy B (φ := φ) (E := E) i hE

theorem negative_one_open (M : ℕ) (hL : 2 ≤ L) (g k : ℝ) :
    Joint M (rationalOpen L g k)
      (fun τ => Q.openEnds L M id (fun _ => 1) τ I (-k) (-g)) (-1) g k 0 false := by
  obtain ⟨B,τ,_,hb⟩ := Energy.open_basis M hL zero_le_one (-k) (-g)
  simp only [Energy.scale,Energy.angle,lt_self_iff_false,ite_false,ofReal_one,mul_one,s_zero,c_zero] at hb
  refine joint_of_lines (turned B) τ ?_
  intro i
  obtain ⟨_,he,⟨E,hE⟩,ha,q,hq⟩ := hb i
  refine ⟨fun u => ?_,⟨-E,?_⟩,ha,q,hq⟩
  · exact alternating_eigen (B := B) (i := i) (e := τ i u) (he u)
  rw [reduced_open 1 (-g) (-k) 0 (0+Real.pi*L)] at hE
  simpa only [neg_neg] using turned_energy B (φ := 0) (E := E) i hE

def periodicMatrix (L : ℕ) (Δ φ : ℝ) (u : ℂ) :=
  if Δ < 0 then
    if -Δ = 1 then rationalPer L φ u
    else spinMatrix (perFull (down L) (Energy.scale (-Δ)) (eta (-Δ)) (twist φ) u)
  else spinMatrix (perFull (down L) (Energy.scale Δ) (I*Energy.angle Δ) (twist φ) u)

def periodicEquation (L M : ℕ) (Δ φ : ℝ) (τ : ℂ → ℂ) :=
  if Δ < 0 then
    if -Δ = 1 then Q.periodic L M id (fun _ => 1) τ I (twist (φ+Real.pi*L))
    else Q.periodic L M (s (Energy.scale (-Δ))) (c (Energy.scale (-Δ))) τ (eta (-Δ)) (twist φ)
  else Q.periodic L M (s (Energy.scale Δ)) (c (Energy.scale Δ)) τ (I*Energy.angle Δ) (twist φ)

def openMatrix (L : ℕ) (Δ g k : ℝ) (u : ℂ) :=
  if Δ < 0 then
    if -Δ = 1 then rationalOpen L g k u
    else spinMatrix (opFull (down L) (Energy.scale (-Δ)) (eta (-Δ))
      (coefficient (Energy.scale (-Δ)) (eta (-Δ)) k) (coefficient (Energy.scale (-Δ)) (eta (-Δ)) g) u)
  else spinMatrix (opFull (down L) (Energy.scale Δ) (I*Energy.angle Δ)
    (ratio (Energy.scale Δ) (Energy.angle Δ) k) (ratio (Energy.scale Δ) (Energy.angle Δ) g) u)

def openEquation (L M : ℕ) (Δ g k : ℝ) (τ : ℂ → ℂ) :=
  if Δ < 0 then
    if -Δ = 1 then Q.openEnds L M id (fun _ => 1) τ I (-k) (-g)
    else Q.openEnds L M (s (Energy.scale (-Δ))) (c (Energy.scale (-Δ))) τ (eta (-Δ)) k g
  else Q.openEnds L M (s (Energy.scale Δ)) (c (Energy.scale Δ)) τ (I*Energy.angle Δ) k g

theorem all_periodic (M : ℕ) (hL : 2 ≤ L) (Δ φ : ℝ) :
    Joint M (periodicMatrix L Δ φ) (periodicEquation L M Δ φ) Δ 0 0 φ true := by
  unfold periodicMatrix periodicEquation
  by_cases h : Δ < 0
  · by_cases hn : -Δ = 1
    · simp only [ite_eq_left h,ite_eq_left hn]
      rw [neg_eq_iff_eq_neg.mp hn]
      exact negative_one_periodic M hL φ
    simp only [ite_eq_left h,ite_eq_right hn]
    have he := negative_periodic M hL (neg_nonneg.mpr h.le) hn φ
    rw [neg_neg] at he
    exact he
  simp only [ite_eq_right h]
  obtain ⟨B,τ,_,hb⟩ := Energy.periodic_basis M hL (not_lt.mp h) φ
  refine joint_of_lines B τ ?_
  intro i
  obtain ⟨_,he,hE,ha,q,_,_,hq⟩ := hb i
  exact ⟨he,hE,ha,q,hq⟩

theorem all_open (M : ℕ) (hL : 2 ≤ L) (Δ g k : ℝ) :
    Joint M (openMatrix L Δ g k) (openEquation L M Δ g k) Δ g k 0 false := by
  unfold openMatrix openEquation
  by_cases h : Δ < 0
  · by_cases hn : -Δ = 1
    · simp only [ite_eq_left h,ite_eq_left hn]
      rw [neg_eq_iff_eq_neg.mp hn]
      exact negative_one_open M hL g k
    simp only [ite_eq_left h,ite_eq_right hn]
    have he := negative_open M hL (neg_nonneg.mpr h.le) hn g k
    rw [neg_neg] at he
    exact he
  simp only [ite_eq_right h]
  obtain ⟨B,τ,_,hb⟩ := Energy.open_basis M hL (not_lt.mp h) k g
  refine joint_of_lines B τ ?_
  intro i
  obtain ⟨_,he,hE,ha,q,hq⟩ := hb i
  exact ⟨he,hE,ha,q,hq⟩

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.negative_one_periodic
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.negative_one_open
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.all_periodic
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.all_open
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
