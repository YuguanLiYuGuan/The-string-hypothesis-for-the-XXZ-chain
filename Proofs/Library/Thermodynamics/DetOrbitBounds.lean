import XXZ.PhaseFourDetOrbitSteps

/-! Step 65 orbit §2. The actual data imply the upper estimates
in (5) and the minor estimates in (7). -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d M N : ℕ} {R G : ℂ[X]} {r g : Rows m}

def rowCost (m M : ℕ) (R : ℂ[X]) :=
  (M+1:ℝ)*(interpolationCost m*(coeffSum R*11^M))

def wedgeCost (m M N : ℕ) (R : ℂ[X]) :=
  (M+N+1:ℝ)*minorCost m (160^M) (coeffSum R*11^M) (22*11^(N+M))

theorem rowCost_nonneg (m M : ℕ) (R : ℂ[X]) : 0 ≤ rowCost m M R := by
  have hi := interpolationCost_nonneg m
  have hr := coeffSum_nonneg R
  unfold rowCost
  positivity

theorem wedgeCost_nonneg (m M N : ℕ) (R : ℂ[X]) : 0 ≤ wedgeCost m M N R := by
  have hi := interpolationCost_nonneg m
  have hr := coeffSum_nonneg R
  unfold wedgeCost minorCost
  positivity

theorem actual_rows (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : R.natDegree ≤ M) (h : Expanded (orbitLambda m d) R r M) (i : Fin m) :
    coeffSum (r i) ≤ rowCost m M R := by
  have hm' : 0 < m := by omega
  have hv : 0 ≤ coeffSum R*11^M := mul_nonneg (coeffSum_nonneg _) (by positivity)
  apply (disc hm' d).coeff_bound hm' (le_refl 32)
    (mul_nonneg (interpolationCost_nonneg m) hv) _ (h.degree hm' i)
  intro w hw
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨v,rfl⟩ := as_exp hn
  have ha : 32 ≤ ‖exp (2*v)‖ := hw.ge
  have hb : ‖exp (2*v)‖ ≤ 40 := by linarith
  rw [x_exp]
  apply h.row_eval (samples hm hd ha hb) _ hv _ i
  · intro j
    rw [orbitLambda,eval_sub,eval_sub,eval_C,eval_C,orbitZ_shift (angle_eq hm' d)]
  intro j
  have he : ‖exp (2*(v+(j.val:ℂ)*angle d m))‖ = ‖exp (2*v)‖ :=
    line_shift (by simp [angle_re]) v
  exact eval_disk hr (line_upper (by rwa [he]) (by rwa [he]))

theorem actual_minors (hm : 2 ≤ m) (hd : d.Coprime m) (hR : R.Monic)
    (hr : R.natDegree = M) (hg : G.natDegree ≤ N)
    (h : Expanded (orbitLambda m d) R r M) (k : Expanded (orbitLambda m d) G g N)
    (i j : Fin m) :
    coeffSum (minor r g i j) ≤ wedgeCost m M N R * coeffSum (W (angle d m) G R) := by
  obtain ⟨t,ht,hl⟩ := circle hR
  rw [hr] at hl
  have hm' : 0 < m := by omega
  have hv : 0 ≤ coeffSum R*11^M := mul_nonneg (coeffSum_nonneg _) (by positivity)
  have hp : 0 ≤ pathStep m d N M G R := by
    have := coeffSum_nonneg (W (angle d m) G R)
    unfold pathStep
    positivity
  have hA : 0 ≤ minorCost m (160^M) (coeffSum R*11^M) (pathStep m d N M G R) := by
    have := interpolationCost_nonneg m
    unfold minorCost
    positivity
  have hx : (minor r g i j).natDegree ≤ M+N := by
    by_cases hz : minor r g i j = 0
    · simp [hz]
    exact (Nat.le_mul_of_pos_left _ hm').trans ((Nat.le_add_left _ _).trans (minor_degree h k i j hz))
  apply le_trans ((disc hm' d).coeff_bound hm' ht.1 hA _ hx)
  · unfold pathStep wedgeCost minorCost
    push_cast
    exact le_of_eq (by ring)
  intro w hw
  obtain ⟨p⟩ := actual_path hm hd hr.le hg ht hw hl
  exact p.minors h k (by positivity) hv hp i j

end XXZ.Step65.Orbits.Annulus
