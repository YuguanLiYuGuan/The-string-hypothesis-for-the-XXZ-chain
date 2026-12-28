import XXZ.PhaseFourDetOrbitDisc

/-! Step 65 orbit §2. From consecutive values to all pairs on the
same fibre. Only one radius is needed for all fibres on the contour. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m N : ℕ} {P L R G : ℂ[X]} {t U V T : ℝ} {u w : ℂ}

theorem eval_disk (hp : P.natDegree ≤ m) (hu : ‖u‖ ≤ 11) :
    ‖P.eval u‖ ≤ coeffSum P * 11^m := by
  rw [eval_eq_sum,Polynomial.sum,coeffSum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hu _).trans
  exact pow_le_pow_right₀ (by norm_num) ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hp)

theorem ratio_step (hT : 0 ≤ T)
    (hu : 1 ≤ U*‖R.eval u‖) (hw : 1 ≤ U*‖R.eval w‖)
    (h : ‖G.eval u*R.eval w - G.eval w*R.eval u‖ ≤ T) :
    ‖G.eval u/R.eval u-G.eval w/R.eval w‖ ≤ T*(U*U) := by
  have h₁ : R.eval u ≠ 0 := by intro he;norm_num [he] at hu
  have h₂ : R.eval w ≠ 0 := by intro he;norm_num [he] at hw
  rw [div_sub_div _ _ h₁ h₂,mul_comm (R.eval u) (G.eval w),norm_div,norm_mul]
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₂))).mpr
  apply h.trans
  apply le_trans (b:=T*(U*‖R.eval u‖*(U*‖R.eval w‖)))
  · exact le_mul_of_one_le_right hT (one_le_mul_of_one_le_of_one_le hu hw)
  exact le_of_eq (by ring)

theorem steps (f : ℕ → ℂ) (hT : 0 ≤ T) (h : ∀ i, ‖f (i+1)-f i‖ ≤ T)
    (i j : Fin s) : ‖f j.val - f i.val‖ ≤ 2*s*T := by
  have h₀ (k : ℕ) : ‖f k-f 0‖ ≤ k*T := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [←sub_add_sub_cancel (f (k+1)) (f k) (f 0)]
      exact (norm_add_le _ _).trans ((add_le_add (h k) ih).trans (by push_cast;exact le_of_eq (by ring)))
  have h₁ (k : Fin s) : ‖f k.val-f 0‖ ≤ s*T :=
    (h₀ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) hT)
  rw [←sub_sub_sub_cancel_right (f j.val) (f i.val) (f 0)]
  exact (norm_sub_le _ _).trans ((add_le_add (h₁ j) (h₁ i)).trans (le_of_eq (by ring)))

structure Path (L R G : ℂ[X]) (s : ℕ) (w : ℂ) (U V T : ℝ) where
  points : ℕ → ℂ
  samples : Samples (fun i : Fin s => points i.val)
  fibre : ∀ i, L.eval (points i) = L.eval (x w)
  lower : ∀ i, 1 ≤ U * ‖R.eval (points i)‖
  upper : ∀ i, ‖R.eval (points i)‖ ≤ V
  step : ∀ i, ‖G.eval (points (i+1))*R.eval (points i) -
    G.eval (points i)*R.eval (points (i+1))‖ ≤ T

def minorCost (s : ℕ) (U V T : ℝ) :=
  interpolationCost s * (interpolationCost s * (V*V*(2*s*(T*(U*U)))))

theorem Path.minors {r g : Rows s} (p : Path L R G s w U V T)
    (hr : Expanded L R r m) (hg : Expanded L G g N) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (i j : Fin s) : ‖(minor r g i j).eval (L.eval (x w))‖ ≤ minorCost s U V T := by
  apply samples_close hr hg p.samples (fun k => p.fibre k.val) hV
    (show 0 ≤ 2*s*(T*(U*U)) by positivity) (fun k => p.upper k.val) _ _ i j
  · apply steps (fun k => G.eval (p.points k) / R.eval (p.points k)) (by positivity)
    exact fun k => ratio_step hT (p.lower _) (p.lower _) (p.step k)
  intro k hk
  have ht := p.lower k.val
  norm_num [hk] at ht

end XXZ.Step65.Orbits.Annulus
