import XXZ.PhaseFourDetOrbitSample

/-! Step 65 orbit §2. Use the actual shifted Wronskian W.
Its extra factor (1+y) has norm ≥ 1 on the chosen circle. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion
variable {m d M N : ℕ} {v w η : ℂ} {R G : ℂ[X]} {t U : ℝ}

theorem line_adjacent (hη : η.re = 0) (h : sinh η ≠ 0)
    (hr : R.natDegree ≤ M) (hg : G.natDegree ≤ N)
    (hv : 32 ≤ ‖exp (2*v)‖) (hv' : ‖exp (2*v)‖ ≤ 40) :
    ‖G.eval (s (v+η))*R.eval (s v)-G.eval (s v)*R.eval (s (v+η))‖ ≤
      22*(coeffSum (W η G R)*11^(N+M)) := by
  have ha := line_shift (u:=η/2) (by simp [hη]) v
  have hb := line_shift hη v
  have he := W_eval η G R (v+η/2)
  rw [show v+η/2+η/2=v+η by ring,add_sub_cancel_right] at he
  have ht : 1 ≤ ‖1+s (v+η/2)‖ := line_lower (by rwa [ha])
  apply (le_mul_of_one_le_left (norm_nonneg _) ht).trans
  rw [←norm_mul,←he,norm_mul]
  have hu := line_upper hv hv'
  have hu' : ‖s (v+η)‖ ≤ 11 := line_upper (by rwa [hb]) (by rwa [hb])
  have hu'' : ‖s (v+η/2)‖ ≤ 11 := line_upper (by rwa [ha]) (by rwa [ha])
  apply mul_le_mul ((norm_sub_le _ _).trans (by linarith [hu,hu'])) _
    (norm_nonneg _) (by norm_num)
  exact eval_disk ((W_le h G R).trans (Nat.add_le_add hg hr)) hu''

def pathStep (m d N M : ℕ) (G R : ℂ[X]) :=
  22*(coeffSum (W (angle d m) G R)*11^(N+M))

theorem actual_path (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : R.natDegree ≤ M) (hg : G.natDegree ≤ N)
    (ht : t ∈ Set.Icc (32:ℝ) 40) (hw : ‖w‖ = t)
    (hl : ∀ u : ℂ, ‖u‖ = t → 1 ≤ U*‖R.eval (x u)‖) :
    Nonempty (Path (orbitLambda m d) R G m w U (coeffSum R * 11^M) (pathStep m d N M G R)) := by
  obtain ⟨v,rfl⟩ := as_exp (norm_pos_iff.mp (show 0 < ‖w‖ by linarith [ht.1]))
  have hv : 32 ≤ ‖exp (2*v)‖ := by rw [hw];exact ht.1
  have hv' : ‖exp (2*v)‖ ≤ 40 := by rw [hw];exact ht.2
  have he (i : ℕ) : ‖exp (2*(v+(i:ℂ)*angle d m))‖ = t :=
    (line_shift (by simp [angle_re]) v).trans hw
  refine ⟨⟨fun i => s (v+(i:ℂ)*angle d m),samples hm hd hv hv',?_,?_,?_,?_⟩⟩
  · intro i
    rw [orbitLambda,x_exp,eval_sub,eval_C,eval_sub,eval_C,orbitZ_shift (angle_eq (by omega) d)]
  · intro i
    rw [←x_exp]
    exact hl _ (he i)
  · intro i
    apply eval_disk hr
    exact line_upper (by rw [he];exact ht.1) (by rw [he];exact ht.2)
  intro i
  have hn : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  rw [show v+((i+1:ℕ):ℂ)*angle d m = v+(i:ℂ)*angle d m + angle d m by push_cast;ring]
  exact line_adjacent (angle_re d m) hn hr hg (by rw [he];exact ht.1) (by rw [he];exact ht.2)

end XXZ.Step65.Orbits.Annulus
