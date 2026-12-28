import XXZ.PhaseFourDetOrbitExtract

/-! Step 65 orbit §2 (3). Bounds on the degrees of the two
polynomials needed in (5). -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {n m d M N : ℕ} {A B : ℂ → ℂ[X]} {U V R P T H D : ℂ[X]} {c : ℂ}

theorem center_degrees (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : RegularPair n m d A B)
    (ha : A (angle d m) = R*P.comp (orbitLambda m d))
    (hb : B (angle d m) = R*T.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope B (angle d m) V)
    (hM : R.natDegree = M) (hN : M+N=2*n) :
    (P.comp (orbitLambda m d)*V - T.comp (orbitLambda m d)*U).natDegree ≤ N := by
  have h₁ := hu.bound (n:=n) (h.monic.mono fun _ hz => hz.1.le)
  have h₂ : V.natDegree ≤ n := by
    apply hv.bound
    filter_upwards [eventually_nhdsWithin_iff.mp (h.equation.and (Jac.delta_event hm hd))]
      with z hz
    by_cases h₀ : z = angle d m
    · rw [h₀]; simpa using h.center.upper
    obtain ⟨he,_,hn⟩ := hz h₀
    have hh := he.upper
    rw [natDegree_C_mul (inv_ne_zero hn)] at hh
    simpa using hh
  have hr := reduced_center h hm hd ha hb
  have hsize := hr.size
  have hb' := hr.bp
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by omega)
  exact natDegree_mul_le.trans (by omega)

theorem quotient_degree (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : R.Monic) (hM : R.natDegree = M)
    (hD : D.natDegree ≤ N)
    (he : C c * X^(M+N) =
      Step61.Limit.prodForm (cosh (angle d m)) M R * H + W (angle d m) D R) :
    H.natDegree ≤ N-M := by
  by_cases hH : H = 0
  · simp [hH]
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  have hw := (W_le hs D R).trans (Nat.add_le_add hD hM.le)
  obtain ⟨hP,hp⟩ := Step61.Limit.prod_degree (angle d m) hr hM
  have he' := natDegree_sub_le (C c * X^(M+N)) (W (angle d m) D R)
  rw [sub_eq_iff_eq_add.mpr he,natDegree_mul hP.ne_zero hH,hp] at he'
  have := natDegree_C_mul_X_pow_le c (M+N)
  omega

end XXZ.Step65.Orbits.Annulus
