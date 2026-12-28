import AnnalsGibbs.LimitVIIPhysical

/-! Projective selection over a real analytic path. Both the scale and
the anisotropy variable may vary. No smoothness of a joint vector or
simplicity of the transfer spectrum is required. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}

theorem s_factor (z u : ℂ) : s z u = u * s (z*u) 1 := by
  by_cases hz : z = 0
  · simp [hz,s_zero]
  by_cases hu : u = 0
  · simp [hu,s_ne hz]
  rw [s_ne hz,s_ne (mul_ne_zero hz hu),mul_one,mul_inv]
  field_simp

variable {x : ℝ} {z v : ℝ → ℂ} {a g h φ : ℝ → ℝ} {τ : ℝ → ℂ → ℂ}

theorem s_path (hz : AnalyticAt ℝ z x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun r => s (z r) (v r)) x := by
  simp_rw [s_factor (z _) (v _)]
  exact hv.mul (((s_analytic _ 1).restrictScalars).comp (hz.mul hv))

theorem c_path (hz : AnalyticAt ℝ z x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun r => c (z r) (v r)) x :=
  analyticAt_cosh.restrictScalars.comp (hz.mul hv)

theorem along {J : Type} [Fintype J] [DecidableEq J] {D : ℝ → Equation J}
    (ha : ∀ᶠ r in 𝓝 x, ∀ u j, AnalyticAt ℝ (fun t => (D t).rows u j) r)
    (hs : ∀ᶠ r in 𝓝 x, Solvable (D r)) :
    ∃ (j : J) (q : ℝ → J → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧ (D r).RealSolution (q r) := by
  have hm := hs.mono fun r hr => hr.minors
  obtain ⟨v,hv,hne,hk⟩ := analytic_kernel_all (A := fun r => (D r).rows) ha
    (hm.filter_mono nhdsWithin_le_nhds)
  obtain ⟨j,hj⟩ : ∃ j, v x j ≠ 0 := by by_contra! h; exact hne (funext h)
  have hc : ContinuousAt (fun r => v r j) x :=
    (continuous_apply j).continuousAt.comp hv.continuousAt
  refine ⟨j,fun r => realChart j (v r),?_⟩
  filter_upwards [hs,hk,hc.eventually_ne hj,(realChart_analytic hv hj).eventually_analyticAt]
    with r hsr hkr hjr har
  exact ⟨har,realChart_one hjr,rows_solution hsr.independent hsr.physical hjr hkr⟩

theorem eta_path (ha : AnalyticAt ℝ a x) :
    AnalyticAt ℝ (fun r => I*(a r:ℂ)) x :=
  analyticAt_const.mul ((ofRealCLM.analyticAt _).comp ha)

theorem per_rows (L M : ℕ) (hz : AnalyticAt ℝ z x) (ha : AnalyticAt ℝ a x)
    (hφ : AnalyticAt ℝ φ x) (ht : ∀ u, AnalyticAt ℝ (fun r => τ r u) x)
    (u : ℂ) (j : Fin (M+1)) :
    AnalyticAt ℝ (fun r => (Q.periodic L M (s (z r)) (c (z r)) (τ r) (I*a r)
      (twist (φ r))).rows u j) x := by
  have he := eta_path ha
  have hw : AnalyticAt ℝ (fun r => twist (φ r)) x :=
    analyticAt_cexp.restrictScalars.comp
      (analyticAt_const.mul ((ofRealCLM.analyticAt _).comp hφ))
  have hP {f : ℝ → ℂ} (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun r => s (z r) (f r / 2)^j.val * c (z r) (f r / 2)^(M-j.val)) x :=
    ((s_path hz (hf.div analyticAt_const two_ne_zero)).pow _).mul
      ((c_path hz (hf.div analyticAt_const two_ne_zero)).pow _)
  exact ((ht u).mul (hP (f := fun r => 2*u+I*a r) (analyticAt_const.add he))).sub
    ((((s_path hz (analyticAt_const.add he)).pow L).mul
      (hP (f := fun r => 2*u-I*a r) (analyticAt_const.sub he))).add
      ((hw.mul ((s_path hz analyticAt_const).pow L)).mul
        (hP (f := fun r => 2*u+3*(I*a r)) (analyticAt_const.add (analyticAt_const.mul he)))))

theorem op_rows (L M : ℕ) (hz : AnalyticAt ℝ z x) (ha : AnalyticAt ℝ a x)
    (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x)
    (hn : s (z x) (I*a x) ≠ 0) (ht : ∀ u, AnalyticAt ℝ (fun r => τ r u) x)
    (u : ℂ) (j : Fin (M+1)) :
    AnalyticAt ℝ (fun r => (Q.openEnds L M (s (z r)) (c (z r)) (τ r) (I*a r)
      (g r) (h r)).rows u j) x := by
  have he := eta_path ha
  have hP {f : ℝ → ℂ} (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun r => (s (z r) (f r / 2)^2)^j.val) x :=
    ((s_path hz (hf.div analyticAt_const two_ne_zero)).pow 2).pow _
  have hb {f : ℝ → ℂ} {k : ℝ → ℝ} (hk : AnalyticAt ℝ k x) (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun r => Q.boundary (s (z r)) (c (z r)) (I*a r) (k r) (f r)) x :=
    (c_path hz hf).sub (((analyticAt_const.mul ((ofRealCLM.analyticAt _).comp hk)).mul
      (s_path hz hf)).div (s_path hz he) hn)
  have hB {f : ℝ → ℂ} (hf : AnalyticAt ℝ f x) := (hb hg hf).mul (hb hh hf)
  have h₀ := (s_path hz (v := fun r => 2*u+I*a r) (analyticAt_const.add he)).mul (ht u)
  have h₁ := ((s_path hz (v := fun r => 2*u+2*(I*a r))
      (analyticAt_const.add (analyticAt_const.mul he))).mul
      (hB (f := fun _ => u) analyticAt_const)).mul
      ((s_path hz (v := fun r => u+I*a r) (analyticAt_const.add he)).pow (2*L))
  have h₂ := ((s_path hz (v := fun _ => 2*u) analyticAt_const).mul
    (hB (f := fun r => -u-I*a r) (analyticAt_const.sub he))).mul
    ((s_path hz (v := fun _ => u) analyticAt_const).pow (2*L))
  exact (h₀.mul (hP (f := fun r => 2*u+I*a r) (analyticAt_const.add he))).sub
    ((h₁.mul (hP (f := fun r => 2*u-I*a r) (analyticAt_const.sub he))).add
      (h₂.mul (hP (f := fun r => 2*u+3*(I*a r)) (analyticAt_const.add (analyticAt_const.mul he)))))

theorem periodic_branch (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : AnalyticAt ℝ z x) (ha : AnalyticAt ℝ a x) (hφ : AnalyticAt ℝ φ x)
    (hr : ∀ᶠ r in 𝓝 x, conj (z r) = z r ∨ conj (z r) = -z r)
    (hloc : ∀ᶠ r in 𝓝 x, ∃ v : Sector L M → ℂ, v ≠ 0 ∧
      ∀ u, periodicTransfer M l (z r) (a r) (φ r) u *ᵥ v = τ r u • v)
    (hev : ∀ᶠ r in 𝓝 x, ∀ u, AnalyticAt ℝ (fun t => τ t u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧
      (Q.periodic L M (s (z r)) (c (z r)) (τ r) (I*a r) (twist (φ r))).RealSolution (q r) := by
  refine along (D := fun r => Q.periodic L M (s (z r)) (c (z r)) (τ r) (I*a r)
    (twist (φ r))) ?_ ?_
  · filter_upwards [hz.eventually_analyticAt,ha.eventually_analyticAt,
      hφ.eventually_analyticAt,hev] with r hzr har hφr hτ
    exact per_rows L M hzr har hφr hτ
  · filter_upwards [hr,hloc] with r hzr hloc'
    obtain ⟨v,hv,ht⟩ := hloc'
    exact per_line hl hall hzr (a r) (φ r) hv ht

theorem open_branch (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : AnalyticAt ℝ z x) (ha : AnalyticAt ℝ a x)
    (hg : AnalyticAt ℝ g x) (hh : AnalyticAt ℝ h x)
    (hn : s (z x) (I*a x) ≠ 0)
    (hr : ∀ᶠ r in 𝓝 x, conj (z r) = z r ∨ conj (z r) = -z r)
    (hloc : ∀ᶠ r in 𝓝 x, ∃ v : Sector L M → ℂ, v ≠ 0 ∧
      ∀ u, openTransfer M l (z r) (a r) (g r) (h r) u *ᵥ v = τ r u • v)
    (hev : ∀ᶠ r in 𝓝 x, ∀ u, AnalyticAt ℝ (fun t => τ t u) r) :
    ∃ (j : Fin (M+1)) (q : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 x,
      AnalyticAt ℝ q r ∧ q r j = 1 ∧
      (Q.openEnds L M (s (z r)) (c (z r)) (τ r) (I*a r) (g r) (h r)).RealSolution (q r) := by
  refine along (D := fun r => Q.openEnds L M (s (z r)) (c (z r)) (τ r) (I*a r)
    (g r) (h r)) ?_ ?_
  · filter_upwards [hz.eventually_analyticAt,ha.eventually_analyticAt,
      hg.eventually_analyticAt,hh.eventually_analyticAt,
      (s_path hz (eta_path ha)).continuousAt.eventually_ne hn,hev] with r hzr har hgr hhr hnr hτ
    exact op_rows L M hzr har hgr hhr hnr hτ
  · filter_upwards [hr,hloc] with r hzr hloc'
    obtain ⟨v,hv,ht⟩ := hloc'
    exact op_line hl hall hzr (a r) (g r) (h r) hv ht

#print axioms s_factor
#print axioms s_path
#print axioms c_path
#print axioms along
#print axioms eta_path
#print axioms per_rows
#print axioms op_rows
#print axioms periodic_branch
#print axioms open_branch
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
