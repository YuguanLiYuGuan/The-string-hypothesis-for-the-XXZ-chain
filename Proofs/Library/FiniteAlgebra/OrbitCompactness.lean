import XXZ.PhaseThreeOrbitNormalize

/-! General (5), with the source allowed to vary inside a compact subset
of a fixed coefficient space. No exceptional-fibre hypotheses. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {m d r D : ℕ} {P Q T : ℂ[X]} {a : ℂ}
  {e b : ℕ → ℂ} {F q t : ℕ → ℂ[X]}

theorem no_escape (hm : 2 ≤ m) (hd : d.Coprime m)
    (he : Tendsto e atTop (𝓝 (angle d m))) (hn : ∀ᶠ i in atTop, δ m (e i) ≠ 0)
    (hF : Converges F P) (H : ∀ i, Equation D m r (e i) (b i) (F i) (q i) (t i)) :
    ∃ (φ : ℕ → ℕ) (a : ℂ) (Q T : ℂ[X]), StrictMono φ ∧
      Tendsto (b ∘ φ) atTop (𝓝 a) ∧ Converges (q ∘ φ) Q ∧
      Converges (fun i => C (δ m (e (φ i))) * t (φ i)) T := by
  obtain ⟨φ,c,z,R,hφ,hc,hz,hR,_,hr⟩ :=
    project q (fun i => (H i).monic) (fun i => (H i).degree)
  let j := R.natDegree
  have hj : R.coeff j ≠ 0 := leadingCoeff_ne_zero.mpr hr
  let t' i := adjusted m (e (φ i)) (c i) j (q (φ i)) (t (φ i))
  let b' i := b (φ i) / c i^2
  have ht : ∀ i, (t' i).natDegree ≤ D+2*r*m := fun i => (H _).adjusted_le _ _
  have hg : ∀ᶠ i in atTop, (t' i).coeff j = 0 := by
    filter_upwards [(hR.2 j).eventually_ne hj] with i hi
    apply adjusted_zero
    rw [coeff_C_mul] at hi
    exact right_ne_zero_of_mul hi
  have ha (i : ℕ) : Scaled m (e (φ i)) (b' i) (F (φ i))
      (C (c i) * q (φ i)) (t' i) := (H _).scaled.change (hc i) _
  obtain ⟨ψ,w,U,hψ,hw,hU⟩ := bounded_pair hm hd (he.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hn) (hF.reindex hφ) hR hj ht hg (Eventually.of_forall ha)
  let σ := φ ∘ ψ
  have hσ := hφ.comp hψ
  have hH : ∀ i, Equation D m r ((e ∘ σ) i) ((b ∘ σ) i) ((F ∘ σ) i) ((q ∘ σ) i) ((t ∘ σ) i) :=
    fun _ => H _
  have hh : z ≠ 0 := nonvanishing (by omega) (he.comp hσ.tendsto_atTop) hH
    (u := c ∘ ψ) (j := j) (fun i => hc _) (hz.comp hψ.tendsto_atTop) hw hU
  obtain ⟨a,Q,T,ha,hQ,hT⟩ := restore_limit hH (u := c ∘ ψ) (j := j)
    (fun _ => hc _) (hz.comp hψ.tendsto_atTop) hw (hR.reindex hψ) hU hh
  exact ⟨σ,a,Q,T,hσ,ha,hQ,hT⟩

structure AtAngle (D m d r : ℕ) (a : ℂ) (P Q T : ℂ[X]) : Prop where
  monic : Q.Monic
  degree : Q.natDegree = D
  upper : T.natDegree ≤ D + 2*r*m
  repr : T.coeff D = 0
  scalar : r = 0 → a = 1
  lead : 0 < r → 2*r * T.coeff (D+2*r*m) = (-1:ℂ)^d
  realizes : ∃ (e b : ℕ → ℂ) (F q t : ℕ → ℂ[X]),
    Along m (angle d m) a P Q T e b F q t

theorem at_angle (hm : 2 ≤ m) (hd : d.Coprime m)
    (he : Tendsto e atTop (𝓝 (angle d m))) (hn : ∀ᶠ i in atTop, δ m (e i) ≠ 0)
    (hF : Converges F P) (H : ∀ i, Equation D m r (e i) (b i) (F i) (q i) (t i)) :
    ∃ (φ : ℕ → ℕ) (a : ℂ) (Q T : ℂ[X]), StrictMono φ ∧
      Tendsto (b ∘ φ) atTop (𝓝 a) ∧ Converges (q ∘ φ) Q ∧
      Converges (fun i => C (δ m (e (φ i))) * t (φ i)) T ∧ AtAngle D m d r a P Q T := by
  obtain ⟨φ,a,Q,T,hφ,ha,hQ,hT⟩ := no_escape hm hd he hn hF H
  have hu := hQ.bound_of_known (N := D) fun _ => (H _).degree.le
  have hc : Q.coeff D = 1 := by
    apply tendsto_nhds_unique (hQ.2 D)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
      simp only [Function.comp_apply,← (H (φ i)).degree,coeff_natDegree,(H _).monic.leadingCoeff])
  refine ⟨φ,a,Q,T,hφ,ha,hQ,hT,monic_of_natDegree_le_of_coeff_eq_one _ hu hc,
    natDegree_eq_of_le_of_coeff_ne_zero hu (hc.trans_ne one_ne_zero),
    hT.bound_of_known (fun i => (natDegree_C_mul_le _ _).trans (H _).upper),?_,?_,?_,?_⟩
  · refine tendsto_nhds_unique (hT.2 D) (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
    intro i
    simp only [coeff_C_mul,(H _).repr,mul_zero]
  · intro hr
    exact tendsto_nhds_unique ha (tendsto_const_nhds.congr' (Eventually.of_forall
      fun i => ((H _).scalar hr).symm))
  · intro hr
    have hl := (factor_limit (by omega) r (he.comp hφ.tendsto_atTop)).mul (hT.2 (D+2*r*m))
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ((H _).normalized_lead hr d).symm))
  exact ⟨e ∘ φ,b ∘ φ,F ∘ φ,q ∘ φ,_,he.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually hn,
    ha,hF.reindex hφ,hQ,hT,Eventually.of_forall fun i => (H _).scaled⟩

end XXZ.Step61.Orbit

