import XXZ.PhaseThreeOrbitEscape
import XXZ.PhaseThreeOrbitCompact

/-! Step 61, (7). Once Q has a nonzero coefficientwise limit, the scalar
and the numerator in that gauge have a convergent subsequence. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion

variable {m d N : ℕ} {q r F : ℕ → ℂ[X]} {Q R P : ℂ[X]} {a η : ℂ} {e b : ℕ → ℂ}

theorem Scaled.hom (h : Scaled m η a P Q R) (t : ℂ) :
    Scaled m η (t * a) (C t * P) Q (C t * R) := by
  intro v
  simp only [eval_mul,eval_C]
  linear_combination t * h v

theorem Converges.unscale {c : ℕ → ℂ} {z : ℂ}
    (hq : Converges (fun i => C (c i) * q i) Q) (hc : Tendsto c atTop (𝓝 z))
    (hz : z ≠ 0) : Converges q (C z⁻¹ * Q) := by
  apply (hq.smul (hc.inv₀ hz)).eq
  filter_upwards [hc.eventually_ne hz] with i hi
  simp only [←mul_assoc,←map_mul,inv_mul_cancel₀ hi,map_one,one_mul]

theorem bounded_pair (hm : 2 ≤ m) (hd : d.Coprime m)
    (he : Tendsto e atTop (𝓝 (angle d m))) (hn : ∀ᶠ i in atTop, δ m (e i) ≠ 0)
    (hF : Converges F P) (hq : Converges q Q) {j : ℕ} (hQ : Q.coeff j ≠ 0)
    (hr : ∀ i, (r i).natDegree ≤ N) (hg : ∀ᶠ i in atTop, (r i).coeff j = 0)
    (hs : ∀ᶠ i in atTop, Scaled m (e i) (b i) (F i) (q i) (r i)) :
    ∃ (φ : ℕ → ℕ) (a : ℂ) (R : ℂ[X]), StrictMono φ ∧
      Tendsto (b ∘ φ) atTop (𝓝 a) ∧ Converges (r ∘ φ) R := by
  obtain ⟨φ,c,z,a,R,hφ,hc,hz,ha,hR,hne⟩ := compact b r hr
  have ht := hφ.tendsto_atTop
  have hz' : z ≠ 0 := by
    intro hz'
    have h0 : Along m (angle d m) a 0 Q R (e ∘ φ)
        (fun i => c i * b (φ i)) (fun i => C (c i) * F (φ i)) (q ∘ φ)
        (fun i => C (c i) * r (φ i)) := by
      refine ⟨he.comp ht,ht.eventually hn,ha,?_,hq.reindex hφ,hR,?_⟩
      · simpa only [hz',map_zero,zero_mul,Function.comp_def] using! (hF.reindex hφ).smul hz
      · exact (ht.eventually hs).mono fun i hi => hi.hom (c i)
    have hh : R.coeff j = 0 := by
      apply tendsto_nhds_unique (hR.2 j)
      apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually hg] with i hi
      rw [coeff_C_mul,hi,mul_zero]
    obtain ⟨ha',hR'⟩ := h0.gauge hm hd hQ hh
    exact ((hne.resolve_left (not_not.mpr hz')).resolve_left (not_not.mpr ha')) hR'
  refine ⟨φ,z⁻¹*a,C z⁻¹*R,hφ,?_,Converges.unscale (q := r ∘ φ) hR hz hz'⟩
  refine ((hz.inv₀ hz').mul ha).congr' ?_
  exact Eventually.of_forall fun i => inv_mul_cancel_left₀ (hc i) _

theorem project (q : ℕ → ℂ[X]) (hm : ∀ i, (q i).Monic) (hn : ∀ i, (q i).natDegree = N) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℂ) (z : ℂ) (Q : ℂ[X]), StrictMono φ ∧
      (∀ i, c i ≠ 0) ∧ Tendsto c atTop (𝓝 z) ∧ Converges (fun i => C (c i) * q (φ i)) Q ∧
      Q.coeff N = z ∧ Q ≠ 0 := by
  obtain ⟨φ,c,z,a,Q,hφ,hc,hz,ha,hQ,hne⟩ :=
    compact (fun _ => 0) q (fun i => (hn i).le)
  have h0 : a = 0 := tendsto_nhds_unique ha (by simp)
  have hu : Q.coeff N = z := by
    refine tendsto_nhds_unique (hQ.2 N) (hz.congr' (Eventually.of_forall ?_))
    intro i
    simp only [coeff_C_mul,←hn (φ i),coeff_natDegree,(hm _).leadingCoeff,mul_one]
  refine ⟨φ,c,z,Q,hφ,hc,hz,hQ,hu,fun h => ?_⟩
  rw [h,coeff_zero] at hu
  exact hne.elim (fun hn => hn hu.symm) (fun he => he.elim (fun h' => h' h0) (fun h' => h' h))

end XXZ.Step61.Orbit

