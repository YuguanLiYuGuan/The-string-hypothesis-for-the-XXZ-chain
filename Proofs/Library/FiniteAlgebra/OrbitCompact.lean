import XXZ.PhaseThreeOrbitSecant

/-! Compactness in coefficient space. Both normalizations of Step 61 §3
use the same compact sphere, with two additional scalar coordinates. -/
noncomputable section
open Polynomial Complex Finset Filter
open scoped Topology
namespace XXZ.Step61.Orbit
variable {q r : ℕ → ℂ[X]} {Q R : ℂ[X]} {a : ℂ} {u : ℕ → ℂ}

theorem Converges.reindex (h : Converges q Q) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Converges (q ∘ φ) Q := by
  obtain ⟨N,hN⟩ := h.1
  exact ⟨⟨N,hφ.tendsto_atTop.eventually hN⟩,fun j => (h.2 j).comp hφ.tendsto_atTop⟩

theorem Converges.smul (h : Converges q Q) (hs : Tendsto u atTop (𝓝 a)) :
    Converges (fun i => C (u i) * q i) (C a * Q) := by
  obtain ⟨N,hN⟩ := h.1
  refine ⟨⟨N,hN.mono fun i hi => (natDegree_C_mul_le _ _).trans hi⟩,?_⟩
  intro j
  simp only [coeff_C_mul]
  exact hs.mul (h.2 j)

theorem Converges.add (h : Converges q Q) (hr : Converges r R) :
    Converges (fun i => q i + r i) (Q+R) := by
  obtain ⟨M,hM⟩ := h.1
  obtain ⟨N,hN⟩ := hr.1
  refine ⟨⟨max M N,?_⟩,fun j => ?_⟩
  · filter_upwards [hM,hN] with i hi hj
    exact (natDegree_add_le _ _).trans (max_le_max hi hj)
  · simp only [coeff_add]
    exact (h.2 j).add (hr.2 j)

theorem Converges.eq {u : ℕ → ℂ[X]} (h : Converges q Q) (he : ∀ᶠ i in atTop, q i = u i) :
    Converges u Q := by
  obtain ⟨N,hN⟩ := h.1
  refine ⟨⟨N,?_⟩,fun j => (h.2 j).congr' (he.mono fun i hi => by rw [hi])⟩
  filter_upwards [hN,he] with i hi hj
  rwa [← hj]

theorem Converges.bound_of_known (h : Converges q Q) {N : ℕ}
    (hb : ∀ i, (q i).natDegree ≤ N) : Q.natDegree ≤ N := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply tendsto_nhds_unique (h.2 j)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
    (coeff_eq_zero_of_natDegree_lt ((hb i).trans_lt hj)).symm)

theorem compact {N : ℕ} (u : ℕ → ℂ) (q : ℕ → ℂ[X]) (hd : ∀ i, (q i).natDegree ≤ N) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℂ) (e a : ℂ) (Q : ℂ[X]),
      StrictMono φ ∧ (∀ i, c i ≠ 0) ∧ Tendsto c atTop (𝓝 e) ∧
      Tendsto (fun i => c i * u (φ i)) atTop (𝓝 a) ∧
      Converges (fun i => C (c i) * q (φ i)) Q ∧ (e ≠ 0 ∨ a ≠ 0 ∨ Q ≠ 0) := by
  let V := ℂ × ℂ × (Fin (N+1) → ℂ)
  let w (i : ℕ) : V := (1,u i,fun j => (q i).coeff j.val)
  have hne (i : ℕ) : w i ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  let c (i : ℕ) := (‖w i‖ : ℂ)⁻¹
  let z (i : ℕ) := c i • w i
  have hz (i) : z i ∈ Metric.sphere 0 1 := by
    simp [z,c,norm_smul,Complex.norm_real,norm_ne_zero_iff.mpr (hne i)]
  obtain ⟨⟨e,a,p⟩,hw,φ,hφ,ht⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq hz
  rw [nhds_prod_eq,nhds_prod_eq] at ht
  let b : ℕ → ℂ := fun j => if h : j < N+1 then p ⟨j,h⟩ else 0
  let Q := Auxiliary.pack N b
  have hc (j) : Q.coeff j = b j := Auxiliary.coeff_pack N b
    (fun i hi => dite_eq_right (by omega)) _
  refine ⟨φ,c ∘ φ,e,a,Q,hφ,fun i => by simp [c,hne],?_,?_,⟨⟨N,?_⟩,?_⟩,?_⟩
  · have h' : Tendsto (fun i => c (φ i) * 1) atTop (𝓝 e) := ht.fst
    simpa only [Function.comp_def,mul_one] using! h'
  · exact ht.snd.fst
  · exact Eventually.of_forall fun i => (natDegree_C_mul_le _ _).trans (hd _)
  · intro j
    simp only [coeff_C_mul,hc]
    by_cases hj : j < N+1
    · rw [show b j = p ⟨j,hj⟩ by simp only [b,dite_eq_left hj]]
      exact tendsto_pi_nhds.mp ht.snd.snd ⟨j,hj⟩
    · simp only [b,dite_eq_right hj]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun i => by
        dsimp only
        rw [coeff_eq_zero_of_natDegree_lt (show (q (φ i)).natDegree < j by
          have := hd (φ i);omega),mul_zero])
  · by_contra! h
    have hp : p = 0 := by
      funext j
      have h1 := hc j.val
      rw [h.2.2,coeff_zero] at h1
      simpa only [b,dite_eq_left j.isLt,Pi.zero_apply,Fin.eta] using h1.symm
    rw [h.1,h.2.1,hp] at hw
    change (0 : V) ∈ Metric.sphere 0 1 at hw
    simp at hw

end XXZ.Step61.Orbit

