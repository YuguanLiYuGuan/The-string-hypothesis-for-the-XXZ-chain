import AnnalsGibbs.ClaudeTBAScatF

/-!
Theorem 7.1 for the easy-plane tables, equivalence of the two systems: densities 0 < ρ_i < T_i whose
potentials log((T_i - ρ_i)/ρ_i) lie in the class of Section 4.4 satisfy (7.5) and (7.6) if and only if
they are the equilibrium densities.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

variable {α : ℝ} {N : ℕ∞}

/-- ℓ_i = log((T_i - ρ_i)/ρ_i). -/
def ellD (T ρ : Species → ℝ → ℝ) (i : Species) (x : ℝ) : ℝ := Real.log ((T i x - ρ i x) / ρ i x)

theorem fill_of_ell {T ρ : ℝ} (h1 : 0 < ρ) (h2 : ρ < T) :
    ρ = T * (1 + Real.exp (Real.log ((T - ρ) / ρ)))⁻¹ := by
  have h3 : 0 < T - ρ := by linarith
  have h4 : T ≠ 0 := (h1.trans h2).ne'
  rw [Real.exp_log (div_pos h3 h1)]
  have h5 : 1 + (T - ρ) / ρ = T / ρ := by field_simp; ring
  rw [h5]; field_simp

theorem coupled_iff (hL : IsLen α N) (b : ℝ) {z : ℝ} (hz : z ≤ 0) {T ρ : Species → ℝ → ℝ}
    (iT : ∀ i : Sp N, Integrable (T i)) (iρ : ∀ i : Sp N, Integrable (ρ i))
    (h0 : ∀ i : Sp N, ∀ᵐ x, 0 < ρ i x ∧ ρ i x < T i x) (hc : PotClass N α z (ellD T ρ)) :
    (∀ i : Sp N, (Summable fun j : Sp N => ∫ x, |conv (B α i j) (ρ j) x|) ∧
      (∀ᵐ x, HasSum (fun j : Sp N => conv (B α i j) (ρ j) x) (i.1.a α x - i.1.sg α * T i x)) ∧
      ∀ᵐ x, HasSum (fun j : Sp N => j.1.sg α *
          conv (B α i j) (fun y => Real.log (1 + Real.exp (-ellD T ρ j y))) x)
        (ellD T ρ i x + z * i.1.len α - ampl α b * i.1.a α x)) ↔
    ∀ i : Sp N, T i =ᵐ[volume] TS α b z i ∧ ρ i =ᵐ[volume] rS N α b z i := by
  have h0' : ∀ i : Sp N, ∀ᵐ x, 0 ≤ ρ i x ∧ ρ i x ≤ T i x := fun i =>
    (h0 i).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
  constructor
  · intro h
    obtain ⟨hT, hnl⟩ := (potentials_iff hL b hz hc).1 fun i => (h i).2.2
    have he := pot_unique hL b hc hT hnl
    obtain ⟨hV, hU⟩ := (densities_iff hL iT iρ h0').1 fun i => ⟨(h i).1, (h i).2.1⟩
    have eN : ∀ J : ℕ, (J:ℕ∞) = N → N.toNat = J := fun J hJ => by rw [← hJ]; rfl
    have mV : ∀ J : ℕ, (J:ℕ∞) = N → 1 ≤ J := fun J hJ => (hL.last J hJ.symm).1
    -- the filling fractions are those of the equilibrium
    have hfU : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, ρ (U j) x = T (U j) x * thE N α b z j x := by
      intro j a b'
      filter_upwards [h0 ⟨U j, a, b'⟩, he ⟨U j, a, b'⟩] with x h1 h2
      have h3 := fill_of_ell h1.1 h1.2
      change ellD T ρ (U j) x = ellS N α b z (U j) x at h2
      rw [ellS_U hL b z a b'] at h2
      change ρ (U j) x = T (U j) x * (1 + Real.exp (ellD T ρ (U j) x))⁻¹ at h3
      rw [h3, h2, thE_ell]
    have hfV : ∀ j : ℕ, (j:ℕ∞) = N → ∀ᵐ x, ρ (V j) x = T (V j) x * thm α z j (lE α b z j x) := by
      intro j b'
      have a := mV j b'
      filter_upwards [h0 ⟨V j, a, b'⟩, he ⟨V j, a, b'⟩] with x h1 h2
      have h3 := fill_of_ell h1.1 h1.2
      change ellD T ρ (V j) x = ellS N α b z (V j) x at h2
      rw [ellS_V hL b z a b'] at h2
      change ρ (V j) x = T (V j) x * (1 + Real.exp (ellD T ρ (V j) x))⁻¹ at h3
      rw [h3, h2, thm_ell]
    have C : Competitor α N (fun j => T (U j)) (fun j => ρ (U j)) (ρ (V N.toNat)) := by
      refine ⟨fun j a b' => iT ⟨U j, a, b'⟩, fun j a b' => iρ ⟨U j, a, b'⟩, fun j b' => ?_,
        fun j a b' => h0' ⟨U j, a, b'⟩, fun j b' => ?_, hU⟩
      · rw [eN j b']; exact iρ ⟨V j, mV j b', b'⟩
      · rw [eN j b']
        filter_upwards [h0' ⟨V j, mV j b', b'⟩, hV j b'] with x h1 h2
        rw [← h2]; exact h1
    have hf : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, ρ (U j) x = T (U j) x * thE N α b z j x ∧
        ((j:ℕ∞) = N → ρ (V N.toNat) x = T (U j) x * thm α z j (lE α b z j x)) := by
      intro j a b'
      by_cases hj : (j:ℕ∞) = N
      · filter_upwards [hfU j a b', hfV j hj, hV j hj] with x h1 h2 h3
        refine ⟨h1, fun _ => ?_⟩
        rw [eN j hj, h2, h3]
      · filter_upwards [hfU j a b'] with x h1 using ⟨h1, fun h2 => absurd h2 hj⟩
    have hTU : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → T (U j) =ᵐ[volume] TE α b z j := fun j a b' =>
      C.densities hL b z hf a b'
    rintro ⟨i, hi⟩
    cases i with
    | U j =>
      refine ⟨hTU j hi.1 hi.2, ?_⟩
      filter_upwards [hTU j hi.1 hi.2, hfU j hi.1 hi.2] with x h1 h2
      change ρ (U j) x = rhoE N α b z j x
      rw [h2, h1]; rfl
    | V j =>
      have h3 : T (V j) =ᵐ[volume] TE α b z j := (hV j hi.2).trans (hTU j hi.1 hi.2.le)
      refine ⟨h3, ?_⟩
      filter_upwards [h3, hfV j hi.2] with x h1 h2
      change ρ (V j) x = TE α b z j x * thm α z j (lE α b z j x)
      rw [h2, h1]
  · intro h i
    have eB : ∀ (x : ℝ) (j : Sp N), conv (B α i j) (ρ j) x = conv (B α i j) (rS N α b z j) x :=
      fun x j => conv_congr_ae (h j).2 x
    have eR : ∀ (x : ℝ) (j : Sp N),
        conv (B α i j) (fun y => Real.log (1 + Real.exp (-ellD T ρ j y))) x =
          conv (B α i j) (RS N α b z j) x := fun x j => by
      refine conv_congr_ae ?_ x
      filter_upwards [(h j).1, (h j).2] with y a1 a2
      unfold RS ellS ellD
      rw [a1, a2]
    refine ⟨?_, ?_, ?_⟩
    · simp only [eB]; exact absD hL b z i
    · filter_upwards [(h i).1] with x a1
      simp only [eB]; rw [a1]; exact coupledD hL b z i x
    · filter_upwards [(h i).1, (h i).2] with x a1 a2
      simp only [eR]
      have e : ellD T ρ i x = ellS N α b z i x := by unfold ellS ellD; rw [a1, a2]
      rw [e]; exact coupledL hL b hz i x

#print axioms coupled_iff
end XXZ.AnnalsGibbs.TBA.Plane
end
