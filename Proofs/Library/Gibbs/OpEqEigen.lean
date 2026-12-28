import AnnalsGibbs.OpEqPolynomial

/-! A nonzero component of the vector fixes the eigenvalue of the
original transfer matrix. At a zero of the factor used for clearing,
continuity recovers the original eigenvector identity. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L M : ℕ}

theorem avoid_product {I : Type} [Fintype I] (η u : ℂ) (v : I → ℂ) :
    ∀ᶠ h in 𝓝[≠] (0 : ℂ), poly η v Finset.univ (u+h) * t η (u+h) ≠ 0 := by
  have hp (i : I) : ∀ᶠ h in 𝓝[≠] (0 : ℂ),
      sinh (u+h-v i) * sinh (u+h+v i+η) ≠ 0 := by
    filter_upwards [avoid (u-v i),avoid (u+v i+η)] with h hd hs
    rw [show u+h-v i = u-v i+h by ring,show u+h+v i+η = u+v i+η+h by ring]
    exact mul_ne_zero hd hs
  filter_upwards [eventually_all.mpr hp,avoid2 (u+u+η)] with h hh ht
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hh i) ?_
  unfold t
  rwa [show u+h+(u+h)+η = u+u+η+(h+h) by ring]

theorem eigenvalue_of_product {J : Type} {w : J → ℂ} (hw : w ≠ 0)
    (D : ℂ → ℂ) (F : ℂ → J → ℂ) (R : ℂ → ℂ) (hf : Continuous F)
    (hd : ∀ u, ∀ᶠ h in 𝓝[≠] (0 : ℂ), D (u+h) ≠ 0)
    (he : ∀ u, D u • F u = R u • w) :
    ∃ τ : ℂ → ℂ, Continuous τ ∧ (∀ u, F u = τ u • w) ∧ (∀ u, D u * τ u = R u) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change w j ≠ 0 at hj
  let τ := fun u => F u j / w j
  have hc : Continuous τ := ((continuous_apply j).comp hf).div_const _
  have hτ (u) : D u * τ u = R u := by
    have k := congrFun (he u) j
    simp only [Pi.smul_apply,smul_eq_mul] at k
    unfold τ
    rw [← mul_div_assoc,div_eq_iff hj]
    exact k
  refine ⟨τ,hc,fun u => ?_,hτ⟩
  have ht : Tendsto (fun h : ℂ => u+h) (𝓝[≠] (0 : ℂ)) (𝓝 u) := by
    have hz : ContinuousAt (fun h : ℂ => u+h) 0 := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hz.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  refine tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto u).comp ht)
    (((hc.smul (continuous_const (y := w))).tendsto u).comp ht) ?_
  filter_upwards [hd u] with h hh
  apply smul_right_injective _ hh
  change D (u+h) • F (u+h) = D (u+h) • (τ (u+h) • w)
  rw [he,smul_smul,hτ]

variable {l : List (Fin L)} {η : ℂ} (θ : Fin L → ℂ) (p q : ℂ)

theorem continuous_transfer (l : List (Fin L)) (η : ℂ) (M : ℕ) :
    Continuous (transfer M l η θ p q) := by
  have hc := continuous_iff_continuousAt.mpr (fun u => tau_continuous θ p q u l η)
  exact hc.matrix_submatrix Subtype.val Subtype.val

/-- On the actual Bethe vector, produce one eigenvalue function valid
also at all roots of Q and all zeros of sinh(2u+η). -/
theorem eigenvalue (s : Sector L M) (v : s.val → ℂ)
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (hv : ∀ i j, i ≠ j → Regular η (v i) (v j)) (hb : Bethe η θ p q v)
    (ht : ∀ i, t η (v i) ≠ 0) (hr : ∀ i, r η (v i) ≠ 0)
    (hw : vector s (fun i => creation l η θ q (v i)) ≠ 0) :
    let ψ := vector s (fun i => creation l η θ q (v i))
    ∃ τ : ℂ → ℂ, Continuous τ ∧ (∀ u, transfer M l η θ p q u *ᵥ ψ = τ u • ψ) ∧
      (∀ u, t η u * τ u * poly η v Finset.univ u = numerator η θ p q v u) := by
  obtain ⟨τ,hc,hτ,hn⟩ := eigenvalue_of_product hw
    (fun u => poly η v Finset.univ u * t η u) _ (numerator η θ p q v)
    ((continuous_transfer θ p q l η M).matrix_mulVec continuous_const)
    (fun u => avoid_product η u v) (fun u => all_parameters θ p q u s v hl hall he hv hb ht hr)
  refine ⟨τ,hc,hτ,fun u => ?_⟩
  rw [← hn]
  ring

#print axioms avoid_product
#print axioms eigenvalue_of_product
#print axioms continuous_transfer
#print axioms eigenvalue
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
