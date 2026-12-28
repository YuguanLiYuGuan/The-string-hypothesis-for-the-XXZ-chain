import Bridge.CluLink

/-! The two bounds in thermal/03_gibbs.tex, lines 127–136.
Use the finite-chain link estimates proved in Bridge.CluLink. The
observables in the two intervals need not have the same support length.
The distance is measured in links. Counting only the intervening sites
also gives a valid, slightly weaker estimate. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Product Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster
open XXZ.StringsIX.Resonance.Model
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator

/-- Place the left interval in the prefix ending at site y and the right
interval in the suffix starting at site a. The ordering is immaterial
for the norm of the sesquilinear covariance. -/
theorem connected_intervals_of_links {T c γ : ℝ} {H : Product.State}
    (h : LinkClustering T c γ) (hc : 0 < c) (hg : 0 < γ) (hH : LinkChain T H)
    {n x y a t m : ℕ} (hs : IsSelfAdjoint (H n)) {X Y : Physical n}
    (hx : x < n) (ha : a < n) (hX : ActsOn n x y X) (hY : ActsOn n a t Y)
    (hgap : (y < a ∧ y+m ≤ a) ∨ (t < x ∧ t+m ≤ x)) :
    ‖connected (H n) X Y‖ ≤ c * ‖X‖ * ‖Y‖ * Real.exp (-γ*m) := by
  have left {x y a t : ℕ} {U V : Physical n} (ha : a < n)
      (hU : ActsOn n x y U) (hV : ActsOn n a t V) (hy : y < a ∧ y+m ≤ a) :
      ‖connected (H n) U V‖ ≤ c * ‖U‖ * ‖V‖ * Real.exp (-γ*m) := by
    refine (h H hH n (y+1) a (by omega) hy.1 ha U V
      (prefix_of_acts hU (by omega) (by omega))
      (suffix_of_acts hV le_rfl ha.le)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (show m ≤ a-(y+1)+1 by omega))
      (neg_nonpos.mpr hg.le)
  rcases hgap with hl | hr
  · exact left ha hX hY hl
  rw [norm_connected_swap hs, mul_right_comm c]
  exact left hx hY hX hr

/-- The same two constants in (3.3) work throughout each bounded
box of real parameters. Both orientations and general local matrices
are allowed, including non-Hermitian observables. -/
theorem gibbs_cluster_box (R : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ b w Δ : ℝ, |b| ≤ R → |w| ≤ R → |Δ| ≤ R →
      let H := freeExponent b w Δ
      (∀ (o : Bool) (X : (k : ℕ) → Physical (k+1)),
        ∀ (n k l : ℕ) (i : Fin (n-k)), l ≤ i.val → i.val + l < n-k →
          let A := translates o X n k i
          ‖mean (H n) A - bulkMean H (translates o X) k‖ ≤
            C^(k+2) * ‖A‖ * Real.exp (-γ*l)) ∧
      (∀ (n x y a t m : ℕ) (A B : Physical n), x ≤ y → a ≤ t → x < n → a < n →
        ActsOn n x y A → ActsOn n a t B →
        ((y < a ∧ y+m ≤ a) ∨ (t < x ∧ t+m ≤ x)) →
        let ρ := state (H n)
        ‖(ρ * (A*B)).trace - (ρ*A).trace * (ρ*B).trace‖ ≤
          C^((y+1-x)+(t+1-a)+1) * ‖A‖ * ‖B‖ * Real.exp (-γ*m)) := by
  obtain ⟨c,γ,κ,μ,τ,hc,hγ,hκ,hμ,hτ,hcorr,hp⟩ :=
    TBA.Bridge.Clu.bergamaschiChen _ (linkTemperature_pos R R R)
  let B := max 2 (κ * (1+c))
  let δ := min (μ * Real.log 2) (γ * τ)
  have hB : 2 ≤ B := le_max_left ..
  have hδ : 0 < δ := lt_min (mul_pos hμ (Real.log_pos (by norm_num))) (mul_pos hγ hτ)
  let D := max 1 (Cluster.cost B δ)
  have hD : 1 ≤ D := le_max_left ..
  let C := max D c
  have hC : 1 ≤ C := hD.trans (le_max_left ..)
  refine ⟨C,min (δ/2) γ,hC,lt_min (half_pos hδ) hγ,?_⟩
  intro b w Δ hb hw hΔ
  have hR : 0 ≤ R := le_trans (abs_nonneg _) hb
  have hlinks : LinkChain (linkTemperature R R R) (freeExponent b w Δ) := by
    apply free_links (linkTemperature_pos ..)
    unfold linkTemperature pairBound
    rw [abs_of_nonneg hR,abs_mul,abs_mul,abs_of_nonneg hR]
    have hw' : |w| ≤ R + 1 := by linarith
    gcongr
  dsimp only
  constructor
  · intro o X
    have he := prefix_deletion (hp _ hlinks) hB (marginal_decay hc hγ hκ hμ hτ)
    obtain ⟨a,ha⟩ := he.one (by linarith : 0 ≤ B) hδ o X
    rw [bulk_unique (half_pos hδ) (translates_inserted o X) ha]
    exact ha.enlarge (zero_le_one.trans hD) (le_max_left ..) (min_le_left ..)
  intro n x y a t m A Y _ _ hx ha hA hB hgap
  have he := connected_intervals_of_links hcorr hc hγ hlinks
    (free_self b w Δ n) hx ha (acts_adjoint hA) hB hgap
  simp only [connected,conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at he
  have hp : c ≤ C^((y+1-x)+(t+1-a)+1) := by
    refine (le_max_right D c).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ hC
      (show 1 ≤ (y+1-x)+(t+1-a)+1 by omega)
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (norm_nonneg A)) (norm_nonneg Y))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right (δ/2) γ)) (Nat.cast_nonneg m)))
    (Real.exp_pos _).le (by have := hc.le.trans hp; positivity))

/-- Both inequalities of (3.3) hold with common constants for fields w
near z. In the first estimate d = k+1 and l is a lower bound on the
distance from either end. In the second d = y+1-x and e = t+1-a.
The finite-chain expectation of AB has no adjoint on A. -/
theorem gibbs_local_observables (b z Δ : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ w in 𝓝 z,
      let H := freeExponent b w Δ
      (∀ X : (k : ℕ) → Physical (k+1), (∀ k, Preserves (X k)) →
        ∀ (n k l : ℕ) (i : Fin (n-k)), l ≤ i.val → i.val + l < n-k →
          let A := translates false X n k i
          ‖mean (H n) A - bulkMean H (translates false X) k‖ ≤
            C^(k+2) * ‖A‖ * Real.exp (-γ*l)) ∧
      (∀ (n x y a t m : ℕ) (A B : Physical n), x ≤ y → a ≤ t → x < n → a < n →
        ActsOn n x y A → ActsOn n a t B →
        ((y < a ∧ y+m ≤ a) ∨ (t < x ∧ t+m ≤ x)) →
        let ρ := state (H n)
        ‖(ρ * (A*B)).trace - (ρ*A).trace * (ρ*B).trace‖ ≤
          C^((y+1-x)+(t+1-a)+1) * ‖A‖ * ‖B‖ * Real.exp (-γ*m)) := by
  let R := |b| + |z| + |Δ| + 1
  obtain ⟨C,γ,hc,hg,h⟩ := gibbs_cluster_box R
  refine ⟨C,γ,hc,hg,?_⟩
  filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
  change dist w z < 1 at hw
  rw [Real.dist_eq] at hw
  obtain ⟨h₁,h₂⟩ := h b w Δ (by unfold R; linarith [abs_nonneg z, abs_nonneg Δ])
    (by unfold R; linarith [abs_sub_abs_le_abs_sub w z,abs_nonneg b,abs_nonneg Δ])
    (by unfold R; linarith [abs_nonneg b,abs_nonneg z])
  exact ⟨fun X _ => h₁ false X,h₂⟩

/-- The interface used for the truncated replacement observables counts
sites strictly between the intervals. Its first entry is adjointed. -/
theorem gibbs_interval_decay (b z Δ : ℝ) :
    IntervalDecay (freeExponent b z Δ) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := gibbs_local_observables b z Δ
  refine ⟨C,γ,hC,hγ,?_⟩
  intro n x y a t m X Y hxy hat hx ha hX hY hg
  simpa only [connected,conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] using
    h.self_of_nhds.2 n x y a t m Xᴴ Y hxy hat hx ha (acts_adjoint hX) hY (by omega)

#print axioms connected_intervals_of_links
#print axioms gibbs_cluster_box
#print axioms gibbs_local_observables
#print axioms gibbs_interval_decay

end XXZ.AnnalsGibbs.Original
end
