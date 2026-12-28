import StringsIX.CompactIXLinks
import StringsIX.CompactIXPrefix

/-! Explicit mathematical inputs from Bergamaschi and Chen,
arXiv:2510.08533v2, Corollary I.2 and Lemma B.1 at q=1.
The constants in both statements depend only on the common inverse
temperature after the link Hamiltonians have been normalized.
The weak clustering estimate in the first input uses the ordinary
operator norm. The second is the expectation-value consequence of
the trace norm estimate on the retained prefix. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {b w z Δ B C γ D δ : ℝ} {H : Product.State} {n d : ℕ}

variable {κ μ τ : ℝ}

/-- The distance from the last vertex of the prefix to the first vertex
of the suffix counts links. Prefix and suffix may be adjacent. -/
def LinkClustering (B C γ : ℝ) : Prop :=
  ∀ H : Product.State, LinkChain B H → ∀ n i j : ℕ, 0 < i → i ≤ j → j < n →
    ∀ X Y : Physical n, OnPrefix i X → OnSuffix j Y →
      ‖connected (H n) X Y‖ ≤ C * ‖X‖ * ‖Y‖ * Real.exp (-γ * (j-i+1 : ℕ))

/-- Error in (B5), with the error function in (1.6) for the second term. -/
def marginalError (C γ κ μ τ : ℝ) (l : ℕ) : ℝ :=
  κ * (Real.exp (-μ*l*Real.log l) + C * Real.exp (-γ*(τ*l)))

/-- Two external estimates for one fixed effective temperature.
The link matrices may vary independently of the chain length. -/
def BergamaschiChen (B : ℝ) : Prop :=
  ∃ C γ κ μ τ : ℝ, 0 < C ∧ 0 < γ ∧ 0 < κ ∧ 0 < μ ∧ 0 < τ ∧
    LinkClustering B C γ ∧
    ∀ H : Product.State, LinkChain B H → PrefixEstimate H (marginalError C γ κ μ τ)

theorem links_two (h : LinkClustering B C γ) (hC : 0 < C) (hg : 0 < γ)
    (ht : LinkChain B H) (n : ℕ) (hs : IsSelfAdjoint (H n)) :
    TwoPoint (H n) (max 1 C) γ := by
  intro k m i j X Y hx hy hij
  have he (i j : Fin (n-k)) (X Y : Physical n)
      (hx : ActsOn n i.val (i.val+k) X) (hy : ActsOn n j.val (j.val+k) Y)
      (hij : i.val+k+m < j.val) :
      ‖connected (H n) X Y‖ ≤ C * ‖X‖ * ‖Y‖ * Real.exp (-γ*m) := by
    refine (h H ht n (i.val+k+1) j.val (by omega) (by omega) (by omega) X Y
      (prefix_of_acts hx (by omega) (by omega))
      (suffix_of_acts hy le_rfl (by omega))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast
      (show m ≤ j.val-(i.val+k+1)+1 by omega)) (neg_nonpos.mpr hg.le)
  refine le_trans (b:=C * ‖X‖ * ‖Y‖ * Real.exp (-γ*m)) ?_ ?_
  · rcases hij with hl|hr
    · exact he i j X Y hx hy hl
    rw [norm_connected_swap hs, mul_right_comm C]
    exact he j i Y X hy hx hr
  have hp : C ≤ (max 1 C)^(2*(k+1)+1) :=
    (le_max_right 1 C).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ (le_max_left 1 C)
        (show 1 ≤ 2*(k+1)+1 by omega))
  gcongr

theorem marginal_decay (hC : 0 < C) (hg : 0 < γ) (hk : 0 < κ) (hu : 0 < μ) (ht : 0 < τ)
    (q m : ℕ) (hm : 0 < m) (hq : 2*m ≤ q) :
    marginalError C γ κ μ τ (q+1) ≤
      max 2 (κ * (1+C)) * Real.exp (-min (μ * Real.log 2) (γ * τ)*m) := by
  let δ := min (μ * Real.log 2) (γ * τ)
  let l := ((q+1 : ℕ) : ℝ)
  have hl : 2 ≤ l := by unfold l; exact_mod_cast (show 2 ≤ q+1 by omega)
  have hml : (m : ℝ) ≤ l := by unfold l; exact_mod_cast (show m ≤ q+1 by omega)
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hl
  have hf : Real.exp (-μ*l*Real.log l) ≤ Real.exp (-δ*m) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_mul,neg_le_neg_iff,mul_right_comm μ]
    have hδ : δ ≤ μ * Real.log l :=
      (min_le_left ..).trans (mul_le_mul_of_nonneg_left hlog hu.le)
    have ha : 0 < Real.log l := (Real.log_pos (by linarith))
    exact mul_le_mul hδ hml (Nat.cast_nonneg _) (by positivity)
  have hs : Real.exp (-γ*(τ*l)) ≤ Real.exp (-δ*m) := by
    rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,←mul_assoc]
    exact mul_le_mul (min_le_right ..) hml (Nat.cast_nonneg _) (by positivity)
  calc
    _ ≤ κ * (Real.exp (-δ*m) + C * Real.exp (-δ*m)) :=
      mul_le_mul_of_nonneg_left (add_le_add hf (mul_le_mul_of_nonneg_left hs hC.le)) hk.le
    _ = κ * (1+C) * Real.exp (-δ*m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

theorem bulk_cited_at (hc : BergamaschiChen (linkTemperature b z Δ)) :
    uniformBulk b z Δ := by
  obtain ⟨C,γ,κ,μ,τ,hC,hg,hk,hu,ht,hcorr,hloc⟩ := hc
  let δ := min (μ * Real.log 2) (γ * τ)
  let D := max 2 (κ * (1+C))
  have hd : 0 < δ := lt_min (mul_pos hu (Real.log_pos (by norm_num))) (mul_pos hg ht)
  have hD : 2 ≤ D := le_max_left ..
  let K := max 1 (Cluster.cost D δ)
  have hK : 1 ≤ K := le_max_left ..
  refine ⟨max K (max 1 C),min (δ/2) γ,hK.trans (le_max_left ..),lt_min (half_pos hd) hg,?_⟩
  filter_upwards [nearby_links b z Δ] with w hw
  constructor
  · intro X _
    have he := prefix_deletion (hloc _ hw) hD (marginal_decay hC hg hk hu ht)
    obtain ⟨x,hx⟩ := he.one (by linarith : 0 ≤ D) hd false X
    rw [bulk_unique (half_pos hd) (translates_inserted false X) hx]
    exact hx.enlarge (zero_le_one.trans hK) (le_max_left ..) (min_le_left ..)
  intro n
  exact (links_two hcorr hC hg hw n (free_self b w Δ n)).enlarge
    (zero_le_one.trans (le_max_left ..)) (le_max_right ..) (min_le_right ..)

theorem bulk_cited (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) (b z Δ : ℝ) :
    uniformBulk b z Δ :=
  bulk_cited_at (hc _ (linkTemperature_pos b z Δ))

#print axioms XXZ.StringsIX.Resonance.Model.links_two
#print axioms XXZ.StringsIX.Resonance.Model.marginal_decay
#print axioms XXZ.StringsIX.Resonance.Model.bulk_cited_at
#print axioms XXZ.StringsIX.Resonance.Model.bulk_cited
end XXZ.StringsIX.Resonance.Model
end
