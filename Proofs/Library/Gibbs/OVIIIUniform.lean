import AnnalsGibbs.OVIIIBasis
import AnnalsGibbs.PVIIIWidth

/-! Open chain. Choose the common basis before choosing the strip,
the compact subset and the inverse temperature. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Filter WithLp Matrix
open Step61.Site.Fusion.Spin.MetricForm.Line Product.PassNorm
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
variable (e : Ends) {M : ℕ} {m : ℕ → ℕ} {b : Bool} {δ : ℝ}

def AllLevels (B : Bases m) (τ : Values m) : Prop :=
  e.Lines B τ ∧ (∀ᶠ L in atTop, ∀ i,
    reduced (Real.cos e.α) e.plus e.minus 0 false L *ᵥ ofLp (liftVector (B L i)) =
      (meanEnergy e.α e.plus e.minus (liftVector (B L i)) : ℂ) • ofLp (liftVector (B L i))) ∧
  ∀ L i, ∀ v : ℂ, v.re ≠ 0 → ∀ n,
    op (e.pMatrix L n v) (liftVector (B L i)) =
      e.P L (n+2) (τ L i) v • liftVector (B L i)

theorem all_levels (m : ℕ → ℕ) (hc : Complex.sinh e.η ≠ 0) :
    ∃ B : Bases m, ∃ τ : Values m, e.AllLevels B τ := by
  obtain ⟨B,τ,hB⟩ := e.lines m
  exact ⟨B,τ,hB,energy_on_basis hc (e.joint hB),fun L i _ hv _ => e.matrix_action hv (hB L i).1⟩

theorem strip_control {B : Bases m} {τ : Values m} (hB : e.AllLevels B τ)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m) (hα : 0 ≤ e.α)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*e.α) * Real.sin (((M+2-k:ℕ):ℝ)*e.α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*e.α-j*Real.pi|)
    {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Twisted.strip M b e.α δ) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ Twisted.strip M b e.α δ ∧
      (∃ C : ℝ, ∀ v ∈ U, ∀ L, ‖e.pMatrix L M v‖ ≤ C) ∧
      ∃ γ : ℝ, Control (e.prob coupling B) (fun L i v => e.P L (M+2) (τ L i) v - 1) U γ ∧
        (∀ q : ℕ, (M+2:ℝ)*e.α = q*Real.pi →
          Control (e.prob coupling B) (fun L i => e.X L M (τ L i)) U γ) := by
  have hη : Complex.sinh e.η ≠ 0 := Twisted.sinh_ne hp
  obtain ⟨W,hw,hk',hs',hc⟩ := Twisted.compact_cover hk hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let r := fun s : W => 2*s.val.re
  let y := fun s : W => Twisted.height M b e.α s.val
  let w : interior W → W := Set.inclusion interior_subset
  have ht : Continuous w := continuous_subtype_val.subtype_mk _
  have hv (z : interior W) : e.strip M b r y (w z) = z :=
    Twisted.recover_point M b e.α z
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y Twisted.height; fun_prop
  have hne (s : W) : r s ≠ 0 := mul_ne_zero two_ne_zero (hs' s.property).1
  have had (s : W) : Admissible (M+1) b e.α (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (hs' s.property).2
  obtain ⟨C,hC⟩ := e.operator_bound hη hr hy had hne
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',⟨C,?_⟩,?_⟩
  · intro v hue
    obtain ⟨s,rfl⟩ := hc v hue
    exact hC s
  by_cases he : Real.sin ((M+2:ℝ)*e.α) = 0
  · obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp he
    have h0 : 0 ≤ (j:ℝ) := nonneg_of_mul_nonneg_left (hj.symm ▸
      (show 0 ≤ (M+2:ℝ)*e.α by positivity)) Real.pi_pos
    have hj' : (M+2:ℝ)*e.α = (j.toNat:ℝ)*Real.pi := by
      have hn : 0 ≤ j := by exact_mod_cast h0
      rw [← hj,← Int.cast_natCast,Int.toNat_of_nonneg hn]
    obtain ⟨γ,hX,hP⟩ :=
      e.last_for_basis hj' coupling hm hint hη hr hy had hne isOpen_interior ht hv hB.1
    exact ⟨γ,hP,fun _ _ => hX⟩
  · suffices h : ∀ t, Valid (M+1) b e.α (y t) by
      obtain ⟨γ,hP⟩ := e.for_basis coupling hm hint hη hr hy h hne isOpen_interior ht hv hB.1
      refine ⟨γ,hP,?_⟩
      intro q hq
      exact (he (by rw [hq,Real.sin_nat_mul_pi])).elim
    intro t
    refine ⟨?_,(had t).positive,(had t).shifted⟩
    intro k hk hkm
    by_cases hlt : k ≤ M+1
    · simpa using (had t).shifted k hk hlt 0 (by simp)
    · have eq : k = M+2 := by omega
      simpa [eq] using he

#print axioms all_levels
#print axioms strip_control
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
