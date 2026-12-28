import ProofPropagationBox
import Bridge.StepsLocalLimit
import Bridge.StepsFrac
import AnnalsGibbs.OpEqSpin

/-! Thermal/03_gibbs.tex:2–4. The cost of conditioning at zero field.
The constants below allow the couplings, boundary fields and twist to vary
with length. Only the distance from half filling must stay positive. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Uniform
open Filter Gibbs Gibbs.Bond Product TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 900000

/-- Continuity in the two interaction parameters at a fixed field. -/
theorem continuous_pressure (z : ℝ) :
    Continuous (fun q : ℝ × ℝ => pressure q.1 q.2 z) := by
  simp_rw [gibbs_pressure]
  have hc := Propagation.continuous_radius.comp
    (show Continuous (fun q : ℝ × ℝ => (q.2,q.1,z)) by fun_prop)
  simp only [Function.comp_def, Propagation.radius] at hc
  exact (hc.log (fun q => (lambda_pos q.1 q.2 z).ne')).sub continuous_const

/-- The pressure difference at a small positive field beats δ times that
field. The field may depend on the interaction parameters, but the gap
has a strictly positive lower bound on a compact set. -/
theorem uniform_gap {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ q ∈ K, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      pressure q.1 q.2 t - pressure q.1 q.2 0 ≤ t*δ - γ := by
  let P (q : ℝ × ℝ) (γ : ℝ) := ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    pressure q.1 q.2 t - pressure q.1 q.2 0 ≤ t*δ - γ
  have mono (q) {γ γ' : ℝ} (hle : γ' ≤ γ) (h : P q γ) : P q γ' := by
    obtain ⟨t,ht,ht',hc⟩ := h
    exact ⟨t,ht,ht',hc.trans (sub_le_sub_left hle _)⟩
  refine hK.induction_on (p:=fun S => ∃ γ : ℝ, 0 < γ ∧ ∀ q ∈ S, P q γ)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T h ⟨γ,hγ,hT⟩
    exact ⟨γ,hγ,fun q hq => hT q (h hq)⟩
  · rintro S T ⟨u,hu,hS⟩ ⟨v,hv,hT⟩
    refine ⟨min u v,lt_min hu hv,?_⟩
    rintro q (h|h)
    · exact mono q (min_le_left _ _) (hS q h)
    · exact mono q (min_le_right _ _) (hT q h)
  intro q _
  let f := pressure q.1 q.2
  have hd : HasDerivAt f 0 0 := by simpa [f] using half_filling q.2 q.1
  have hs := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    (hd.hasDerivWithinAt (s:=Set.Ioi 0))
  obtain ⟨t,ht,ht',hf⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)) |>.and
      (hs.eventually (gt_mem_nhds hδ)))).exists
  have ht0 : 0 < t := ht
  have hlt : slope f 0 t < δ := hf
  rw [slope_def_field,sub_zero,div_lt_iff₀ ht0,mul_comm δ] at hlt
  let γ := (t*δ - (f t - f 0))/2
  have hγ : 0 < γ := half_pos (sub_pos.mpr hlt)
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 q, P p γ := by
    have hu : f t - f 0 < t*δ-γ := by unfold γ; linarith
    filter_upwards [(((continuous_pressure t).sub (continuous_pressure 0)).tendsto q).eventually
      (gt_mem_nhds hu)] with p hp
    exact ⟨t,ht0,ht',le_of_lt hp⟩
  exact ⟨{p | P p γ}, mem_nhdsWithin_of_mem_nhds hnear,γ,hγ,fun _ h => h⟩

private theorem free_zero {δ γ t b Δ J : ℝ} {L M : ℕ}
    (hL : 0 < L) (hm : δ ≤ |(M:ℝ)/L-1/2|) (ht : 0 < t)
    (hg : pressure b Δ t - pressure b Δ 0 ≤ t*δ - γ)
    (hJ : 16*(t+pairBound b Δ) ≤ J) :
    mass M (freeExponent b 0 Δ L) ≤ Real.exp (2*uniformCost J - γ*L) := by
  let a := (M:ℝ)/L-1/2
  let u := if 0 ≤ a then t else -t
  have haux : |u| = t ∧ pressure b Δ u = pressure b Δ t ∧ u*a = t*|a| := by
    unfold u
    split
    · rename_i ha
      simp [abs_of_nonneg ha,abs_of_pos ht]
    · rename_i ha
      simp [abs_of_neg (not_le.mp ha),abs_of_pos ht,pressure_even]
  have h₀ : 16*Bond.size b 0 Δ ≤ J := by unfold Bond.size; rw [abs_zero]; linarith
  have h₁ : 16*Bond.size b u Δ ≤ J := by unfold Bond.size; rwa [haux.1]
  rw [mass_change b Δ 0 u]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (mass_upper _ (free_self ..))).trans
    (Real.exp_le_exp.mpr (by
      have hl := (abs_le.mp ((pressure_rate b Δ 0 h₀).2 L hL)).1
      have hu := (abs_le.mp ((pressure_rate b Δ u h₁).2 L hL)).2
      have hd : pressure b Δ u - pressure b Δ 0 - u*a ≤ -γ := by
        rw [haux.2.1,haux.2.2]
        have ha : δ ≤ |a| := hm
        linarith [mul_le_mul_of_nonneg_left ha ht.le]
      have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
      have he : a * L = (M:ℝ)-L/2 := by unfold a; field_simp
      have hs := mul_le_mul_of_nonneg_right hd hL'.le
      rw [sub_mul,mul_assoc u,he] at hs
      linarith only [hl,hu,hs]))

theorem positive_mass {L M : ℕ} {K : Physical L} (hK : IsSelfAdjoint K) (hM : M ≤ L) :
    0 < mass M K := by
  obtain ⟨s⟩ := Q.Generic.sector_index_nonempty hM
  let x := Q.Generic.sectorEquiv L M s
  rw [sector_diagonal]
  have hp : 0 < diagProb K x.val := by
    unfold diagProb
    rw [state_diagonal_re]
    exact mul_pos (inv_pos.mpr (partition_pos hK))
      ((Real.exp_pos _).trans_le (exp_diagonal_bounds hK le_rfl x.val).1)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun w => atCount (diagProb K) M w)
    (fun w _ => ?_) (Finset.mem_univ x.val))
  · simpa [atCount,x.property] using hp
  · unfold atCount
    split
    exacts [diag_nonneg hK w,le_rfl]

/-- Away from half filling the probability of any nonempty sector is
exponentially small at zero field. The reciprocal is the normalization
factor in the conditional state. -/
theorem zero_field (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ b Δ gL gR φ : ℝ,
    |b| ≤ R → |Δ| ≤ R → |gL| ≤ R → |gR| ≤ R → ∀ (per : Bool) (L M : ℕ),
    0 < L → M ≤ L → δ ≤ |(M:ℝ)/L-1/2| →
    let P := mass M (exponent b 0 Δ gL gR φ per L)
    0 < P ∧ P ≤ C * Real.exp (-(γ*L)) ∧ Real.exp (γ*L) / C ≤ 1/P := by
  obtain ⟨γ,hγ,hu⟩ := uniform_gap hδ ((isCompact_Icc (a:=-R) (b:=R)).prod
    (isCompact_Icc (a:=-R) (b:=R)))
  let J := 16*(1+pairBound R R)
  let K := 16*pairBound R R + (2*R*R+2*R*R)
  let C := cutPrice K * Real.exp (2*uniformCost J)
  have hC : 0 < C := by unfold C cutPrice; positivity
  refine ⟨C,γ,hC,hγ,?_⟩
  intro b Δ gL gR φ hb hΔ hgL hgR per L M hL hM hd
  have hR := (abs_nonneg b).trans hb
  have hbΔ := pairBound_mono hb hΔ
  have hend (g : ℝ) (hg : |g| ≤ R) : |2*b*g| ≤ 2*R*R := by
    rw [abs_mul,abs_mul,abs_two]
    gcongr
  have hK : bound b 0 Δ gL gR ≤ K := by
    unfold bound Bond.size K
    rw [abs_zero, zero_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hbΔ (by norm_num))
      (add_le_add (hend gL hgL) (hend gR hgR))
  obtain ⟨t,ht,ht',hg⟩ := hu (b,Δ) ⟨abs_le.mp hb,abs_le.mp hΔ⟩
  have h₁ := free_zero hL hd ht hg (by unfold J; linarith : 16*(t+pairBound b Δ) ≤ J)
  have hP := positive_mass (exponent_self b 0 Δ gL gR φ per L) hM
  have h₂ : mass M (exponent b 0 Δ gL gR φ per L) ≤ C * Real.exp (-(γ*L)) := by
    apply (mass_free hK φ per L M).1.trans
    unfold C
    rw [mul_assoc,
      ← Real.exp_add,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left h₁ (by unfold cutPrice; positivity)
  refine ⟨hP,h₂,?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at h₂
  rw [div_le_div_iff₀ hC hP,mul_comm,one_mul]
  exact h₂

#print axioms uniform_gap
#print axioms positive_mass
#print axioms zero_field
end XXZ.AnnalsGibbs.Original.Uniform
end
