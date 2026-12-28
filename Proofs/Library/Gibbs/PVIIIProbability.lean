import AnnalsGibbs.PVIIIBasis

/-! Conditional estimates for p_D - 1 and the terminal C*/h₀.
The quotient trace accounts for p_D - 1 at ordinary and terminal
levels alike. The second observable uses the short auxiliary space. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ : ℝ} {m : ℕ → ℕ} {M : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
  {r y : Y → ℝ} {b : Bool} {U : Set ℂ} {B : Ends.Bases m} {τ : Ends.Values m}

def Covered (M : ℕ) (b : Bool) (α : ℝ) (r y : Y → ℝ) (U : Set ℂ) : Prop :=
  ∀ v ∈ U, ∃ s, point (M+1) b α (r s) (y s) = v

omit [TopologicalSpace Y] [CompactSpace Y] in
theorem Covered.off (hc : Covered M b α r y U) (hne : ∀ t, r t ≠ 0) :
    ∀ v ∈ U, v.re ≠ 0 := by
  intro v hv
  obtain ⟨s,rfl⟩ := hc v hv
  rw [point_re]
  exact div_ne_zero (hne s) two_ne_zero

theorem probability (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : sinh (grid α).η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hc : Covered M b α r y U) (hB : Lines α φ B τ) :
    ∃ γ : ℝ, Control (prob α φ coupling B)
      (fun L i v => P α φ L (M+2) (τ L i) v - 1) U γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  have hv := hc.off hne
  let V := fun L v i => Product.ScalarQuotient.entry (M+1) (anisotropy α)
    v (1 : Equiv.Perm (Fin L)) i i
  refine one_pass (B:=B) (V:=V) (f:=fun L i v => P α φ L (M+2) (τ L i) v - 1)
    coupling hint (energy_on_basis hη hB) ho (norm_coeff φ (M+1)) ?_ ?_ ?_
  · exact Eventually.of_forall fun L i =>
      (P_holomorphic α φ hv (hB L i).2.1 L (M+2)).sub (differentiableOn_const _)
  · refine Eventually.of_forall fun L v hU i => ?_
    have he := p_eigen (hv v hU) (hB L i).1 (M+1)
    obtain ⟨s,rfl⟩ := hc v hU
    dsimp only [V]
    rw [← trace_error (Product.Recovery.interior_nonzero (h s).positive)
      (scalar_ne_point _ b _ (y s) (hne s))]
    symm
    apply diag_eigen (lift_unit (B L) i)
    unfold op at he
    rw [op,map_sub,_root_.sub_apply,map_one,one_apply_eq_self,he,sub_smul,one_smul]
  intro Z C hρ
  obtain ⟨A,γ,hA,hγ,hd⟩ := compact_free_decay (continuous_const (y:=α)) hr hy h hne hρ
  refine ⟨A,γ,hA,hγ,?_⟩
  intro v hU t L i
  obtain ⟨s,rfl⟩ := hc v hU
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hd s t L false i i)

theorem short_probability {q : ℕ} (hp : (M+2:ℝ)*α = q*Real.pi)
    (coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hη : sinh (grid α).η ≠ 0) (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (ho : IsOpen U) (hc : Covered M b α r y U) (hB : Lines α φ B τ) :
    ∃ γ : ℝ, Control (prob α φ coupling B) (fun L i => X α φ L M (τ L i)) U γ := by
  let : ∀ L, Nonempty (Sector L (m L)) := fun L => sector_index_nonempty (hm L)
  have hv := hc.off hne
  let V := fun L v i => lastPass M (anisotropy α) v (1 : Equiv.Perm (Fin L)) i i
  refine one_pass (B:=B) (V:=V) (f:=fun L i => X α φ L M (τ L i))
    coupling hint (energy_on_basis hη hB) ho (norm_short φ M) ?_ ?_ ?_
  · exact Eventually.of_forall fun L i => X_holomorphic α φ hv (hB L i).2.1 L M
  · exact Eventually.of_forall fun L v hU i =>
      (diag_eigen (lift_unit (B L) i) (short_eigen (hv v hU) (hB L i).1 M)).symm
  intro Z C hρ
  obtain ⟨A,γ,hA,hγ,hd⟩ := Terminal.compact_row_decay hp hr hy h hne hρ
  refine ⟨A,γ,hA,hγ,?_⟩
  intro v hU t L i
  obtain ⟨s,rfl⟩ := hc v hU
  exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hd s t L false i i)

#print axioms probability
#print axioms short_probability
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
