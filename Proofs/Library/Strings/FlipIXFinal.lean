import StringsIX.FlipIXMoves

/-! §1 and §2 in a common labelled basis. The indexing type is that of
the minority sector. No comparison of orderings inside a repeated
eigenvalue is needed. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

open Gibbs Gibbs.Bond
variable {N : ℕ} {ι : Type} [Fintype ι]
variable {p q : Gibbs.Bond.FlipIX.Chain}

structure Lines (p : Gibbs.Bond.FlipIX.Chain) (B : SectorBasis ι L M)
    (τ : ι → ℂ → ℂ) (E W : ι → ℝ) : Prop where
  H : ∀ i, p.H L *ᵥ vector B i = (E i:ℂ) • vector B i
  K : ∀ i, p.K L *ᵥ vector B i = (W i:ℂ) • vector B i
  T : ∀ i u, transferAt p L u *ᵥ vector B i = τ i u • vector B i
  analytic : ∀ i u, AnalyticAt ℂ (τ i) u
  solution : ∀ i, ∃ c, (equationAt p L M (τ i)).RealSolution c

theorem lines (M : ℕ) (hL : 2 ≤ L) (p : Gibbs.Bond.FlipIX.Chain) (hJ : p.J ≠ 0) :
    ∃ (B : Frame L M) (τ : Sector L M → ℂ → ℂ) (E W : Sector L M → ℝ), Lines p B τ E W := by
  let g := if p.periodic then 0 else p.hL/p.J
  let k := if p.periodic then 0 else p.hR/p.J
  let φ := if p.periodic then p.φ else 0
  have hj : Joint M (transferAt p L) (equationAt p L M) p.Δ g k φ p.periodic := by
    unfold transferAt equationAt
    cases h : p.periodic
    · simp only [g,k,φ,h,Bool.false_eq_true,ite_false]
      exact all_open M hL p.Δ (p.hL/p.J) (p.hR/p.J)
    simp only [g,k,φ,h,ite_true]
    exact all_periodic M hL p.Δ p.φ
  obtain ⟨B,τ,e,ht,_,hh⟩ := hj
  have hH : p.H L = hamiltonian p.J p.h (g*p.J) (k*p.J) p.Δ φ p.periodic L := by
    cases h : p.periodic <;>
      simp [Gibbs.Bond.FlipIX.Chain.H,hamiltonian,endEnergy,g,k,φ,h,div_mul_cancel₀ _ hJ]
  have hK : p.K L = exponent p.b p.z p.Δ g k φ p.periodic L := by
    cases h : p.periodic <;> simp [Gibbs.Bond.FlipIX.Chain.K,exponent,Gibbs.Bond.boundary,g,k,φ,h]
  refine ⟨B,τ,fun i => -(p.J/2)*e i+p.h*((M:ℝ)-L/2),
    fun i => -p.b*e i+p.z*((M:ℝ)-L/2),?_,?_,fun i => (ht i).1,
    fun i => (ht i).2.2.1,fun i => (ht i).2.2.2⟩
  · intro i
    rw [hH]
    exact hh p.J p.h hJ i
  intro i
  rw [hK]
  exact sector_gibbs_action p.b p.z p.Δ g k φ p.periodic B i (e i) (ht i).2.1

theorem Moves.sample {a : Change L M N} (h : Moves p q a) {B : SectorBasis ι L M}
    {τ : ι → ℂ → ℂ} {E W : ι → ℝ} (hb : Lines p B τ E W) :
    GibbsLaw a.op M N (p.K L) (q.K L) ∧
    lineLaw B (p.K L) = boltzmann W ∧ lineLaw (a.basis B) (q.K L) = boltzmann W ∧
    ∀ i, q.H L *ᵥ vector (a.basis B) i = (E i:ℂ) • vector (a.basis B) i ∧
      q.K L *ᵥ vector (a.basis B) i = (W i:ℂ) • vector (a.basis B) i ∧
      ∀ u, ∃ w : ℂ, transferAt q L u *ᵥ vector (a.basis B) i = w • vector (a.basis B) i := by
  have hw := lineLaw_eq B W (p.K L) hb.K
  refine ⟨a.law h.K,hw,(a.probability h.K B).trans hw,fun i =>
    ⟨a.eigen h.H B i _ (hb.H i),a.eigen h.K B i _ (hb.K i),?_⟩⟩
  intro u
  obtain ⟨w,v,he⟩ := h.T u
  exact ⟨w*τ i v,eigen_on_sector B a i (hb.T i v) he⟩

theorem chosen_nonzero (p : Gibbs.Bond.FlipIX.Chain) (hJ : p.J ≠ 0) (L M : ℕ) :
    (p.chosen L M).J ≠ 0 := by
  have he : (p.minority L M).J ≠ 0 := by
    unfold Gibbs.Bond.FlipIX.Chain.minority
    split <;> exact hJ
  unfold Chain.chosen Gibbs.Bond.FlipIX.Chain.positive
  split
  · exact neg_ne_zero.mpr he
  exact he

theorem physical_minority (p : Gibbs.Bond.FlipIX.Chain) (hJ : p.J ≠ 0)
    (hL : 2 ≤ L) (hm : M ≤ L) :
    let N := min M (L-M)
    let q := p.chosen L M
    N ≤ L/2 ∧ q.Δ = |p.Δ| ∧
    ∃ (B : Frame L N) (a : Change L N M) (τ : Sector L N → ℂ → ℂ) (E W : Sector L N → ℝ),
      Lines q B τ E W ∧ Moves q p a ∧
      GibbsLaw a.op N M (q.K L) (p.K L) ∧
      lineLaw B (q.K L) = boltzmann W ∧ lineLaw (a.basis B) (p.K L) = boltzmann W ∧
      ∀ i, p.H L *ᵥ vector (a.basis B) i = (E i:ℂ) • vector (a.basis B) i ∧
        p.K L *ᵥ vector (a.basis B) i = (W i:ℂ) • vector (a.basis B) i ∧
        ∀ u, ∃ w : ℂ, transferAt p L u *ᵥ vector (a.basis B) i = w • vector (a.basis B) i := by
  obtain ⟨B,τ,E,W,hb⟩ := lines (min M (L-M)) hL (p.chosen L M) (chosen_nonzero p hJ L M)
  obtain ⟨a,ha⟩ := from_chosen p hm
  exact ⟨by omega,p.chosen_delta L M,B,a,τ,E,W,hb,ha,ha.sample hb⟩

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.lines
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Moves.sample
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.chosen_nonzero
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.physical_minority
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
