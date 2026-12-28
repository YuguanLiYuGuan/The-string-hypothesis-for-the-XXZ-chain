import StringsIX.FlipIXChange
import StringsIX.ThermoReverse

/-! Canonical choices in §1. Spin reversal is taken first, then the alternating
rotation. The angle may depend on length. All identities precede any limit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {n m i j : ℕ}

variable {β : ℝ}

structure Chain where
  J : ℝ
  h : ℝ
  hL : ℝ
  hR : ℝ
  b : ℝ
  z : ℝ
  Δ : ℝ
  φ : ℝ
  periodic : Bool

namespace Chain

variable (p : Chain)

def H (n : ℕ) := hamiltonian p.J p.h p.hL p.hR p.Δ p.φ p.periodic n

def K (n : ℕ) := exponent p.b p.z p.Δ (p.hL/p.J) (p.hR/p.J) p.φ p.periodic n

def thermal (β : ℝ) : Prop := p.J ≠ 0 ∧ p.b = -p.J*β/2 ∧ p.z = -β*p.h

def flip : Chain :=
  {p with h := -p.h, hL := -p.hL, hR := -p.hR, z := -p.z, φ := -p.φ}

def rotate (n : ℕ) : Chain :=
  {p with J := -p.J, b := -p.b, Δ := -p.Δ, φ := p.φ + Real.pi * n}

def minority (n m : ℕ) : Chain := if m ≤ n-m then p else p.flip

def positive (n : ℕ) : Chain := if p.Δ < 0 then p.rotate n else p

def chosen (n m : ℕ) := (p.minority n m).positive n

theorem thermal_exponent (hp : p.thermal β) (n : ℕ) : p.K n = (-β) • p.H n := by
  rw [K,H,hp.2.1,hp.2.2]
  exact inverse_temperature _ _ _ _ _ _ _ _ hp.1 _

theorem flip_thermal (hp : p.thermal β) : p.flip.thermal β := by
  refine ⟨hp.1,hp.2.1,?_⟩
  change -p.z = -β * (-p.h)
  rw [hp.2.2,mul_neg]

theorem rotate_thermal (hp : p.thermal β) (n : ℕ) : (p.rotate n).thermal β := by
  refine ⟨neg_ne_zero.mpr hp.1,?_,hp.2.2⟩
  change -p.b = -(-p.J)*β/2
  rw [hp.2.1]
  ring

theorem chosen_thermal (hp : p.thermal β) (n m : ℕ) : (p.chosen n m).thermal β := by
  have hm : (p.minority n m).thermal β := by
    unfold minority
    split
    · exact hp
    exact p.flip_thermal hp
  unfold chosen positive
  split
  · exact (p.minority n m).rotate_thermal hm n
  exact hm

theorem chosen_delta (n m : ℕ) : (p.chosen n m).Δ = |p.Δ| := by
  have hm : (p.minority n m).Δ = p.Δ := by simp [minority,flip,apply_ite Chain.Δ]
  unfold chosen positive
  split
  next h =>
    rw [hm] at h
    exact (congrArg Neg.neg hm).trans (abs_of_neg h).symm
  next h =>
    rw [hm] at h
    exact hm.trans (abs_of_nonneg (not_lt.mp h)).symm

theorem flip_exponent (n : ℕ) : reversal n (p.K n) = p.flip.K n := by
  simp only [K,flip,reversal_exponent,neg_div]

theorem rotate_exponent (n : ℕ) : alternating n (p.K n) = (p.rotate n).K n := by
  simp only [K,rotate,alternating_exponent,div_neg]

theorem minority_exists (hm : m ≤ n) :
    ∃ a : Change n m (min m (n-m)), a.op (p.H n) = (p.minority n m).H n ∧
      a.op (p.K n) = (p.minority n m).K n := by
  by_cases h : m ≤ n-m
  · rw [min_eq_left h,minority,ite_eq_left h]
    exact ⟨unchanged n m,rfl,rfl⟩
  rw [min_eq_right (not_le.mp h).le,minority,ite_eq_right h]
  exact ⟨reverseChange (Nat.add_sub_of_le hm),reversal_H _ _ _ _ _ _ _ _,p.flip_exponent n⟩

theorem positive_exists (n k : ℕ) :
    ∃ a : Change n k k, a.op (p.H n) = (p.positive n).H n ∧
      a.op (p.K n) = (p.positive n).K n := by
  unfold positive
  split
  · exact ⟨signChange n k,alternating_H _ _ _ _ _ _ _ _,p.rotate_exponent n⟩
  exact ⟨unchanged n k,rfl,rfl⟩

theorem reduction (hm : m ≤ n) :
    let q := p.chosen n m
    let k := min m (n-m)
    q.Δ = |p.Δ| ∧ k ≤ n/2 ∧
    (∀ β, p.thermal β → q.thermal β) ∧
    ∃ a : Change n m k, a.op (p.H n) = q.H n ∧ GibbsLaw a.op m k (p.K n) (q.K n) ∧
      ∀ {ι : Type} [Fintype ι] (B : SectorBasis ι n m),
        lineLaw (a.basis B) (q.K n) = lineLaw B (p.K n) := by
  obtain ⟨a,ha,ha'⟩ := p.minority_exists hm
  obtain ⟨c,hc,hc'⟩ := (p.minority n m).positive_exists n (min m (n-m))
  have hh : (a.thenApply c).op (p.H n) = (p.chosen n m).H n :=
    (congrArg c.op ha).trans hc
  have hk : (a.thenApply c).op (p.K n) = (p.chosen n m).K n :=
    (congrArg c.op ha').trans hc'
  exact ⟨p.chosen_delta n m,by omega,fun _ h => p.chosen_thermal h n m,
    a.thenApply c,hh,(a.thenApply c).law hk,fun B => (a.thenApply c).probability hk B⟩

end Chain

variable {ι : Type} [Fintype ι]
variable (B : SectorBasis ι n m) (E : ι → ℝ) (p : Chain)

theorem lineLaw_eq (K : Physical n)
    (he : ∀ i, K *ᵥ (liftVector (B i)).ofLp = (E i:ℂ) • (liftVector (B i)).ofLp) :
    lineLaw B K = boltzmann E := by
  unfold lineLaw
  congr 1
  funext i
  have hu : star (liftVector (B i)).ofLp ⬝ᵥ (liftVector (B i)).ofLp = 1 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,lift_unit]
    simp
  rw [diagonalValue,he,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

def Chain.R (n : ℕ) := reduced p.Δ (p.hL/p.J) (p.hR/p.J) p.φ p.periodic n

theorem reducedLaw
    (he : ∀ i, p.R n *ᵥ (liftVector (B i)).ofLp = (E i:ℂ) • (liftVector (B i)).ofLp) :
    lineLaw B (p.K n) = boltzmann fun i => -p.b * E i := by
  refine Eq.trans ?_ (boltzmann_shift (fun i => -p.b * E i) (p.z*((m:ℝ)-n/2)))
  exact lineLaw_eq _ _ _ fun i =>
    sector_gibbs_action p.b p.z _ _ _ _ _ B i (E i) (he i)

theorem thermalLaw (hp : p.thermal β)
    (he : ∀ i, p.H n *ᵥ (liftVector (B i)).ofLp = (E i:ℂ) • (liftVector (B i)).ofLp) :
    lineLaw B (p.K n) = boltzmann fun i => -β * E i := by
  apply lineLaw_eq
  intro i
  rw [p.thermal_exponent hp,Matrix.smul_mulVec,he,Complex.ofReal_mul,←smul_eq_mul,
    smul_assoc]
  rfl

theorem thermal_reduction (hm : m ≤ n) (hp : p.thermal β)
    (he : ∀ i, p.H n *ᵥ (liftVector (B i)).ofLp = (E i:ℂ) • (liftVector (B i)).ofLp) :
    let q := p.chosen n m
    ∃ a : Change n m (min m (n-m)),
      lineLaw B (p.K n) = boltzmann (fun i => -β * E i) ∧
      lineLaw (a.basis B) (q.K n) = boltzmann (fun i => -β * E i) ∧
      ∀ i, q.H n *ᵥ (liftVector (a.basis B i)).ofLp =
        (E i:ℂ) • (liftVector (a.basis B i)).ofLp := by
  obtain ⟨_,_,_,a,hh,_,hl⟩ := p.reduction hm
  have hw := thermalLaw B E p hp he
  exact ⟨a,hw,(hl B).trans hw,fun i => a.eigen hh B i _ (he i)⟩

theorem alternating_log (b z Δ : ℝ) (n : ℕ) :
    freeLog (-b) z (-Δ) n = freeLog b z Δ n := by
  have h := (signChange n 0).law (alternating_free b z Δ n)
  rw [freeLog,freeLog,←h.partition_eq]

theorem alternating_pressure (b Δ z : ℝ) :
    pressure (-b) (-Δ) z = pressure b Δ z := by
  apply tendsto_nhds_unique (free_pressure (-b) (-Δ) z)
  simp only [alternating_log]
  exact free_pressure b Δ z

theorem chosen_pressure (n m : ℕ) :
    let q := p.chosen n m
    pressure q.b q.Δ q.z = pressure p.b p.Δ p.z := by
  have hm : let r := p.minority n m
            pressure r.b r.Δ r.z = pressure p.b p.Δ p.z := by
    unfold Chain.minority
    split
    · rfl
    exact pressure_even p.b p.Δ p.z
  unfold Chain.chosen Chain.positive
  split
  · exact (alternating_pressure _ _ _).trans hm
  exact hm

#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.thermal_exponent
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.flip_thermal
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.rotate_thermal
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.chosen_thermal
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.chosen_delta
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.flip_exponent
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.rotate_exponent
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.minority_exists
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.positive_exists
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.Chain.reduction
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.lineLaw_eq
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.reducedLaw
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.thermalLaw
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.thermal_reduction
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_log
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.alternating_pressure
#print axioms XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX.chosen_pressure
end XXZ.AnnalsGibbs.Gibbs.Bond.FlipIX
end
