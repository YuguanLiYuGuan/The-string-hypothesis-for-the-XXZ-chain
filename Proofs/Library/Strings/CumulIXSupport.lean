import StringsIX.CumulIXLocal
import AnnalsGibbs.CovNumber

/-! The two-site support is exact, even at zero anisotropy. In the
one-particle subspace each local term moves the down spin from one
endpoint of the bond to the other. This also proves that the norm used
for the unit normalization is nonzero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}
open Bethe Gibbs.Bond Matrix Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator

def tagged (i : Fin R) : Spins R := fun k => decide (k=i)

theorem pair_exchange (Δ : ℝ) {i j : Fin R} (hij : i ≠ j) :
    Gibbs.Bond.pair 1 Δ 0 R i.val j.val (tagged i) (tagged j) = 1 := by
  have hh : outside (tagged i) (tagged j) i j = 1 := by
    refine ite_eq_left (fun k hi hj => ?_)
    simp [tagged,hi,hj]
  have he := physical_edge Δ (tagged i) (tagged j) i j hij
  rw [edgeH,hh,one_mul,neg_smul,Matrix.neg_apply] at he
  have hn : Charge.interaction Δ (tagged i i) (tagged j i) (tagged i j) (tagged j j) = -1 := by
    simp [Charge.interaction,tagged,hij,hij.symm]
  rw [hn] at he
  rw [Gibbs.Bond.pair_eq,mul_one]
  exact neg_inj.mp he.symm

theorem tagged_ne {i j : Fin R} (hij : i ≠ j) (k : Fin R) (h : k=i ∨ k=j) :
    tagged i k ≠ tagged j k := by
  rcases h with rfl|rfl <;> simp [tagged,hij,hij.symm]

theorem term_exchange (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) :
    term Δ i (tagged i) (tagged (finRotate R i)) = 1 := by
  have hij : i ≠ finRotate R i := fun e => different hR i (congrArg Fin.val e)
  have ht : tagged i ≠ tagged (finRotate R i) := by
    intro e
    exact tagged_ne hij i (.inl rfl) (congrFun e i)
  rw [term,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne ht,smul_zero,
    zero_add,pair_exchange Δ hij]

theorem away_entry {A : Product.Physical R} (k : Fin R) (h : Gibbs.Bond.Away A k.val)
    (x y : Spins R) (hne : x k ≠ y k) : A x y = 0 := by
  have hp : E R k.val (x k) (x k) =
      diagonal (fun v : Spins R => if x k=v k then (1:ℂ) else 0) := by
    ext v w
    rw [E_diagonal,diagonal_apply]
    by_cases hv : v=w <;> simp [hv]
  have he := (h (x k) (x k)).eq
  rw [hp] at he
  have hh := Matrix.ext_iff.mpr he x y
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,ite_eq_right hne,ite_eq_left rfl,
    mul_zero,one_mul] at hh
  exact hh.symm

theorem term_support (Δ : ℝ) (hR : 2 ≤ R) (i k : Fin R) :
    ¬ Gibbs.Bond.Away (term Δ i) k.val ↔ k ∈ sites i := by
  refine ⟨fun hn => of_not_not fun he => hn (term_away Δ i k he),fun hk ha => ?_⟩
  have hij : i ≠ finRotate R i := fun e => different hR i (congrArg Fin.val e)
  have ht : tagged i k ≠ tagged (finRotate R i) k := by
    rw [sites,mem_insert,mem_singleton] at hk
    exact tagged_ne hij _ hk
  exact one_ne_zero ((term_exchange Δ hR i).symm.trans (away_entry k ha _ _ ht))

theorem term_ne (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) : term Δ i ≠ 0 := by
  intro e
  have := term_exchange Δ hR i
  rw [e,Matrix.zero_apply] at this
  exact zero_ne_one this

theorem unitTerm_ne (Δ : ℝ) (hR : 2 ≤ R) (i : Fin R) : unitTerm Δ i ≠ 0 :=
  smul_ne_zero (inv_ne_zero (scale_pos Δ).ne') (term_ne Δ hR i)

theorem unitTerm_support (Δ : ℝ) (hR : 2 ≤ R) (i k : Fin R) :
    ¬ Gibbs.Bond.Away (unitTerm Δ i) k.val ↔ k ∈ sites i := by
  refine ⟨fun hn => of_not_not fun he => hn (unitTerm_away Δ i k he),fun hk ha => ?_⟩
  refine (term_support Δ hR i k).mpr hk (fun a b => ?_)
  have hc := (ha a b).smul_left (scale Δ)
  rwa [unitTerm,smul_inv_smul₀ (scale_pos Δ).ne'] at hc

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.pair_exchange
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.tagged_ne
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_exchange
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.away_entry
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_support
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.term_ne
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.unitTerm_ne
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.unitTerm_support
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
