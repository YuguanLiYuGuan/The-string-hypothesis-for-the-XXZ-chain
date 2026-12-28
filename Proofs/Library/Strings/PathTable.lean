import StringsIX.PathSchedule
import StringsIX.PathStrip
import StringsIX.OpSegActual
import AnnalsGibbs.OVIIIResult
import AnnalsGibbs.PVIIIFixed

/-! One table of transfer eigenlines at all lengths and in all sectors.
Restriction to any sequence of sectors recovers the fixed basis
hypotheses of Proposition 3.2. Changing the coupling does not change
these eigenlines. -/
noncomputable section
namespace XXZ.StringsIX.Segment.Plane
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion AnnalsGibbs.Gibbs.Bond
open AnnalsGibbs.Q.Generic.ABA.Energy Matrix Complex Filter Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace
set_option maxHeartbeats 1650000

structure Table where
  basis : ∀ (L : ℕ) (k : Fin (L+1)), SectorBasis (Sector L k) L k
  eigen : ∀ L, Index L → ℂ → ℂ
  coeff : ∀ L (x : Index L), Fin (x.1.val+1) → ℂ

namespace Table
variable (g : Table) {e : Ends} {a φ : ℝ}

def state (L : ℕ) (x : Index L) := liftVector (g.basis L x.1 x.2)

def Open (e : Ends) : Prop :=
  ∀ L x, e.Eigen L (g.state L x) (g.eigen L x) ∧
    (∀ v, AnalyticAt ℂ (g.eigen L x) v) ∧
    (Q.openEnds L x.1.val sinh cosh (g.eigen L x) e.η e.plus e.minus).RealSolution (g.coeff L x)

def Periodic (a φ : ℝ) : Prop :=
  ∀ L x, Twisted.Eigen a φ (g.state L x) (g.eigen L x) ∧
    (∀ v, AnalyticAt ℂ (g.eigen L x) v) ∧
    (Q.periodic L x.1.val sinh cosh (g.eigen L x) (Twisted.grid a).η (Q.twist φ)).RealSolution
      (g.coeff L x)

theorem exists_open (e : Ends) : ∃ g : Table, g.Open e := by
  choose B τ h using fun n => e.lines (fun _ => n)
  let G (L : ℕ) (x : Index L) := h x.1.val L x.2
  exact ⟨⟨fun L k => B k.val L,fun L x => τ x.1.val L x.2,
    fun L x => (G L x).2.2.choose⟩,fun L x =>
    ⟨(G L x).1,(G L x).2.1,(G L x).2.2.choose_spec⟩⟩

theorem exists_periodic (a φ : ℝ) : ∃ g : Table, g.Periodic a φ := by
  choose B τ h using fun n => Twisted.lines a φ (fun _ => n)
  let G (L : ℕ) (x : Index L) := h x.1.val L x.2
  exact ⟨⟨fun L k => B k.val L,fun L x => τ x.1.val L x.2,
    fun L x => (G L x).2.2.choose⟩,fun L x =>
    ⟨(G L x).1,(G L x).2.1,(G L x).2.2.choose_spec⟩⟩

def energy (Δ l r φ : ℝ) (per : Bool) (L : ℕ) (x : Index L) :=
  (star (g.state L x).ofLp ⬝ᵥ reduced Δ l r φ per L *ᵥ (g.state L x).ofLp).re

theorem extensive (Δ l r φ : ℝ) (per : Bool) :
    ∃ C : ℝ, ∀ᶠ L : ℕ in atTop, ∀ x, |g.energy Δ l r φ per L x| ≤ C*L := by
  let D := size (-1) 0 Δ
  let B := bound (-1) 0 Δ l r
  have hB : 0 ≤ B := le_trans (mul_nonneg (by norm_num) (size_nonneg _ _ _))
    (le_bound (-1) 0 Δ l r)
  refine ⟨D+B,?_⟩
  filter_upwards [eventually_ge_atTop 1] with L hL x
  have hv : ‖g.state L x‖ = 1 := lift_unit (g.basis L x.1) x.2
  let R := reduced Δ l r φ per L
  have hR : R = exponent (-1) 0 Δ l r φ per L := by
    have h := exponent_eq 1 0 l r (-1) 0 Δ φ per one_ne_zero L
    simp only [div_one,neg_neg,one_smul,zero_smul,add_zero] at h
    exact h.symm
  have hf : ‖freeExponent (-1) 0 Δ L‖ ≤ D*L := by
    unfold freeExponent cutExponent
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => masked_norm (-1) 0 Δ L 0 i).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  have hn : ‖R‖ ≤ (D+B)*L := by
    rw [hR,exponent,add_mul]
    refine (norm_add_le _ _).trans (add_le_add hf ?_)
    exact (boundary_norm (-1) 0 Δ l r φ per L).trans
      (le_mul_of_one_le_right hB (by exact_mod_cast hL))
  have hh := norm_inner_le_norm (𝕜:=ℂ) (g.state L x) (op R (g.state L x))
  rw [hv,one_mul,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  have ht := (op R).le_opNorm (g.state L x)
  rw [hv,mul_one,norm_op] at ht
  exact (Complex.abs_re_le_norm _).trans (hh.trans (ht.trans hn))

variable {T : Type} (d : Schedule T)

def restricted (u : ℕ → T) : Ends.Bases (d.sector u) := fun L => g.basis L (d.m (u L) L)
def values (u : ℕ → T) : Ends.Values (d.sector u) := fun L j => g.eigen L (d.label (u L) L j)

theorem open_basis (h : g.Open e) (hc : sinh e.η ≠ 0) (u : ℕ → T) :
    e.AllLevels (g.restricted d u) (g.values d u) := by
  have hh : e.Lines (g.restricted d u) (g.values d u) := by
    intro L i
    obtain ⟨ha,hb,hq⟩ := h L (d.label (u L) L i)
    exact ⟨ha,hb,_,hq⟩
  exact ⟨hh,energy_on_basis hc (e.joint hh),fun L i _ hv _ => e.matrix_action hv (hh L i).1⟩

theorem periodic_basis (h : g.Periodic a φ) (hc : sinh (Twisted.grid a).η ≠ 0) (u : ℕ → T) :
    Twisted.Realization a φ (g.restricted d u) (g.values d u) := by
  have hh : Twisted.Lines a φ (g.restricted d u) (g.values d u) := by
    intro L i
    obtain ⟨ha,hb,hq⟩ := h L (d.label (u L) L i)
    exact ⟨ha,hb,_,hq⟩
  exact ⟨hh,Twisted.energy_on_basis hc hh,fun L i _ hv n => Twisted.p_eigen hv (hh L i).1 n⟩

def openSystem (t₀ : T) (e : Ends) : Family T Index :=
  openFamily t₀ (d.weights (g.energy (Real.cos e.α) e.plus e.minus 0 false))
    (fun _ y => y.2.1.val) (fun _ y => g.eigen y.1 y.2) (fun _ y => g.coeff y.1 y.2) e

def periodicSystem (t₀ : T) (a φ : ℝ) : Family T Index :=
  periodicFamily t₀ (d.weights (g.energy (Real.cos a) 0 0 φ true))
    (fun _ y => y.2.1.val) (fun _ y => g.eigen y.1 y.2) (fun _ y => g.coeff y.1 y.2) a φ

#print axioms XXZ.StringsIX.Segment.Plane.Table.exists_open
#print axioms XXZ.StringsIX.Segment.Plane.Table.exists_periodic
#print axioms XXZ.StringsIX.Segment.Plane.Table.extensive
#print axioms XXZ.StringsIX.Segment.Plane.Table.open_basis
#print axioms XXZ.StringsIX.Segment.Plane.Table.periodic_basis
end Table
end XXZ.StringsIX.Segment.Plane
end
