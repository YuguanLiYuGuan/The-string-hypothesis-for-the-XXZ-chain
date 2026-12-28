import AnnalsGibbs.OVIIIResult
import AnnalsGibbs.PVIIIFixed
import AnnalsGibbs.PVIIIOpen
import AnnalsGibbs.OpBasisBranch
import AnnalsGibbs.FactorClosure

/-! At a rational angle, keep the prescribed basis and Q polynomials
when passing to the Gibbs estimates. The order of sites is the one
used by the corresponding fusion proof. In the open case b is the
field at site one and d at site L, in units of J. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

abbrev Frame (L M : ℕ) := OrthonormalBasis (Sector L M) ℂ (EuclideanSpace ℂ (Sector L M))
abbrev Values (L M : ℕ) := Sector L M → ℂ → ℂ
abbrev Coeff (L M : ℕ) := Sector L M → Fin (M+1) → ℂ

def transfer (per : Bool) (L M : ℕ) (t b d : ℝ) :=
  if per then ABA.transfer M (chain L) (I*t) 0 (Q.twist b)
  else Open.transfer M (List.finRange L) (I*t) 0 (Open.ratio t b) (Open.ratio t d)

def equation (per : Bool) (L M : ℕ) (t b d : ℝ) (τ : ℂ → ℂ) :=
  if per then Q.periodic L M sinh cosh τ (I*t) (Q.twist b)
  else Q.openEnds L M sinh cosh τ (I*t) b d

def Fixed (per : Bool) (L M : ℕ) (t b d : ℝ) (B : Frame L M)
    (τ : Values L M) (q : Coeff L M) : Prop :=
  ∀ i, (∀ u, transfer per L M t b d u *ᵥ (B i).ofLp = τ i u • (B i).ofLp) ∧
    (equation per L M t b d (τ i)).RealSolution (q i)

variable {per : Bool} {L M : ℕ} {t b d : ℝ} {B : Frame L M} {τ : Values L M} {q : Coeff L M}

theorem Fixed.analytic (h : Fixed per L M t b d B τ q) (i : Sector L M) :
    ∀ u, AnalyticAt ℂ (τ i) u := by
  have hw : (B i).ofLp ≠ 0 := (ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
  apply Open.analytic_joint_eigenvalue hw (h i).1
  intro u j k
  cases per
  · exact Open.analytic_transfer_joint (η := fun _ : ℂ => I * (t:ℂ)) (θ := fun _ => 0)
      (p := fun _ => Open.ratio t b) (q := fun _ => Open.ratio t d) analyticAt_const
      (fun _ => analyticAt_const) analyticAt_const analyticAt_const analyticAt_id M (List.finRange L) j k
  · exact ABA.analytic_transfer_joint (η := fun _ : ℂ => I * (t:ℂ)) (θ := fun _ => 0)
      (z := fun _ => Q.twist b) analyticAt_const (fun _ => analyticAt_const)
      analyticAt_const analyticAt_id M (chain L) j k

theorem Fixed.periodic_line (h : Fixed true L M t b d B τ q) (i : Sector L M) :
    Twisted.Eigen t b (liftVector (spinBasis B i)) (τ i) := by
  intro v
  rw [Twisted.basic,spinBasis,OrthonormalBasis.map_apply]
  apply WithLp.ofLp_injective 2
  exact lift_eigenvalue _
    (fun N => ABA.transfer N (chain L) (I*t) 0 (Q.twist b) v)
    (fun N => ABA.restrict N _ _ _ _ _) ((h i).1 v)

theorem Fixed.open_line (h : Fixed false L M t b d B τ q) (i : Sector L M) :
    (Ends.mk t b d).Eigen L (liftVector (spinBasis B i)) (τ i) := by
  intro v
  rw [spinBasis,OrthonormalBasis.map_apply]
  exact lift_eigenvalue _
    (fun N => Open.transfer N (List.finRange L) (I*t) 0 (Open.ratio t b) (Open.ratio t d) v)
    (fun _ => Open.restrict _ _ _ _ _ _) ((h i).1 v)

def lifted {m : ℕ → ℕ} (B : ∀ L, Frame L (m L)) : Ends.Bases m := fun L => spinBasis (B L)

variable {m : ℕ → ℕ} {W : ∀ L, Frame L (m L)} {f : Ends.Values m} {c : ∀ L, Coeff L (m L)}

theorem periodic_levels (hn : sinh (I*t) ≠ 0)
    (h : ∀ L, Fixed true L (m L) t b d (W L) (f L) (c L)) :
    Twisted.Realization t b (lifted W) f := by
  have hs : Twisted.Lines t b (lifted W) f :=
    fun L i => ⟨(h L).periodic_line i,(h L).analytic i,c L i,((h L) i).2⟩
  exact ⟨hs,Twisted.energy_on_basis hn hs,fun L i _ hv n => Twisted.p_eigen hv (hs L i).1 n⟩

theorem open_levels (hn : sinh (I*t) ≠ 0)
    (h : ∀ L, Fixed false L (m L) t b d (W L) (f L) (c L)) :
    (Ends.mk t b d).AllLevels (lifted W) f := by
  let e := Ends.mk t b d
  have hs : e.Lines (lifted W) f :=
    fun L i => ⟨(h L).open_line i,(h L).analytic i,c L i,((h L) i).2⟩
  exact ⟨hs,energy_on_basis hn (e.joint hs),fun L i _ hv _ => e.matrix_action hv (hs L i).1⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.analytic
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.periodic_line
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.open_line
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.periodic_levels
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.open_levels
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
