import AnnalsGibbs.LimitVIIResult
import AnnalsGibbs.OpEqSpin

/-! The ice rule survives the isotropic limit. Thus the restrictions
that enter Lemma 2.1 lift to the full transfer matrices in the Gibbs
spin coordinates, using the same projection and the same basis index. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
set_option maxHeartbeats 850000
variable {L M : ℕ} {l : List (Fin L)}
open Gibbs Gibbs.Bond WithLp

theorem row_ice (l : List (Fin L)) (z η u : ℂ) (a d : Bool) (v w : Word L)
    (h : row l z η u a d v w ≠ 0) : v.card + a.toNat = w.card + d.toNat := by
  have hn (t : ℂ) (ht : t ≠ 0) (he : row l t η u a d v w ≠ 0) :
      v.card + a.toNat = w.card + d.toNat := by
    rw [row_scale ht,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul] at he
    exact ABA.ice _ _ _ _ _ _ _ _ (right_ne_zero_of_mul he)
  by_cases hz : z = 0
  · subst z
    have ha : AnalyticAt ℂ (fun t => row l t η u a d v w) 0 :=
      row_analytic (z := id) (u := fun _ => u) (s_analytic _ _) (s_analytic _ _)
        (s_analytic _ _) l a d v w
    obtain ⟨t,ht,he⟩ := ((eventually_mem_nhdsWithin).and
      ((ha.continuousAt.eventually_ne h).filter_mono
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
    exact hn t ht he
  exact hn z hz h

theorem diag_off (l : List (Fin L)) (z η q u : ℂ) (a : Bool)
    (v w : Word L) (h : v.card ≠ w.card) : diag l z η q u a v w = 0 := by
  have he (d : Bool) : (row l z η u a d * row l.reverse z η u d a) v w = 0 := by
    by_contra hn
    rw [Matrix.mul_apply] at hn
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have ha := row_ice _ _ _ _ _ _ _ _ (left_ne_zero_of_mul hj)
    have hb := row_ice _ _ _ _ _ _ _ _ (right_ne_zero_of_mul hj)
    exact h (Nat.add_right_cancel (ha.trans hb))
  simp [diag,he]

def perFull (l : List (Fin L)) (z η w u : ℂ) : Op L :=
  row l z η u false false + w • row l z η u true true

def opFull (l : List (Fin L)) (z η p q u : ℂ) : Op L :=
  b z p (u+η) • diag l z η q u false + b z p (-u-η) • diag l z η q u true

theorem restrict_off (A : Op L) (ha : ∀ v w : Word L, v.card ≠ w.card → A v w = 0)
    (f : Word L → ℂ) (v : Sector L M) :
    (A.submatrix (fun i : Sector L M => i.val) (fun i : Sector L M => i.val) *ᵥ
      (fun j => f j.val)) v = (A *ᵥ f) v.val := by
  let F := fun w : Word L => A v.val w * f w
  have he : ∀ w : {w : Word L // ¬ w.card = M}, F w.val = 0 := by
    intro w
    have hn : v.val.card ≠ w.val.card := fun h => w.property (h.symm.trans v.property)
    simp [F,ha _ _ hn]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun w : Word L => w.card = M) F
  rw [Finset.sum_eq_zero (fun i _ => he i),add_zero] at hh
  exact hh

theorem per_restrict (l : List (Fin L)) (z η w u : ℂ) (f : Word L → ℂ) (v : Sector L M) :
    (per M l z η w u *ᵥ (fun j => f j.val)) v = (perFull l z η w u *ᵥ f) v.val := by
  refine restrict_off (perFull l z η w u) ?_ f v
  intro r t h
  have he (d : Bool) : row l z η u d d r t = 0 := by
    by_contra hn
    exact h (Nat.add_right_cancel (row_ice _ _ _ _ _ _ _ _ hn))
  simp [perFull,he]

theorem op_restrict (l : List (Fin L)) (z η p q u : ℂ) (f : Word L → ℂ) (v : Sector L M) :
    (op M l z η p q u *ᵥ (fun j => f j.val)) v = (opFull l z η p q u *ᵥ f) v.val := by
  refine restrict_off (opFull l z η p q u) ?_ f v
  intro r t h
  simp [opFull,diag_off l z η q u _ r t h]

variable {z : ℂ}

theorem periodic_gibbs (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (a φ : ℝ) :
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (perFull l z (I*a) (twist φ) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ q, q ≠ 0 ∧ q ∈ closure (products M z) ∧
          (Q.periodic L M (s z) (c z) (τ i) (I*a) (twist φ)).RealSolution q := by
  obtain ⟨B,τ,hB⟩ := periodic_basis_Q M hl hall hz a φ
  refine ⟨spinBasis B,τ,basis_projection _,fun i => ⟨lift_unit _ _,?_,(hB i).2⟩⟩
  intro u
  rw [spinBasis,OrthonormalBasis.map_apply]
  exact lift_eigenvalue _ (fun N => per N l z (I*a) (twist φ) u)
    (fun _ => per_restrict l z (I*a) (twist φ) u) ((hB i).1 u)

theorem open_gibbs (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (a g h : ℝ) :
    ∃ (B : SectorBasis (Sector L M) L M) (τ : Sector L M → ℂ → ℂ),
      sector L M = ∑ i, ket (liftVector (B i)) ∧
      ∀ i, ‖liftVector (B i)‖ = 1 ∧
        (∀ u, spinMatrix (opFull l z (I*a) (ratio z a g) (ratio z a h) u) *ᵥ
          (liftVector (B i)).ofLp = τ i u • (liftVector (B i)).ofLp) ∧
        (∀ u, AnalyticAt ℂ (τ i) u) ∧
        ∃ q, (Q.openEnds L M (s z) (c z) (τ i) (I*a) g h).RealSolution q := by
  obtain ⟨B,τ,hB⟩ := open_basis_Q M hl hall hz a g h
  refine ⟨spinBasis B,τ,basis_projection _,fun i => ⟨lift_unit _ _,?_,(hB i).2⟩⟩
  intro u
  rw [spinBasis,OrthonormalBasis.map_apply]
  exact lift_eigenvalue _ (fun N => op N l z (I*a) (ratio z a g) (ratio z a h) u)
    (fun _ => op_restrict l z (I*a) (ratio z a g) (ratio z a h) u) ((hB i).1 u)

#print axioms row_ice
#print axioms diag_off
#print axioms restrict_off
#print axioms per_restrict
#print axioms op_restrict
#print axioms periodic_gibbs
#print axioms open_gibbs
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit
end
