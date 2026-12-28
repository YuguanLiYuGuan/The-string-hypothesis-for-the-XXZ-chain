import StringsIX.SpinImpPath
import StringsIX.SpinImpBond
import StringsIX.ImpLimit

/-! The ordinary derivative is RΔ I minus the dimensionless,
untwisted periodic Hamiltonian. In the two-spin basis the matrix of
−2 H_{i,p}(0) has diagonal Δ on antiparallel spins and zero on parallel
spins. The two exchange matrix elements are −1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe
variable {R d : ℕ} {W : Q.Weights} {y : ℂ}
open Matrix

def interaction (Δ : ℂ) (j k p q : Bool) : ℂ :=
  if j=k ∧ p=q then (if j=p then 0 else Δ)
  else if j=q ∧ p=k then -1 else 0

theorem xxz_split (Δ : ℂ) (j k p q : Bool) :
    xxz Δ j k p q = Δ * (if j=k ∧ p=q then 1 else 0) - interaction Δ j k p q := by
  unfold xxz interaction
  split_ifs <;> ring

theorem two_sites (x u : Spins R) (i p : Fin R) :
    outside x u i p * (if x i=u i ∧ x p=u p then 1 else 0) = delta x u := by
  by_cases h : x=u
  · subst u
    simp [outside,delta]
  simp only [delta,ite_eq_right h]
  by_cases he : x i=u i ∧ x p=u p
  · have hn : ¬∀ k, k ≠ i → k ≠ p → x k=u k := by
      intro hc
      apply h
      funext k
      by_cases hk : k=i
      · exact hk.symm ▸ he.1
      by_cases hp : k=p
      · exact hp.symm ▸ he.2
      exact hc k hk hp
    rw [outside,ite_eq_right hn,zero_mul]
  rw [ite_eq_right he,mul_zero]

def edgeH (Δ : ℂ) (x u : Spins R) (i p : Fin R) :=
  outside x u i p * interaction Δ (x i) (u i) (x p) (u p)

theorem entry_split (W : Q.Weights) (hw : W.s W.η ≠ 0)
    (x u : Spins R) (i p : Fin R) :
    entryBond W x u i p = W.c W.η * delta x u - edgeH (W.c W.η) x u i p := by
  rw [entryBond,raw,local_bond W hw,xxz_split,mul_sub,mul_left_comm,two_sites]
  rfl

theorem walk_split (f g : Fin R → Fin R → ℂ) (c : ℂ)
    (h : ∀ i p, f i p = c - g i p) (p : Fin R) (l : List (Fin R)) :
    walk f p l = (l.length : ℂ) * c - walk g p l := by
  induction l generalizing p with
  | nil => simp [walk]
  | cons i l ih =>
    rw [walk_cons,walk_cons g,ih,h,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

/-- Ordinary sites are visited in order R−1, ..., 0, starting at 0.
This includes exactly one closing bond and both ordered bonds at R=2. -/
def Hbar (Δ : ℂ) (R : ℕ) : Matrix (Spins (R+2)) (Spins (R+2)) ℂ :=
  Matrix.of fun x u => walk (edgeH Δ x u) 0 (List.finRange (R+2)).reverse

theorem ordinary_generator (hW : Physical W) (hw : W.s W.η ≠ 0) (R : ℕ) :
    ordinaryJ W = (((R+2:ℕ):ℂ) * W.c W.η) •
      (1:Matrix (Spins (R+2)) (Spins (R+2)) ℂ) - Hbar (W.c W.η) R := by
  ext x u
  rw [cycle_insertions hW hw x u _ _ _ (split_chain R),←split_chain R,
    walk_split _ _ _ (entry_split W hw x u),List.length_reverse,List.length_finRange,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Hbar,Matrix.of_apply,
    delta,mul_assoc]

def model (W : Q.Weights) : Chain.Model where
  J _ := ordinaryJ W
  extra _ _ := J W

theorem generator (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hy : Good W d y) (x u : Basis (R+2) d) :
    (model W).extra (R+2) d y x u =
      ((((R+2:ℕ):ℂ) * W.c W.η) * delta x.1 u.1 - Hbar (W.c W.η) R x.1 u.1) *
        delta x.2 u.2 +
      (if ∀ i ∈ interior R, x.1 i = u.1 i then 1 else 0) *
        perturbation W y (ends (Fin.last (R+1)) 0 x) (ends (Fin.last (R+1)) 0 u) := by
  change J W y x u = _
  rw [only_neighbours hW hw hy x u,ordinary_generator hW hw R,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rfl

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.xxz_split
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.two_sites
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.entry_split
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.ordinary_generator
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.generator
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
end
