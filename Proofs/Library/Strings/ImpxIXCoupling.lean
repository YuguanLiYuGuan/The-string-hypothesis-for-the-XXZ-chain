import StringsIX.ImpxIXGenerator

/-! The physical perturbation joins just the two endpoints and the
distinguished spin. Express its action and support in the same algebra
as the open chain commutator. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix Bethe
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R d : ℕ} {W : Q.Weights} {y : ℂ} {Δ : ℝ}

def basisOp (i j : Edge d) : JointOp d :=
  fun R => extend (Fin d)
    (E R (R-1) i.1 j.1 * E R 0 i.2.2 j.2.2) *
    onSecond (Spins R) (Matrix.single i.2.1 j.2.1 1)

theorem local_basisOp (i j : Edge d) : Local (basisOp i j) := by
  refine (((local_site d true 0 i.1 j.1).mul (local_site d false 0 i.2.2 j.2.2)).mul
    (local_second (Matrix.single i.2.1 j.2.1 1))).congr ?_
  filter_upwards with R
  simp [up,unitAt,site,basisOp,extend_mul]

theorem entry (x u : Basis R d) (A : Product.Physical R) (D : Square (Fin d) ℂ) :
    (extend (Fin d) A * onSecond (Spins R) D) x u = A x.1 u.1 * D x.2 u.2 := by
  simp [Matrix.mul_apply,extend,onSecond,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
    ite_mul,mul_ite]

theorem interior_iff (x u : Basis (R+2) d) :
    (∀ i ∈ interior R, x.1 i=u.1 i) ↔
    (∀ i, i ≠ Fin.last (R+1) → i ≠ 0 → x.1 i=u.1 i) := by
  rw [agree_iff,funext_iff]
  constructor
  · intro h i hi hj
    have h₁ : i.val ≠ R+1 := fun e => hi (Fin.ext e)
    have h₂ : i.val ≠ 0 := fun e => hj (Fin.ext e)
    let j : Fin R := ⟨i.val-1,by omega⟩
    have he : i = j.succ.castSucc := Fin.ext (by simp [j]; omega)
    rw [he]
    exact h j
  exact fun h i => h _ (last_ne_inner i).symm (zero_ne_inner i).symm

theorem eval_basisOp (x u : Basis (R+2) d) (i j : Edge d) :
    basisOp i j (R+2) x u =
      (if ∀ k ∈ interior R, x.1 k = u.1 k then 1 else 0) *
        (Matrix.single i j 1 : Square (Edge d) ℂ) (ends (Fin.last (R+1)) 0 x)
          (ends (Fin.last (R+1)) 0 u) := by
  have hl : (Fin.last (R+1) : Fin (R+2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [basisOp,entry]
  simp only [interior_iff x u]
  have he : (E (R+2) (R+2-1) i.1 j.1 * E (R+2) 0 i.2.2 j.2.2) x.1 u.1 =
      (Matrix.single i.1 j.1 1 : Two) (x.1 (Fin.last (R+1))) (u.1 (Fin.last (R+1))) *
      ((Matrix.single i.2.2 j.2.2 1 : Two) (x.1 0) (u.1 0) *
        outside x.1 u.1 (Fin.last (R+1)) 0) :=
    Cumulant.matrix_units x.1 u.1 _ _ hl i.1 j.1 i.2.2 j.2.2
  rw [he]
  have hm (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then 1 else 0:ℂ) * (if Q then 1 else 0) = (if P ∧ Q then 1 else 0) := by
    by_cases h : P <;> simp [h]
  rcases i with ⟨i1,i2,i3⟩
  rcases j with ⟨j1,j2,j3⟩
  simp only [outside,Matrix.single_apply,ends,Prod.mk.injEq,hm]
  simp only [and_assoc,and_comm,and_left_comm]

def edgeOp (Y : Square (Edge d) ℂ) : JointOp d := ∑ i, ∑ j, Y i j • basisOp i j

theorem local_edgeOp (Y : Square (Edge d) ℂ) : Local (edgeOp Y) :=
  Local.sum _ _ fun i _ => Local.sum _ _ fun j _ => (local_basisOp i j).smul _

theorem edgeOp_eq (W : Q.Weights) (R d : ℕ) (y : ℂ) :
    edgeOp (perturbation (d:=d) W y) (R+2) = localV W R d y := by
  ext x u
  simp only [edgeOp,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply,
    eval_basisOp,localV,Matrix.of_apply,smul_eq_mul]
  by_cases h : ∀ k ∈ interior R, x.1 k = u.1 k <;>
    simp [h,Matrix.single_apply,ite_and,mul_ite]

theorem edgeOp_comm (Y : Square (Edge d) ℂ) (Δ : ℝ) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i+1 < R-1) : Commute (edgeOp Y R) (link d Δ R i) := by
  simp only [edgeOp,Finset.sum_apply,Pi.smul_apply]
  apply Commute.sum_left
  intro j _
  apply Commute.sum_left
  intro k _
  have ha (a b : Bool) := (pair_away (n:=R) (i:=i) (j:=i+1) (k:=R-1)
    (by omega) (by omega) 1 Δ 0 a b).symm
  have hb (a b : Bool) := (pair_away (n:=R) (i:=i) (j:=i+1) (k:=0)
    (by omega) (by omega) 1 Δ 0 a b).symm
  exact ((comm_ext ((ha j.1 k.1).mul_left (hb j.2.2 k.2.2))).mul_left
    (disjoint_factors _ _).symm).smul_left _

def close (d : ℕ) (Δ : ℝ) : JointOp d :=
  up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (R-1) 0)

theorem local_close (d : ℕ) (Δ : ℝ) : Local (close d Δ) := local_pair d Δ true false 0 0

theorem close_comm (d : ℕ) (Δ : ℝ) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i+1 < R-1) : Commute (close d Δ R) (link d Δ R i) :=
  comm_ext (Away.pair_comm (pair_away (by omega) (by omega) 1 Δ 0)
    (pair_away (by omega) (by omega) 1 Δ 0) 1 Δ 0)

def ordinary (W : Q.Weights) (d : ℕ) : JointOp d := up d (fun _ => ordinaryJ W)
def extra (W : Q.Weights) (d : ℕ) (y : ℂ) : JointOp d := fun _ => J W y

theorem ordinary_base (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (d : ℕ) (hR : 2 ≤ R) : ordinary W d R - base d Δ R = close d Δ R := by
  change copies (Spins R) (Fin d) (ordinaryJ W) - copies (Spins R) (Fin d) (reference Δ R) = _
  rw [ring_eq hW hw hΔ hR,map_add,add_sub_cancel_left]
  rfl

theorem extra_base (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hy : Good W d y) (hR : 2 ≤ R) :
    extra W d y R - base d Δ R = edgeOp (perturbation W y) R + close d Δ R := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hR
  rw [edgeOp_eq,←difference hW hw hy,← ordinary_base hW hw hΔ d hR]
  change _ = (extra W d y _ - ordinary W d _) + _
  rw [sub_add_sub_cancel]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.local_edgeOp
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.edgeOp_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.extra_base
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
