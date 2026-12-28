import StringsIX.SpinImpInterior
import StringsIX.CompactIXCited

/-! Products of operators at fixed distances from either end. Extend a
prefix to the right or extend a suffix to the left by tensoring with
the identity. No restriction on the particle number of a matrix unit. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

abbrev ChainOp := ∀ R, Product.Physical R
abbrev Big (d R : ℕ) := Square (Basis R d) ℂ
abbrev JointOp (d : ℕ) := ∀ R, Big d R

variable {d n k : ℕ} {P Q : ChainOp} {r : Bool}

def Side (r : Bool) (P : ChainOp) : Prop :=
  ∀ᶠ k in atTop, ∀ n, P (k+n) = leftPart r k n (P k)

theorem side_one (r : Bool) : Side r 1 :=
  Eventually.of_forall fun _ _ => (map_one _).symm

theorem Side.mul (hp : Side r P) (hq : Side r Q) : Side r (P*Q) := by
  unfold Side at *
  filter_upwards [hp,hq] with k hp hq n
  simp only [Pi.mul_apply,hp,hq,map_mul]

def site (r : Bool) (i R : ℕ) := if r then R-1-i else i

def unitAt (r : Bool) (i : ℕ) (a b : Bool) : ChainOp :=
  fun n => E n (site r i n) a b

theorem side_site (r : Bool) (i : ℕ) (a b : Bool) : Side r (unitAt r i a b) := by
  unfold Side
  filter_upwards [eventually_gt_atTop i] with k hk n
  have hi : site r i k < k := by unfold site; split <;> omega
  have he : site r i (k+n) = leftStart r n + site r i k := by
    cases r <;> simp [site,leftStart]
    omega
  simp only [unitAt,left_E _ _ hi,he]

theorem right_eq (hq : Side true Q) :
    ∀ᶠ k in atTop, ∀ n, Q (n+k) = rightPart false n k (Q k) := by
  filter_upwards [hq] with k hk n
  have he : pack (Q (n+k)) = pack (Q (k+n)) :=
    congrArg (fun m => pack (Q m)) (Nat.add_comm _ _)
  have h : pack (Q (n+k)) = pack (rightPart false n k (Q k)) :=
    he.trans ((congrArg pack (hk n)).trans (cat_rev (Q k) (1:Product.Physical n)))
  exact (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq

theorem opposite_sides (hp : Side false P) (hq : Side true Q) :
    ∀ᶠ n in atTop, Commute (P n) (Q n) := by
  obtain ⟨k,hk⟩ := (show ∀ᶠ k in atTop, ∀ n, P (k+n) = leftPart false k n (P k) from hp).exists
  obtain ⟨m,hm⟩ := eventually_atTop.1 (right_eq hq)
  filter_upwards [eventually_ge_atTop (k+m)] with n hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  rw [hk l,hm l (by omega) k]
  change join false _ (1:Product.Physical l) * join false (1:Product.Physical k) _ =
    join false (1:Product.Physical k) _ * join false _ (1:Product.Physical l)
  simp only [join_mul,one_mul,mul_one]

def atom (P Q : ChainOp) (D : Square (Fin d) ℂ) : JointOp d :=
  fun R => extend (Fin d) (P R * Q R) * onSecond (Spins R) D

theorem second_mul (D F : Square (Fin d) ℂ) (R : ℕ) :
    onSecond (Spins R) (D*F) = onSecond (Spins R) D * onSecond (Spins R) F := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i=j <;> simp [onSecond,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,h]

theorem second_one (d R : ℕ) : onSecond (Spins R) (1 : Square (Fin d) ℂ) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i=j <;> simp [onSecond,Matrix.one_apply,h]

theorem atom_id (d : ℕ) : atom 1 1 (1 : Square (Fin d) ℂ) = 1 := by
  funext R
  simp [atom,extend_one,second_one]

theorem atom_mul {P' Q' : ChainOp} (hq : Side true Q) (hp : Side false P')
    (D F : Square (Fin d) ℂ) :
    ∀ᶠ n in atTop, atom P Q D n * atom P' Q' F n = atom (P*P') (Q*Q') (D*F) n := by
  filter_upwards [opposite_sides hp hq] with n h
  have he : P n * Q n * (P' n * Q' n) = P n * P' n * (Q n * Q' n) := by
    rw [mul_assoc,← mul_assoc (Q n),h.symm.eq,mul_assoc,mul_assoc]
  simp only [atom,Pi.mul_apply,second_mul]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (onSecond _ D),
    (disjoint_factors _ D).symm.eq,Matrix.mul_assoc,← Matrix.mul_assoc,extend_mul,he]

def Simple (A : JointOp d) : Prop :=
  ∃ (P Q : ChainOp) (D : Square (Fin d) ℂ), Side false P ∧ Side true Q ∧ ∀ᶠ n in atTop, A n = atom P Q D n

theorem Simple.mul {A B : JointOp d} (ha : Simple A) (hb : Simple B) : Simple (A*B) := by
  obtain ⟨P,Q,D,hp,hq,ha⟩ := ha
  obtain ⟨S,T,F,hs,ht,hb⟩ := hb
  refine ⟨P*S,Q*T,D*F,hp.mul hs,hq.mul ht,?_⟩
  filter_upwards [ha,hb,atom_mul (P:=P) (Q':=T) hq hs D F] with n hi hj he
  rw [Pi.mul_apply,hi,hj,he]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.opposite_sides
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.atom_mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Simple.mul

variable {A B : JointOp d}

def Local (A : JointOp d) : Prop := A ∈ Submodule.span ℂ {X | Simple (d:=d) X}

theorem Simple.locality (ha : Simple A) : Local A :=
  Submodule.subset_span ha

theorem local_one (d : ℕ) : Local (1:JointOp d) := by
  apply Simple.locality
  exact ⟨1,1,1,side_one _,side_one _,Eventually.of_forall fun R => congrFun (atom_id d).symm R⟩

theorem local_zero (d : ℕ) : Local (0:JointOp d) := Submodule.zero_mem _

theorem Local.add (ha : Local A) (hb : Local B) : Local (A+B) :=
  Submodule.add_mem _ ha hb

theorem Local.sub (ha : Local A) (hb : Local B) : Local (A-B) :=
  Submodule.sub_mem _ ha hb

theorem Local.smul (ha : Local A) (z : ℂ) : Local (z • A) :=
  Submodule.smul_mem _ z ha

theorem Local.real (ha : Local A) (z : ℝ) : Local (z • A) := by
  have e : z • A = (z:ℂ) • A := by
    ext R i j
    simp [Complex.real_smul]
  rw [e]
  exact ha.smul _

theorem Local.sum {ι : Type} (s : Finset ι) (F : ι → JointOp d)
    (h : ∀ i ∈ s, Local (F i)) : Local (∑ i ∈ s, F i) :=
  Submodule.sum_mem _ h

theorem Local.congr (ha : Local A) (he : ∀ᶠ n in atTop, A n = B n) : Local B := by
  have hd : Simple (B-A) := by
    refine ⟨1,1,0,side_one _,side_one _,?_⟩
    filter_upwards [he] with n hn
    ext x y
    simp [atom,Pi.sub_apply,hn,extend_one,onSecond]
  simpa only [sub_add_cancel] using hd.locality.add ha

theorem Local.mul (ha : Local A) (hb : Local B) : Local (A*B) := by
  unfold Local at ha hb
  induction ha using Submodule.span_induction with
  | zero => rw [zero_mul]; exact local_zero d
  | add X Y _ _ ih ik => rw [add_mul]; exact ih.add ik
  | smul z X _ ih => rw [smul_mul_assoc]; exact ih.smul z
  | mem X hx =>
    change Simple X at hx
    induction hb using Submodule.span_induction with
    | zero => rw [mul_zero]; exact local_zero d
    | add X Y _ _ ih ik => rw [mul_add]; exact ih.add ik
    | smul z X _ ih => rw [mul_smul_comm]; exact ih.smul z
    | mem Y hy => exact (hx.mul hy).locality

def up (d : ℕ) (P : ChainOp) : JointOp d := fun R => extend (Fin d) (P R)

theorem local_site (d : ℕ) (r : Bool) (i : ℕ) (a b : Bool) :
    Local (up d (unitAt r i a b)) := by
  apply Simple.locality
  cases r
  · exact ⟨_,1,1,side_site false i a b,side_one _,Eventually.of_forall fun n => by
      simp [atom,up,second_one]⟩
  exact ⟨1,_,1,side_one _,side_site true i a b,Eventually.of_forall fun n => by
    simp [atom,up,second_one]⟩

theorem local_second (D : Square (Fin d) ℂ) :
    Local (d:=d) (fun R => onSecond (Spins R) D) := by
  exact Simple.locality ⟨1,1,D,side_one _,side_one _,Eventually.of_forall fun n => by
    simp [atom,extend_one]⟩

theorem local_sz (d : ℕ) (r : Bool) (i : ℕ) :
    Local (up d (fun R => Sz R (site r i R))) := by
  refine (((local_site d r i false false).sub (local_site d r i true true)).real (1/2)).congr ?_
  filter_upwards with R
  ext x u
  by_cases h : x.2=u.2 <;>
    simp [up,unitAt,Sz,extend,Matrix.blockDiagonal_apply,h]

theorem local_pair (d : ℕ) (Δ : ℝ) (r s : Bool) (i j : ℕ) :
    Local (up d (fun R => Gibbs.Bond.pair 1 Δ 0 R (site r i R) (site s j R))) := by
  have h1 := ((local_site d r i false true).mul (local_site d s j true false)).smul
    (star (phase 0))
  have h2 := ((local_site d r i true false).mul (local_site d s j false true)).smul
    (phase 0)
  have h3 := (((local_sz d r i).mul (local_sz d s j)).sub
    ((local_one d).real (1/4))).real (2*Δ)
  refine ((h1.add h2).add h3).congr ?_
  filter_upwards with R
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
    up,unitAt,Gibbs.Bond.pair,one_smul]
  rw [extend_mul,extend_mul,extend_mul]
  rw [← extend_one (D:=Fin d) (I:=Spins R)]
  ext x u
  simp only [extend,Matrix.blockDiagonal_apply,Matrix.smul_apply, Matrix.add_apply,Matrix.sub_apply]
  split <;> simp

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Local.mul
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.local_pair
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
