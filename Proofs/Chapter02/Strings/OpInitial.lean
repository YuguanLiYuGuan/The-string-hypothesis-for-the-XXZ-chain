import StringsIX.OpEdges

/-! The m = 0 and m = 1 matrices fix the scalar normalization of fusion.
The second column in the diagonal boundary weight corresponds to the
return through the chain.  Adapted from FuseVIIInitial, TVIIITrace
and TVIIIReverse for the real shift and two real field ratios. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
open Matrix hiding row
open Complex Finset Q.Generic Q.Generic.ABA Q.Generic.ABA.Open
open Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 1500000

variable (e : SineEnds) {v : ℂ} {L : ℕ}

theorem fused_zero (L : ℕ) (v : ℂ) (i : ℕ) :
    e.fused L v i 0 = e.edge L v i • (1 : Product.Physical L) := by
  have hw : e.weight v i 0 0 0 = e.coeff v i := by
    simp [weight,prefactor,outer,inner,coeff]
  have hu (f : Fin (0+1) → Product.Physical L) : ∑ j, f j = f 0 := Fin.sum_univ_one f
  rw [fused,Reorder.transfer,hu,hu,hw,row_zero,row_zero,smul_mul_assoc,mul_smul_comm,mul_one,smul_smul,smul_smul,
    edge,Nat.mul_comm 2 L,pow_mul,sq,mul_assoc]

def boundaryPair (v : ℂ) (i : ℕ) (a b : Bool) :=
  e.b e.plus (if a then -e.u v (i+1) else e.u v (i+1)) *
  e.b e.minus (if b then -e.u v i else e.u v i)

theorem weight_one (hv : Real.sin (2*v.im) ≠ 0) (L i : ℕ) (a b : Bool) :
    e.lower L v i * e.weight v i 1 (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      e.edge L v i * e.boundaryPair v i a b := by
  have hn := e.reflected_ne hv (i+1)
  have hc := e.pivot_ne hv i
  have hl := e.b_ne e.plus (v:=e.u v (i+1)) (by rwa [e.u_im])
  have hr := e.b_ne e.minus (v:=e.u v i) (by rwa [e.u_im])
  cases a <;> cases b <;>
    simp [weight,prefactor,inner,outer,boundaryPair,finTwoEquiv,prod_range_succ,
      lower,edge,coeff] <;> field_simp

theorem basic_sum (L : ℕ) (v : ℂ) (i : ℕ) :
    e.basic L (e.u v i) = ∑ a : Bool, ∑ b : Bool, e.boundaryPair v i a b •
      (row 1 e.η (e.u v i) Fin.revPerm (finTwoEquiv.symm a) (finTwoEquiv.symm b) *
       row 1 e.η (e.u v i) 1 (finTwoEquiv.symm b) (finTwoEquiv.symm a) : Product.Physical L) := by
  let l := List.finRange L
  have hd := Q.Generic.ABA.Open.diagonal e.η (0 : Fin L → ℂ) (e.ratio e.minus) (e.u v i) l
  have hr : (List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L)).reverse = l.reverse := by
    exact congrArg List.reverse (List.ofFn_id _)
  simp only [basic,tau,A,D,show List.finRange L = l from rfl,hd.1,hd.2,back,neg_zero]
  simp only [show List.finRange L = l from rfl,row_one,reversed,List.ofFn_id,hr,Fintype.sum_bool,spinMatrix,Matrix.submatrix_mul_equiv,
    smul_add,smul_smul,boundaryPair,ite_true,
    Bool.false_eq_true,ite_false,e.u_succ,neg_add,sub_eq_add_neg,b,e.boundary_ratio]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem initial (hv : Real.sin (2*v.im) ≠ 0) (L i : ℕ) : e.Initial L v i := by
  refine ⟨e.fused_zero L v i,?_⟩
  rw [fused,Reorder.transfer,e.basic_sum,← Equiv.sum_comp finTwoEquiv.symm]
  simp only [Finset.smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp finTwoEquiv.symm]
  exact sum_congr rfl fun b _ => by rw [smul_smul,smul_smul,e.weight_one hv]

open XXZ.Step61.Site.Fusion

def act (e : SineEnds) (v : ℂ) (i m : ℕ) {I : Type} [DecidableEq I]
    (a : List I) (f : Aux I) :=
  pass m e.η (fun _ => e.u v i) a
    (Spin.diagAux (e.inner v i m)
      (pass m e.η (fun _ => e.u v i) a.reverse f))

def marked (e : SineEnds) (v : ℂ) (i m : ℕ) {I : Type} [DecidableEq I]
    (a : List I) (w : (I → Bool) → ℂ) : (I → Bool) → ℂ :=
  fun x => ∑ k ∈ Finset.range (m+1), e.outer v i m k * e.act v i m a (Spin.slot k w) k x

open Ends (pass_slot)
variable {m : ℕ}

theorem act_slot (v : ℂ) (i : ℕ) (k : Fin (m+1)) (w : Bits L → ℂ) (x : Bits L) :
    e.act v i m (List.finRange L) (Spin.slot k.val w) k.val x =
      ∑ l : Fin (m+1), e.inner v i m l.val *
        ((row m e.η (e.u v i) Fin.revPerm k l * row m e.η (e.u v i) 1 l k) *ᵥ w) x := by
  have h (f : Aux (Fin L)) :
      pass m e.η (fun _ => e.u v i) (List.finRange L) f k.val x =
        ∑ l : Fin (m+1), ∑ y : Bits L, row m e.η (e.u v i) Fin.revPerm k l x y * f l.val y := by
    simpa only [reversed,List.ofFn_id] using pass_sum m e.η (e.u v i) Fin.revPerm k f x
  rw [act,h]
  refine sum_congr rfl fun l _ => ?_
  rw [← mulVec_mulVec,mulVec,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Spin.diagAux,pass_slot,mul_left_comm]

theorem fused_marked (L : ℕ) (v : ℂ) (i m : ℕ) (w : Bits L → ℂ) :
    e.fused L v i m *ᵥ w = e.prefactor v i m • e.marked v i m (List.finRange L) w := by
  funext x
  simp only [fused,Reorder.transfer,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,marked,weight]
  rw [← Fin.sum_univ_eq_sum_range (fun k => e.outer v i m k *
    e.act v i m (List.finRange L) (Spin.slot k w) k x),Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [e.act_slot,Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun l _ => by simp only [mul_assoc]

theorem basic_marked (hv : Real.sin (2*v.im) ≠ 0) (L i : ℕ) (w : Bits L → ℂ) :
    e.basic L (e.u v i) *ᵥ w =
      (e.b e.plus (e.u v (i+1)) * e.b e.minus (e.u v i)) • e.marked v i 1 (List.finRange L) w := by
  -- At k = l = 0 both diagonal products are empty. This fixes the
  -- normalization before cancelling the nonzero scalar e.edge L v i.
  have h : e.lower L v i * e.prefactor v i 1 =
      e.edge L v i * (e.b e.plus (e.u v (i+1)) * e.b e.minus (e.u v i)) := by
    simpa [weight,finTwoEquiv,inner,outer,boundaryPair] using e.weight_one hv L i false false
  apply smul_right_injective _ (e.edge_ne hv L i)
  dsimp only
  rw [← smul_mulVec,← (e.initial hv L i).2,smul_mulVec,e.fused_marked,smul_smul,h,smul_smul]

theorem basic_comm (L : ℕ) (v₁ v₂ : ℂ) : Commute (e.basic L v₁) (e.basic L v₂) := by
  have h := tau_commute (List.nodup_finRange L) (fun j => List.mem_finRange j) e.η 0
    (e.ratio e.plus) (e.ratio e.minus) v₁ v₂
  change e.basic L v₁ * e.basic L v₂ = e.basic L v₂ * e.basic L v₁
  rw [basic,basic,← Energy.spin_mul,← Energy.spin_mul,h.eq]


/-- For fixed w the initial matrices commute with τ(w). In the induction
step only the basic transfer matrix at the next shift is new. -/
theorem basic_fused_comm_of_right (hv : Real.sin (2*v.im) ≠ 0) (L i : ℕ)
    (h : ∀ m, e.lower L v (i+m+1) • e.fused L v i (m+2) =
      e.fused L v i (m+1) * e.basic L (e.u v (i+m+1)) -
        e.upper L v (i+m+1) • e.fused L v i m)
    (w : ℂ) (m : ℕ) : Commute (e.basic L w) (e.fused L v i m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [e.fused_zero]
    exact (Commute.one_right _).smul_right _
  | one =>
    apply (Commute.smul_right_iff₀ (e.lower_ne hv L i)).mp
    rw [(e.initial hv L i).2]
    exact (e.basic_comm L _ _).smul_right _
  | more m h₀ h₁ =>
    apply (Commute.smul_right_iff₀ (e.lower_ne hv L (i+m+1))).mp
    rw [h m]
    exact (h₁.mul_right (e.basic_comm L _ _)).sub_right (h₀.smul_right _)

theorem step_of_right (hv : Real.sin (2*v.im) ≠ 0) (L i : ℕ)
    (h : ∀ m, e.lower L v (i+m+1) • e.fused L v i (m+2) =
      e.fused L v i (m+1) * e.basic L (e.u v (i+m+1)) -
        e.upper L v (i+m+1) • e.fused L v i m)
    (m : ℕ) : e.Step L v i m := by
  rw [Step,(e.basic_fused_comm_of_right hv L i h (e.u v (i+m+1)) (m+1)).eq]
  exact h m

#print axioms initial
#print axioms basic_marked
#print axioms step_of_right
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.SineEnds
end
