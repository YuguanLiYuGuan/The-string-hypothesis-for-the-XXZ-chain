import AnnalsGibbs.TVIIIDefs

/-! The first pass acts on the input vector with a single auxiliary
index k. In the second pass the sum over l carries the inner boundary
weight. Taking the trace over k gives the fused transfer matrix. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Matrix hiding row
open Finset XXZ.Step61.Site.Fusion XXZ.Step61.Site.Fusion.Spin.Pass
set_option maxHeartbeats 750000

variable (e : Ends) {L m : ℕ} {v : ℂ}

theorem pass_slot (η u : ℂ) (k l : Fin (m+1)) (w : Bits L → ℂ) (x : Bits L) :
    pass m η (fun _ => u) (List.finRange L).reverse (Spin.slot k.val w) l.val x =
      (row m η u 1 l k *ᵥ w) x := by
  have h : List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L) = List.finRange L :=
    List.ofFn_id _
  rw [← h,pass_sum]
  simp [Spin.slot,← Fin.ext_iff,mulVec,dotProduct]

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

theorem basic_marked (hv : v.re ≠ 0) (L i : ℕ) (w : Bits L → ℂ) :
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

#print axioms pass_slot
#print axioms act_slot
#print axioms fused_marked
#print axioms basic_marked
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
