import AnnalsGibbs.PVIIISplit
import AnnalsGibbs.PVIIITrace

/-! The fundamental matrix is on the right of the product. This order
implements the recursion in the upper index of F without commuting
any two transfer matrices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Finset Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Matrix hiding row
open Q.Generic.ABA.Energy (chain)
set_option maxHeartbeats 1200000

variable {I : Type} [DecidableEq I] {L M : ℕ}

theorem fresh_slot (η : ℂ) (v : I → ℂ) (a : List I) (b c : Bool) (k : ℕ)
    (w : SpinAmplitudes I) :
    freshPass η v a (basis b k w) c = slot k (pass 1 η v a (slot b.toNat w) c.toNat) := by
  induction a generalizing c with
  | nil =>
    funext l x
    cases c <;> cases b <;> simp [freshPass,Step61.Site.Fusion.pass,basis,slot]
  | cons i a ih =>
    funext l x
    rw [freshPass,Step61.Site.Fusion.pass,fresh]
    simp only [ih]
    by_cases h : l = k <;> cases c <;> cases hx : x i <;>
      simp [slot,gate,h,hx]

theorem diagonal (M : ℕ) (η z : ℂ) (v : I → ℂ) (a : List I) (ha : a.Nodup)
    (w : SpinAmplitudes I) (x : I → Bool) (b : Bool) :
    (∑ k ∈ range (M+1), term M η z v a w x b k) = z^b.toNat *
      passTrace M η z v a (pass 1 η (fun i => v i + M*η) a (slot b.toNat w) b.toNat) x := by
  rw [passTrace,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [term,old_new M η v (fun i => v i + M*η) (fun _ => rfl) a ha,
    oldPass,fresh_slot,pow_add]
  ring

theorem combine (M : ℕ) (η z : ℂ) (v : I → ℂ) (a : List I) (ha : a.Nodup)
    (w : SpinAmplitudes I) (x : I → Bool) :
    passTrace (M+1) η z v a
      (passTrace 1 η z (fun i => v i + ((M+1:ℕ):ℂ)*η) a w) x =
    bulk η v a (M+1) * passTrace (M+2) η z v a w x +
    z * bulk η v a (M+2) * passTrace M η z v a w x := by
  let t := fun i => v i + ((M+1:ℕ):ℂ)*η
  let g (k : ℕ) := pass 1 η t a (slot k w) k
  have he : passTrace 1 η z t a w = g 0 + z • g 1 := by
    funext y
    simp [passTrace,g,sum_range_succ]
  rw [← split M η z v a ha w x,diagonal _ _ _ _ _ ha,diagonal _ _ _ _ _ ha,he]
  have hs (k : ℕ) : slot k (g 0 + z • g 1) = slot k (g 0) + z • slot k (g 1) := by
    funext l y
    by_cases hl : l=k <;> simp [slot,hl]
  simp only [passTrace,Bool.toNat_false,Bool.toNat_true,pow_zero,pow_one,one_mul,
    hs,pass_add,pass_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold g t
  ring

theorem pass_matrix (M : ℕ) (η v : ℂ) (φ : ℝ) (w : Pass.Bits L → ℂ) :
    T L M η v φ *ᵥ w = passTrace M η (Q.twist φ) (fun _ => v) (chain L) w := by
  funext x
  have h : List.ofFn ((1 : Equiv.Perm (Fin L)) : Fin L → Fin L) = List.finRange L :=
    List.ofFn_id _
  rw [passTrace,← Fin.sum_univ_eq_sum_range (fun k => Q.twist φ ^ k *
    pass M η (fun _ => v) (chain L) (slot k w) k x)]
  simp only [T,Product.ScalarQuotient.tauWeight,weight,sum_mulVec,smul_mulVec,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chain,← h]
  refine sum_congr rfl fun k _ => ?_
  rw [Pass.pass_sum]
  simp [slot,← Fin.ext_iff,mulVec,dotProduct]

theorem homogeneous (η v : ℂ) (L k : ℕ) :
    bulk η (fun _ => v) (chain L) k = sinh (v+k*η)^L := by
  simp [bulk,chain,S,List.map_const']

theorem fusion (M L : ℕ) (η v : ℂ) (φ : ℝ) :
    T L (M+1) η v φ * T L 1 η (v+((M+1:ℕ):ℂ)*η) φ =
      sinh (v+((M+1:ℕ):ℂ)*η)^L • T L (M+2) η v φ +
      (Q.twist φ * sinh (v+((M+2:ℕ):ℂ)*η)^L) • T L M η v φ := by
  apply Matrix.mulVec_injective
  funext w x
  rw [← mulVec_mulVec,add_mulVec,smul_mulVec,smul_mulVec]
  simp only [pass_matrix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [combine M η (Q.twist φ) (fun _ => v) (chain L) (List.nodup_reverse.mpr (List.nodup_finRange L)) w x,homogeneous,homogeneous]

#print axioms fresh_slot
#print axioms diagonal
#print axioms combine
#print axioms pass_matrix
#print axioms fusion
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
