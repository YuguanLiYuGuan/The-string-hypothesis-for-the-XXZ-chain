import AnnalsGibbs.ActionLocal

/-! The RTT relation propagates through a product by commuting factors
on distinct sites. There is no parity restriction. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA
variable {L : ℕ}

variable {η t : ℂ} {P Q P' Q' : Row L}

private theorem exchange_sum {N : Type} [AddCommMonoid N] (f : Bool → Bool → Bool → Bool → N) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simp only [Fintype.sum_bool]
  abel

private theorem swap {X Y Z W : Op L} (h : Commute Y Z) :
    X * Y * (Z * W) = X * Z * (Y * W) := by
  rw [mul_assoc,← mul_assoc Y,h.eq,mul_assoc,mul_assoc]

set_option maxHeartbeats 800000 in
theorem RTT.mul (h : RTT η t P Q) (h' : RTT η t P' Q')
    (hp : ∀ a b c d, Commute (P' a b) (Q c d))
    (hq : ∀ a b c d, Commute (Q' a b) (P c d)) :
    RTT η t (P * P') (Q * Q') := by
  intro a b c d
  simp only [Matrix.mul_apply (M := P),Matrix.mul_apply (M := Q),
    Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.smul_sum]
  rw [exchange_sum,exchange_sum (fun i j k l =>
    R η t i j c d • (Q b k * Q' k j * (P a l * P' l i)))]
  calc
    _ = ∑ k, ∑ l, (∑ i, ∑ j, R η t a b i j • (P i k * Q j l)) * (P' k c * Q' l d) := by
      simp only [Finset.sum_mul,smul_mul_assoc,swap (hp _ _ _ _)]
    _ = ∑ i, ∑ j, (Q b j * P a i) * (∑ k, ∑ l, R η t i j k l • (P' k c * Q' l d)) := by
      simp only [h a b,Finset.sum_mul,smul_mul_assoc,Finset.mul_sum,mul_smul_comm]
      rw [exchange_sum]
    _ = _ := by
      simp only [h' _ _ c d,Finset.mul_sum,mul_smul_comm,swap (hq _ _ _ _)]
      rw [Finset.sum_comm]

def T (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :=
  (U l η θ u).full (sinh η)

theorem T_nil (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) : T [] η θ u = 1 := by
  ext a b : 1
  cases a <;> cases b <;> simp [T,U,Block.row,Block.ends,Block.full]

theorem T_cons (i : Fin L) (l : List (Fin L)) (η : ℂ) (θ : Fin L → ℂ) (u : ℂ) :
    T (i::l) η θ u = S i η (u-θ i) * T l η θ u := Block.full_join _ _ _

theorem disjoint {l : List (Fin L)} {i : Fin L} (hi : i ∉ l)
    (η : ℂ) (θ : Fin L → ℂ) (u v : ℂ) (a b c d : Bool) :
    Commute (T l η θ u a b) (S i η v c d) := by
  induction l generalizing a with
  | nil =>
    rw [T_nil,Matrix.one_apply]
    split <;> simp
  | cons j l ih =>
    obtain ⟨h,k⟩ : i ≠ j ∧ i ∉ l := by simpa using hi
    rw [T_cons,Matrix.mul_apply,Fintype.sum_bool]
    exact ((distant h.symm _ _ _ _ _ _ _).mul_left (ih k _)).add_left
      ((distant h.symm _ _ _ _ _ _ _).mul_left (ih k _))

theorem chain_RTT {l : List (Fin L)} (hl : l.Nodup)
    (η : ℂ) (θ : Fin L → ℂ) (u v : ℂ) : RTT η (u-v) (T l η θ u) (T l η θ v) := by
  induction l with
  | nil =>
    intro a b c d
    simp [T_nil,Matrix.one_apply,mul_ite,smul_ite,Finset.sum_ite_irrel]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rw [T_cons,T_cons i l η θ v]
    have h := local_RTT i η (u-θ i) (v-θ i)
    rw [sub_sub_sub_cancel_right] at h
    exact h.mul (ih hn) (disjoint hi η θ u (v-θ i)) (disjoint hi η θ v (u-θ i))

#print axioms RTT.mul
#print axioms chain_RTT
end XXZ.AnnalsGibbs.Q.Generic.ABA
end
