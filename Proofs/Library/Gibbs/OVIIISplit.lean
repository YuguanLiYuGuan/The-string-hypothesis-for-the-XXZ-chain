import AnnalsGibbs.OVIIIOrder

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open Complex Finset Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1600000
variable (e : Ends) {v : ℂ} {i M l : ℕ}

variable {I : Type} [DecidableEq I]

def entrySum (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ)
    (x : I → Bool) (s : Bool) (k : ℕ) :=
  e.unfolded v i M a (basis s k w) s k x

def fullSum (v : ℂ) (i M : ℕ) (a : List I) (w : (I → Bool) → ℂ)
    (x : I → Bool) :=
  (∑ k ∈ range (M+1), e.entrySum v i M a w x false k) +
    ∑ k ∈ range (M+1), e.entrySum v i M a w x true k

theorem split_sum (hv : v.re ≠ 0) (i M : ℕ) (a : List I) (ha : a.Nodup)
    (w : (I → Bool) → ℂ) (x : I → Bool) :
    e.fullSum v i (M+1) a w x =
      e.big v i (M+1) a * e.marked v i (M+2) a w x +
      e.small v i M a * e.marked v i M a w x := by
  let F := e.unfolded v i (M+1) a
  let G := e.combine v i (M+1) a
  let T (j k : ℕ) := e.outer v i j k * e.act v i j a (slot k w) k x
  let H k := e.big v i (M+1) a * T (M+2) k
  let D k := e.small v i M a * T M k
  let A := e.entrySum v i (M+1) a w x false
  let B := e.entrySum v i (M+1) a w x true
  have he (f : Space I) : Eqv (M+1) (F f) (G f) := (e.reorder_full v i _ a ha f).symm
  have ht (b : Bool) (l : ℕ) (hl : l ≤ M+1) :
      G (inc (slot (l+b.toNat) w)) b l x = H (l+b.toNat) :=
    e.combine_sym hv i _ a _ b l hl x
  have h0 : A 0 = H 0 := by
    have e := ht false 0 (by omega)
    rw [Bool.toNat_false,Nat.add_zero,inc_zero] at e
    exact (he (basis false 0 w) false 0 (by omega) x).trans e
  have hM : B (M+1) = H (M+2) := by
    have h := e.combine_congr (Eqv.basis_top (M+1) w) v i a
    exact ((he (basis true (M+1) w)).trans h true _ le_rfl x).trans (ht true _ le_rfl)
  have hv (k : ℕ) (hk : k ≤ M) : A (k+1) + B k = H (k+1) + D k := by
    have hs := (he (inc (slot (k+1) w)) false (k+1) (by omega) x).trans
      (ht false (k+1) (by omega))
    unfold F at hs
    rw [inc_succ,unfolded_add,Pi.add_apply,Pi.add_apply,Pi.add_apply] at hs
    have hu := e.combine_quot hv i M a (basis true k w) k hk x
    rw [quot_true] at hu
    change quot (G (basis true k w)) k x = D k at hu
    have hq : B k - F (basis true k w) false (k+1) x = D k := by
      rw [←hu,quot,←he _ true k (by omega),←he _ false (k+1) (by omega)]
      rfl
    change A (k+1) + F (basis true k w) false (k+1) x = H (k+1) at hs
    linear_combination hs + hq
  have hm := sum_congr (s₁:=range (M+1)) rfl (fun k hk => hv k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [sum_add_distrib] at hm
  unfold marked
  rw [mul_sum,mul_sum]
  change (∑ k ∈ range (M+2), A k) + ∑ k ∈ range (M+2), B k =
    (∑ k ∈ range (M+3), H k) + ∑ k ∈ range (M+1), D k
  rw [sum_range_succ' A,sum_range_succ B,sum_range_succ H,sum_range_succ' H,h0,hM]
  linear_combination hm


#print axioms split_sum

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
