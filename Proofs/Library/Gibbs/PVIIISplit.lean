import XXZ.PhaseFourSiteFusionSplit

/-! A single pass with a diagonal twist. Pair the two contributions
of total auxiliary weight k+1 before taking the trace. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Finset Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
set_option maxHeartbeats 1200000

variable {I : Type} [DecidableEq I]

def passTrace (M : ℕ) (η z : ℂ) (v : I → ℂ) (a : List I) (w : SpinAmplitudes I)
    (x : I → Bool) := ∑ k ∈ range (M+1), z^k * pass M η v a (slot k w) k x

def term (M : ℕ) (η z : ℂ) (v : I → ℂ) (a : List I) (w : SpinAmplitudes I)
    (x : I → Bool) (b : Bool) (k : ℕ) :=
  z^(k+b.toNat) * jointPass M η v a (basis b k w) b k x

theorem split (M : ℕ) (η z : ℂ) (v : I → ℂ) (a : List I) (ha : a.Nodup)
    (w : SpinAmplitudes I) (x : I → Bool) :
    (∑ k ∈ range (M+2), term (M+1) η z v a w x false k) +
    (∑ k ∈ range (M+2), term (M+1) η z v a w x true k) =
    bulk η v a (M+1) * passTrace (M+2) η z v a w x +
    z * bulk η v a (M+2) * passTrace M η z v a w x := by
  let G := jointPass (M+1) η v a
  let H k := bulk η v a (M+1) * (z^k * pass (M+2) η v a (slot k w) k x)
  let D k := z * bulk η v a (M+2) * (z^k * pass M η v a (slot k w) k x)
  let A := term (M+1) η z v a w x false
  let B := term (M+1) η z v a w x true
  have hadd (f g : Space I) : G (f+g) = G f + G g := by
    have he := old_new (M+1) η v (fun i => v i + ((M+1:ℕ):ℂ)*η) (fun _ => rfl) a ha
    simp only [G,he,freshPass_add,oldPass_add]
  have ht (b : Bool) (l : ℕ) (hl : l ≤ M+1) :
      z^(l+b.toNat) * G (inc (slot (l+b.toNat) w)) b l x = H (l+b.toNat) := by
    have he := joint_sym (M+1) η v a (slot (l+b.toNat) w) b l hl x
    simp only [G,he,H,inc,Pi.smul_apply,smul_eq_mul]
    ring
  have h0 : A 0 = H 0 := by
    have e := ht false 0 (by omega)
    rw [Bool.toNat_false,Nat.add_zero,inc_zero] at e
    exact e
  have hM : B (M+1) = H (M+2) := by
    have h := (Eqv.basis_top (M+1) w).jointPass η v a true (M+1) le_rfl x
    exact (congrArg (z^(M+2) * ·) h).trans (ht true _ le_rfl)
  have hv (k : ℕ) (hk : k ≤ M) : A (k+1) + B k = H (k+1) + D k := by
    have hs := ht false (k+1) (by omega)
    rw [Bool.toNat_false,Nat.add_zero,inc_succ,hadd,Pi.add_apply,Pi.add_apply,Pi.add_apply] at hs
    have hu := joint_quot M η v a (basis true k w) k hk x
    rw [quot_true] at hu
    change G (basis true k w) true k x - G (basis true k w) false (k+1) x =
      bulk η v a (M+2) * pass M η v a (slot k w) k x at hu
    change z^(k+1) * G (basis false (k+1) w) false (k+1) x +
      z^(k+1) * G (basis true k w) true k x = H (k+1) + D k
    unfold D
    rw [pow_succ] at hs ⊢
    linear_combination hs + z^k*z * hu
  have hm := sum_congr (s₁:=range (M+1)) rfl (fun k hk => hv k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [sum_add_distrib] at hm
  unfold passTrace
  rw [mul_sum,mul_sum]
  change (∑ k ∈ range (M+2), A k) + ∑ k ∈ range (M+2), B k =
    (∑ k ∈ range (M+3), H k) + ∑ k ∈ range (M+1), D k
  rw [sum_range_succ' A,sum_range_succ B,sum_range_succ H,sum_range_succ' H,h0,hM]
  linear_combination hm

#print axioms split
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
