import Mathlib
import XXZ.Step34MomentFourier

/-! The two sums obtained from the diagonal Slater expectation reduce
to the centered diagonal already used in the second moment estimate. -/
noncomputable section
namespace XXZ.Step34
open Step33 Finset Real
variable {n : ℕ}

def bit (p : Pairing n) (w : Word n) (i : Fin n) (b : Bool) : ℝ :=
  if p (i,b) ∈ w.val then 1 else 0

def singleSign (p : Pairing n) (w : Word n) (i : Fin n) : ℝ :=
  bit p w i true - bit p w i false

def doubleSign (p : Pairing n) (w : Word n) (i : Fin n) : ℝ :=
  bit p w i true + bit p w i false - 1

private lemma signs_sum (p : Pairing n) (w : Word n) :
    (∑ i, singleSign p w i ^ 2) -
    (∑ i, doubleSign p w i ^ 2 * cos (0-2*angle i)) =
    (n:ℝ) - 2 * ∑ j ∈ nonsingletons p w, (cosine n j)^2 := by
  rw [show (n:ℝ) = ∑ _i : Fin n, (1:ℝ) by simp]
  unfold nonsingletons
  rw [sum_filter,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [zero_sub,cos_neg,cos_two_mul,cos_angle]
  by_cases ht : p (i,true) ∈ w.val <;> by_cases hf : p (i,false) ∈ w.val <;>
    simp [doubleSign,singleSign,bit,ht,hf]

/-- The site and nearest-neighbour expressions after expanding sine
products. The factors 2/h and 1/h are included. -/
def site (p : Pairing n) (w : Word n) (r : ℕ) : ℝ :=
  (2/(2*(n:ℝ)+1)) * waveSum (doubleSign p w) (fun _ => 0) r

def bond (p : Pairing n) (w : Word n) (r : ℕ) : ℝ :=
  (signedSum p (cosine n) univ w - waveSum (singleSign p w) angle r)/(2*(n:ℝ)+1)

lemma site_sum (p : Pairing n) (w : Word n) :
    (∑ r ∈ range (2*n+1), site p w r * site p w (r+1)) =
      2/(2*(n:ℝ)+1) * ∑ i, doubleSign p w i ^ 2 * cos (0-2*angle i) := by
  have next (r : ℕ) : waveSum (doubleSign p w) (fun _ => 0) (r+1) =
      waveSum (doubleSign p w) (fun i => 2*angle i) r := by
    unfold waveSum
    refine sum_congr rfl (fun i _ => ?_)
    unfold waveCos
    push_cast
    ring_nf
  have step (r : ℕ) : site p w r * site p w (r+1) =
      (2/(2*(n:ℝ)+1))^2 * (waveSum (doubleSign p w) (fun _ => 0) r *
        waveSum (doubleSign p w) (fun i => 2*angle i) r) := by
    unfold site
    rw [next]
    ring
  rw [sum_congr rfl (fun r _ => step r), ←mul_sum,waveSum_prod]
  have hp : 0 < 2*(n:ℝ)+1 := by positivity
  field_simp

lemma bond_sum (p : Pairing n) (w : Word n) :
    (∑ r ∈ range (2*n+1), (bond p w r)^2) =
      ((signedSum p (cosine n) univ w)^2 + (∑ i, singleSign p w i ^ 2)/2) /
        (2*(n:ℝ)+1) := by
  let a := signedSum p (cosine n) univ w
  let h := 2*(n:ℝ)+1
  have step (r : ℕ) : (bond p w r)^2 =
      (a^2 - 2*a * waveSum (singleSign p w) angle r +
       waveSum (singleSign p w) angle r * waveSum (singleSign p w) angle r)/h^2 := by
    unfold bond a h
    rw [div_pow]
    congr 1
    ring
  simp_rw [step]
  rw [←sum_div,sum_add_distrib,sum_sub_distrib,sum_const,←mul_sum,waveSum_zero,waveSum_prod]
  simp only [sub_self,cos_zero,mul_one,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]
  unfold a h
  have hp : 0 < 2*(n:ℝ)+1 := by positivity
  field_simp
  ring

theorem extended_diagonal (p : Pairing n) (w : Word n) :
    (2*(n:ℝ)-1)/2 -
      (∑ r ∈ range (2*n+1), site p w r * site p w (r+1))/2 +
      2*(∑ r ∈ range (2*n+1), (bond p w r)^2) =
      center p (cosine n) w + n := by
  rw [site_sum,bond_sum]
  unfold center
  have hp : 0 < 2*(n:ℝ)+1 := by positivity
  rw [sub_eq_iff_eq_add.mp (signs_sum p w)]
  field_simp
  ring

end XXZ.Step34
